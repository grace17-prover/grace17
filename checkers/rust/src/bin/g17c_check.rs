// Command-line G17C compiled-module checker: constructs the foundation,
// replays every dependency and event, and checks the final digest. With
// --closure it checks every module of the dependency closure, each over
// exactly its own closure, reading one artifact at a time.
// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

use grace17_checkers::admissions::{replay_module, validate_module};
use grace17_checkers::environment::Environment;
use grace17_checkers::foundation::load_foundation;
use grace17_checkers::support::{fail, parse_json, read_text, Result};
use grace17_checkers::CHECKER_NAME;
use serde_json::Value;
use std::collections::HashMap;
use std::path::Path;
use std::process::ExitCode;

struct Options {
    certificate: String,
    foundation: String,
    dependencies: Vec<String>,
    closure: Option<String>,
    json: bool,
    fuel: i64,
}

const USAGE: &str = "usage: g17c_check CERTIFICATE --foundation ZFG|FILE [--dependency FILE]... [--closure DIRECTORY] [--json] [--fuel STEPS]";

fn parse_arguments() -> std::result::Result<Options, String> {
    let mut certificate = None;
    let mut foundation = None;
    let mut dependencies = Vec::new();
    let mut closure = None;
    let mut json = false;
    let mut fuel = grace17_checkers::compute::fuel();
    let mut args = std::env::args().skip(1);
    while let Some(argument) = args.next() {
        match argument.as_str() {
            "--fuel" => match args.next().and_then(|text| text.parse::<i64>().ok()) {
                Some(steps) if steps > 0 => fuel = steps,
                _ => return Err("--fuel must be a positive integer".into()),
            },
            "--foundation" => foundation = args.next(),
            "--dependency" => match args.next() {
                Some(path) => dependencies.push(path),
                None => return Err(USAGE.into()),
            },
            "--closure" => match args.next() {
                Some(path) => closure = Some(path),
                None => return Err(USAGE.into()),
            },
            "--json" => json = true,
            "-h" | "--help" => return Err(USAGE.into()),
            other if certificate.is_none() && !other.starts_with("--") => certificate = Some(other.to_string()),
            other => return Err(format!("unexpected argument {other}")),
        }
    }
    if closure.is_some() && !dependencies.is_empty() {
        return Err("--closure reads the dependencies from its directory; it does not take --dependency".into());
    }
    match (certificate, foundation) {
        (Some(certificate), Some(foundation)) => Ok(Options { certificate, foundation, dependencies, closure, json, fuel }),
        _ => Err(USAGE.into()),
    }
}

/// A compiled module, from a G17C file or from a module store artifact
/// (`.g17a`), whose `compiled` field is one. The rest of a store artifact is
/// editor data that no checker reads.
fn read_module(path: &str) -> Result<Value> {
    let mut document = parse_json(&read_text(path)?)?;
    if document.get("format") == Some(&Value::String("grace17.module-artifact".into())) {
        document = match document.get_mut("compiled") {
            Some(compiled) => compiled.take(),
            None => return fail(format!("module artifact {path} holds no compiled module")),
        };
    }
    validate_module(&document)?;
    Ok(document)
}

/// A module checked in closure mode: its content digest, its result
/// environment, and the declarations its replay added.
struct Checked {
    digest: String,
    environment: String,
    extension: Environment,
}

/// Replay one module over the foundation plus exactly its own dependency
/// closure, assembled from the extensions of modules already checked; the
/// base and result digests are checked as in a strict replay.
fn check_over_closure(foundation: &Environment, checked: &HashMap<String, Checked>, document: &Value) -> Result<Checked> {
    let mut env = foundation.clone();
    for dependency in document["dependencies"].as_array().expect("validated") {
        let module = dependency["module"].as_str().expect("validated");
        let digest = dependency["digest"].as_str().expect("validated");
        match checked.get(module) {
            Some(item) if item.digest == digest => {
                env.merge_extension(&item.extension)?;
                env.receipts.insert(module.to_string(), digest.to_string());
            }
            _ => return fail(format!("missing or stale G17C dependency {module}")),
        }
    }
    env.refresh_digest()?;
    let base = env.clone();
    replay_module(&mut env, document, &foundation.digest)?;
    Ok(Checked {
        digest: document["digest"].as_str().expect("validated").to_string(),
        environment: env.digest.clone(),
        extension: env.extension_of(&base)?,
    })
}

/// Every module of the root's dependency closure, in its listed order, then
/// the root, each read from `directory` as `<Module>.g17c` or `<Module>.g17a`
/// when its turn comes and dropped once checked.
fn run_closure(options: &Options, directory: &str) -> Result<Value> {
    let foundation = load_foundation(&options.foundation)?;
    let root = read_module(&options.certificate)?;
    let mut checked: HashMap<String, Checked> = HashMap::new();
    let mut modules = Vec::new();
    let mut events = 0;
    let dependencies = root["dependencies"].as_array().expect("validated").clone();
    for dependency in dependencies.iter().map(Some).chain([None]) {
        let document = match dependency {
            None => root.clone(),
            Some(dependency) => {
                let module = dependency["module"].as_str().expect("validated");
                let path = ["g17c", "g17a"]
                    .iter()
                    .map(|extension| Path::new(directory).join(format!("{module}.{extension}")))
                    .find(|path| path.is_file());
                let document = match path {
                    Some(path) => read_module(&path.to_string_lossy())?,
                    None => return fail(format!("missing dependency artifact {module}")),
                };
                if document["module"].as_str() != Some(module) || document["digest"] != dependency["digest"] {
                    return fail(format!("stale dependency artifact {module}"));
                }
                document
            }
        };
        let module = document["module"].as_str().expect("validated").to_string();
        events += document["events"].as_array().map(Vec::len).unwrap_or(0);
        let result = check_over_closure(&foundation, &checked, &document)?;
        modules.push(serde_json::json!({ "module": module, "digest": result.digest, "environment": result.environment }));
        checked.insert(module, result);
    }
    let module = root["module"].as_str().expect("validated");
    Ok(serde_json::json!({
        "ok": true,
        "checker": CHECKER_NAME,
        "version": 3,
        "module": module,
        "events": events,
        "theorems": checked.values().map(|item| item.extension.theorems.len()).sum::<usize>() + foundation.theorems.len(),
        "environment": checked[module].environment,
        "modules": modules,
    }))
}

fn run(options: &Options) -> Result<Value> {
    grace17_checkers::compute::set_fuel(options.fuel);
    if let Some(directory) = &options.closure {
        return run_closure(options, directory);
    }
    let mut env = load_foundation(&options.foundation)?;
    let foundation_digest = env.digest.clone();
    let root = read_module(&options.certificate)?;
    let mut supplied: HashMap<String, Value> = HashMap::new();
    for path in &options.dependencies {
        let artifact = read_module(path)?;
        let digest = artifact["digest"].as_str().expect("validated").to_string();
        supplied.insert(digest, artifact);
    }
    let dependencies = root["dependencies"].as_array().expect("validated").clone();
    for dependency in &dependencies {
        let digest = dependency["digest"].as_str().expect("validated");
        let module = dependency["module"].as_str().expect("validated");
        match supplied.get(digest) {
            Some(artifact) if artifact["module"].as_str() == Some(module) => replay_module(&mut env, artifact, &foundation_digest)?,
            _ => return fail(format!("missing dependency artifact {module}")),
        }
    }
    replay_module(&mut env, &root, &foundation_digest)?;
    Ok(serde_json::json!({
        "ok": true,
        "checker": CHECKER_NAME,
        "version": 3,
        "module": root["module"],
        "events": root["events"].as_array().map(Vec::len).unwrap_or(0),
        "theorems": env.theorems.len(),
        "environment": env.digest,
    }))
}

fn main() -> ExitCode {
    let options = match parse_arguments() {
        Ok(options) => options,
        Err(message) => {
            eprintln!("{message}");
            return ExitCode::from(2);
        }
    };
    let json = options.json;
    let handle = std::thread::Builder::new()
        .stack_size(512 * 1024 * 1024)
        .spawn(move || run(&options))
        .expect("checker thread");
    match handle.join() {
        Ok(Ok(result)) => {
            if json {
                println!("{result}");
            } else {
                println!("checked {} ({} events)", result["module"].as_str().unwrap_or("?"), result["events"]);
            }
            ExitCode::SUCCESS
        }
        Ok(Err(error)) => {
            let result = serde_json::json!({"ok": false, "checker": CHECKER_NAME, "message": error.to_string()});
            if json {
                eprintln!("{result}");
            } else {
                eprintln!("check failed: {error}");
            }
            ExitCode::from(1)
        }
        Err(_) => {
            eprintln!("check failed: resource limit");
            ExitCode::from(1)
        }
    }
}
