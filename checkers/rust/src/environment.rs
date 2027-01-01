// The logical environment: signatures, axioms, theorems, definitions,
// datatypes, recursive functions, and function bodies, with the canonical
// snapshot whose SHA-256 is the environment digest.
// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

use crate::ast::{same_formula, Formula, Pattern, Term};
use crate::support::{canonical, fail, natural_int, sha256_hex, utf16_compare, Result};
use serde_json::{Map, Value};
use std::collections::{BTreeMap, BTreeSet};

/// The content-named symbol of a lifted lambda: λ and sixteen lowercase
/// hexadecimal digits. Only these may be admitted again, and only identically.
pub fn lifted_symbol(name: &str) -> bool {
    let mut chars = name.chars();
    chars.next() == Some('λ') && {
        let rest: Vec<char> = chars.collect();
        rest.len() == 16 && rest.iter().all(|c| c.is_ascii_digit() || ('a'..='f').contains(c))
    }
}

/// The content-named symbol of a lifted set-builder: σ and sixteen lowercase
/// hexadecimal digits. Only these may be defined by Separation again, and
/// only identically.
pub fn lifted_separation(name: &str) -> bool {
    let mut chars = name.chars();
    chars.next() == Some('σ') && {
        let rest: Vec<char> = chars.collect();
        rest.len() == 16 && rest.iter().all(|c| c.is_ascii_digit() || ('a'..='f').contains(c))
    }
}

/// A law of a lifted lambda: its name's first dot-separated segment is a
/// lifted symbol.
pub fn lifted_law(theorem: &str) -> bool {
    lifted_symbol(theorem.split('.').next().unwrap_or(""))
}

/// Whether two definition records state the same laws.
pub fn same_definition(left: &Definition, right: &Definition) -> bool {
    left.kind == right.kind
        && left.parameters.len() == right.parameters.len()
        && left.properties.len() == right.properties.len()
        && left.properties.iter().zip(&right.properties).all(|((a, f), (b, g))| a == b && same_formula(f, g))
}

#[derive(Debug, Clone)]
pub struct Definition {
    pub kind: String,
    pub parameters: Vec<String>,
    pub properties: Vec<(String, Formula)>,
}

#[derive(Debug, Clone)]
pub struct Body {
    pub parameters: Vec<String>,
    pub body: Term,
}

#[derive(Debug, Clone)]
pub struct Equation {
    pub patterns: Vec<Pattern>,
    pub body: Term,
}

/// An admitted recursive function. `raw` is the record exactly as the
/// snapshot carries it; the typed fields are parsed from it.
#[derive(Debug, Clone)]
pub struct Recursive {
    pub raw: Value,
    pub parameters: Vec<String>,
    pub datatype: String,
    pub decreasing_parameter: usize,
    pub equations: Vec<Equation>,
    pub admission: String,
}

#[derive(Debug, Clone)]
pub struct Constructor {
    pub name: String,
    pub arity: usize,
    pub recursive_fields: Vec<usize>,
    /// Pairs of (field index, parameter index).
    pub parameter_fields: Vec<(usize, usize)>,
}

#[derive(Debug, Clone)]
pub struct Datatype {
    pub raw: Value,
    pub predicate: String,
    pub parameters: Vec<String>,
    pub constructors: Vec<Constructor>,
}

#[derive(Debug, Clone)]
pub struct Environment {
    pub capabilities: Value,
    pub digest: String,
    pub functions: BTreeMap<String, usize>,
    pub predicates: BTreeMap<String, usize>,
    pub axioms: BTreeMap<String, Formula>,
    pub theorems: BTreeMap<String, Formula>,
    pub definitions: BTreeMap<String, Definition>,
    pub datatypes: BTreeMap<String, Datatype>,
    pub recursive: BTreeMap<String, Recursive>,
    pub bodies: BTreeMap<String, Body>,
    /// Theorems registered as computation rules, by the function each
    /// rewrites, in registration order.
    pub computation_rules: BTreeMap<String, Vec<String>>,
    /// Theorems registered as typing rules, by predicate, in registration order.
    pub typing_rules: BTreeMap<String, Vec<String>>,
    /// The patterns of each registered rule, normalized at registration:
    /// a computation rule's left-side arguments or a typing rule's
    /// conclusion arguments. Not part of the snapshot.
    pub rule_patterns: BTreeMap<String, Vec<Term>>,
    /// Every rule theorem, computation or typing, in registration order.
    pub rule_order: Vec<String>,
    /// Module receipts of a compiled-module replay: module name to content digest.
    pub receipts: BTreeMap<String, String>,
}

fn string_list(value: &Value, what: &str) -> Result<Vec<String>> {
    match value {
        Value::Array(items) => items
            .iter()
            .map(|item| match item {
                Value::String(text) => Ok(text.clone()),
                _ => fail(format!("malformed {what}")),
            })
            .collect(),
        _ => fail(format!("malformed {what}")),
    }
}

fn index_list(value: &Value, what: &str) -> Result<Vec<usize>> {
    match value {
        Value::Array(items) => items
            .iter()
            .map(|item| natural_int(item).ok_or_else(|| crate::support::CheckError(format!("malformed {what}"))))
            .collect(),
        _ => fail(format!("malformed {what}")),
    }
}

pub fn parse_recursive(raw: &Value) -> Result<Recursive> {
    let parameters = string_list(raw.get("parameters").unwrap_or(&Value::Null), "recursive parameters")?;
    let datatype = match raw.get("datatype") {
        Some(Value::String(text)) => text.clone(),
        _ => return fail("malformed recursive datatype"),
    };
    let decreasing_parameter = natural_int(raw.get("decreasingParameter").unwrap_or(&Value::Null))
        .ok_or_else(|| crate::support::CheckError("malformed decreasing parameter".into()))?;
    let admission = match raw.get("admission") {
        Some(Value::String(text)) => text.clone(),
        _ => return fail("malformed recursive admission"),
    };
    let equations = match raw.get("equations") {
        Some(Value::Array(items)) => items
            .iter()
            .map(|item| {
                let patterns = match item.get("patterns") {
                    Some(Value::Array(patterns)) => patterns.iter().map(Pattern::from_json).collect::<Result<Vec<_>>>()?,
                    _ => return fail("malformed recursive equation"),
                };
                let body = Term::from_json(item.get("body").unwrap_or(&Value::Null))?;
                Ok(Equation { patterns, body })
            })
            .collect::<Result<Vec<_>>>()?,
        _ => return fail("malformed recursive equations"),
    };
    Ok(Recursive { raw: raw.clone(), parameters, datatype, decreasing_parameter, equations, admission })
}

pub fn parse_datatype(raw: &Value) -> Result<Datatype> {
    let predicate = match raw.get("predicate") {
        Some(Value::String(text)) if !text.is_empty() => text.clone(),
        _ => return fail("malformed datatype predicate"),
    };
    let parameters = match raw.get("parameters") {
        Some(value) => string_list(value, "datatype parameters")?,
        None => Vec::new(),
    };
    let constructors = match raw.get("constructors") {
        Some(Value::Array(items)) if !items.is_empty() => items
            .iter()
            .map(|item| {
                let name = match item.get("name") {
                    Some(Value::String(text)) if !text.is_empty() => text.clone(),
                    _ => return fail("malformed constructor"),
                };
                let arity = natural_int(item.get("arity").unwrap_or(&Value::Null))
                    .ok_or_else(|| crate::support::CheckError("malformed constructor".into()))?;
                let recursive_fields = match item.get("recursiveFields") {
                    Some(value) => index_list(value, "recursive fields")?,
                    None => Vec::new(),
                };
                let parameter_fields = match item.get("parameterFields") {
                    Some(Value::Array(fields)) => fields
                        .iter()
                        .map(|entry| {
                            let field = natural_int(entry.get("field").unwrap_or(&Value::Null));
                            let parameter = natural_int(entry.get("parameter").unwrap_or(&Value::Null));
                            match (field, parameter) {
                                (Some(field), Some(parameter)) => Ok((field, parameter)),
                                _ => fail("bad parameter fields"),
                            }
                        })
                        .collect::<Result<Vec<_>>>()?,
                    None => Vec::new(),
                    _ => return fail("bad parameter fields"),
                };
                Ok(Constructor { name, arity, recursive_fields, parameter_fields })
            })
            .collect::<Result<Vec<_>>>()?,
        _ => return fail("malformed datatype"),
    };
    Ok(Datatype { raw: raw.clone(), predicate, parameters, constructors })
}

fn pairs<'a>(snapshot: &'a Value, key: &str) -> Result<Vec<(&'a str, &'a Value)>> {
    match snapshot.get(key) {
        Some(Value::Array(items)) => items
            .iter()
            .map(|item| match item {
                Value::Array(pair) if pair.len() == 2 => match &pair[0] {
                    Value::String(name) => Ok((name.as_str(), &pair[1])),
                    _ => fail("malformed environment snapshot"),
                },
                _ => fail("malformed environment snapshot"),
            })
            .collect(),
        _ => fail("malformed environment snapshot"),
    }
}

/// The entries of `result` absent from `base`, after checking that every
/// entry of `base` is unchanged in `result`.
fn added<T: Clone>(result: &BTreeMap<String, T>, base: &BTreeMap<String, T>, same: impl Fn(&T, &T) -> bool, what: &str) -> Result<BTreeMap<String, T>> {
    for (name, item) in base {
        match result.get(name) {
            Some(replayed) if same(replayed, item) => {}
            _ => return fail(format!("replay changed the earlier {what} {name}")),
        }
    }
    Ok(result.iter().filter(|(name, _)| !base.contains_key(*name)).map(|(name, item)| (name.clone(), item.clone())).collect())
}

/// The rules `result` registers beyond `base`, after checking that every
/// rule list of `base` is a prefix of the same list in `result`.
fn added_rules(result: &BTreeMap<String, Vec<String>>, base: &BTreeMap<String, Vec<String>>) -> Result<BTreeMap<String, Vec<String>>> {
    for (name, rules) in base {
        match result.get(name) {
            Some(replayed) if replayed.len() >= rules.len() && replayed[..rules.len()] == rules[..] => {}
            _ => return fail(format!("replay changed the earlier rules of {name}")),
        }
    }
    Ok(result
        .iter()
        .filter_map(|(name, rules)| {
            let start = base.get(name).map(Vec::len).unwrap_or(0);
            (rules.len() > start).then(|| (name.clone(), rules[start..].to_vec()))
        })
        .collect())
}

/// What a registered rule's statement `∀ x̄, G₁ → … → Gₘ → C` concludes.
pub enum RuleConclusion<'a> {
    /// A computation rule `f(p̄) = B`.
    Equation(&'a str, &'a [Term], &'a Term),
    /// A typing rule `P(q̄)`.
    Typing(&'a str, &'a [Term]),
}

/// A rule statement split into its variables, guards, and conclusion.
pub struct RuleShape<'a> {
    pub variables: Vec<&'a str>,
    pub guards: Vec<&'a Formula>,
    pub conclusion: Option<RuleConclusion<'a>>,
}

/// Strip the leading universal quantifiers, then the chain of implications.
pub fn rule_shape(statement: &Formula) -> RuleShape<'_> {
    let mut body = statement;
    let mut variables = Vec::new();
    while let Formula::Forall(variable, inner) = body {
        variables.push(variable.as_str());
        body = inner;
    }
    let mut guards = Vec::new();
    while let Formula::Imp(left, right) = body {
        guards.push(left.as_ref());
        body = right;
    }
    let conclusion = match body {
        Formula::Pred(name, args) if !args.is_empty() => Some(RuleConclusion::Typing(name.as_str(), args.as_slice())),
        Formula::Eq(left, right) => match left.as_ref() {
            Term::App(name, args) => Some(RuleConclusion::Equation(name.as_str(), args.as_slice(), right.as_ref())),
            _ => None,
        },
        _ => None,
    };
    RuleShape { variables, guards, conclusion }
}

fn term_variables<'a>(term: &'a Term, into: &mut std::collections::BTreeSet<&'a str>) {
    match term {
        Term::Var(name) => {
            into.insert(name.as_str());
        }
        Term::App(_, args) => args.iter().for_each(|arg| term_variables(arg, into)),
        Term::Nat(_) => {}
    }
}

impl Environment {
    /// Whether a theorem is registered as a computation or typing rule.
    pub fn is_rule_theorem(&self, theorem: &str) -> bool {
        self.computation_rules.values().chain(self.typing_rules.values()).any(|rules| rules.iter().any(|item| item == theorem))
    }

    /// Check that a theorem has the shape of a computation or typing rule:
    /// distinct variables, every one mentioned by the patterns, every guard a
    /// predicate whose last argument is a variable, and a computation rule's
    /// function declared and neither `zero`, `succ`, nor a constructor.
    /// Returns whether it is a typing rule, and the function or predicate.
    pub fn classify_rule(&self, theorem: &str) -> Result<(bool, String, Vec<Term>)> {
        let statement = match self.theorems.get(theorem) {
            Some(statement) => statement,
            None => return fail(format!("unknown theorem for a computation rule: {theorem}")),
        };
        let shape = rule_shape(statement);
        let distinct: std::collections::BTreeSet<&str> = shape.variables.iter().copied().collect();
        if distinct.len() != shape.variables.len() {
            return fail(format!("computation rule {theorem} rebinds a variable"));
        }
        let binds_all = |patterns: &[Term]| {
            let mut bound = std::collections::BTreeSet::new();
            patterns.iter().for_each(|pattern| term_variables(pattern, &mut bound));
            shape.variables.iter().all(|name| bound.contains(name))
        };
        let guards_ok = shape.guards.iter().all(|guard| matches!(guard, Formula::Pred(..)));
        let (typing, name, patterns) = match shape.conclusion {
            Some(RuleConclusion::Typing(name, patterns)) => (true, name, patterns),
            Some(RuleConclusion::Equation(name, patterns, _)) => {
                if name == "zero" || name == "succ" || self.is_constructor(name) || !self.functions.contains_key(name) {
                    return fail(format!("computation rule {theorem} must rewrite a declared function that is not a constructor"));
                }
                (false, name, patterns)
            }
            None => return fail(format!("computation rule {theorem} must conclude f(patterns) = term or a predicate")),
        };
        if !binds_all(patterns) {
            return fail(format!("computation rule {theorem} must bind every variable in its patterns"));
        }
        if !guards_ok {
            return fail(format!("computation rule {theorem} has a guard that is not a predicate"));
        }
        // Patterns meet values as evaluation leaves them: each is normalized
        // once, its variables opaque, under the rules registered so far.
        let normalized = patterns.iter().map(|pattern| crate::compute::normalize_pattern(self, pattern)).collect::<Result<Vec<_>>>()?;
        if !binds_all(&normalized) {
            return fail(format!("computation rule {theorem} loses a variable when its patterns are evaluated"));
        }
        Ok((typing, name.to_string(), normalized))
    }

    /// The `registerComputationRule` admission: append the theorem to the
    /// rules of its function, or to the typing rules of its predicate.
    pub fn register_computation_rule(&mut self, theorem: &str) -> Result<()> {
        if !self.theorems.contains_key(theorem) {
            return fail(format!("unknown theorem for a computation rule: {theorem}"));
        }
        if self.is_rule_theorem(theorem) {
            // A lifted lambda's law registered again, by a module that does
            // not import the first, is the same rule and adds nothing.
            if lifted_law(theorem) {
                return Ok(());
            }
            return fail(format!("duplicate computation rule: {theorem}"));
        }
        let (typing, name, patterns) = self.classify_rule(theorem)?;
        let table = if typing { &mut self.typing_rules } else { &mut self.computation_rules };
        table.entry(name).or_default().push(theorem.to_string());
        self.rule_patterns.insert(theorem.to_string(), patterns);
        self.rule_order.push(theorem.to_string());
        Ok(())
    }

    /// An environment whose digest is computed from the given snapshot JSON,
    /// which must match the document's digest.
    pub fn from_document(document: &Value) -> Result<Environment> {
        if document.get("format") != Some(&Value::String("grace17.environment".into()))
            || document.get("version") != Some(&Value::Number(1.into()))
        {
            return fail("unsupported GRACE17 environment");
        }
        let snapshot = document.get("kernel").ok_or_else(|| crate::support::CheckError("unsupported GRACE17 environment".into()))?;
        let actual = sha256_hex(canonical(snapshot)?.as_bytes());
        if document.get("digest") != Some(&Value::String(actual.clone())) {
            return fail("environment digest mismatch");
        }
        let mut result = Environment {
            capabilities: snapshot.get("capabilities").cloned().unwrap_or(Value::Object(Map::new())),
            digest: actual,
            functions: BTreeMap::new(),
            predicates: BTreeMap::new(),
            axioms: BTreeMap::new(),
            theorems: BTreeMap::new(),
            definitions: BTreeMap::new(),
            datatypes: BTreeMap::new(),
            recursive: BTreeMap::new(),
            bodies: BTreeMap::new(),
            computation_rules: BTreeMap::new(),
            typing_rules: BTreeMap::new(),
            rule_patterns: BTreeMap::new(),
            rule_order: Vec::new(),
            receipts: BTreeMap::new(),
        };
        for (name, arity) in pairs(snapshot, "functions")? {
            result.functions.insert(name.to_string(), natural_int(arity).ok_or_else(|| crate::support::CheckError("bad arity".into()))?);
        }
        for (name, arity) in pairs(snapshot, "predicates")? {
            result.predicates.insert(name.to_string(), natural_int(arity).ok_or_else(|| crate::support::CheckError("bad arity".into()))?);
        }
        for (name, formula) in pairs(snapshot, "axioms")? {
            result.axioms.insert(name.to_string(), Formula::from_json(formula)?);
        }
        for (name, formula) in pairs(snapshot, "theorems")? {
            result.theorems.insert(name.to_string(), Formula::from_json(formula)?);
        }
        for (name, record) in pairs(snapshot, "definitions")? {
            let kind = match record.get("kind") {
                Some(Value::String(text)) => text.clone(),
                _ => return fail("malformed definition record"),
            };
            let parameters = string_list(record.get("parameters").unwrap_or(&Value::Null), "definition parameters")?;
            let properties = pairs(record, "properties")?
                .into_iter()
                .map(|(property, formula)| Ok((property.to_string(), Formula::from_json(formula)?)))
                .collect::<Result<Vec<_>>>()?;
            result.definitions.insert(name.to_string(), Definition { kind, parameters, properties });
        }
        for (name, record) in pairs(snapshot, "datatypes")? {
            result.datatypes.insert(name.to_string(), parse_datatype(record)?);
        }
        for (name, record) in pairs(snapshot, "recursiveFunctions")? {
            result.recursive.insert(name.to_string(), parse_recursive(record)?);
        }
        for (name, record) in pairs(snapshot, "functionBodies")? {
            let parameters = string_list(record.get("parameters").unwrap_or(&Value::Null), "function body parameters")?;
            let body = Term::from_json(record.get("body").unwrap_or(&Value::Null))?;
            result.bodies.insert(name.to_string(), Body { parameters, body });
        }
        // Rule tables are present only when some rule is registered. Each
        // listed theorem appears exactly once in `ruleOrder`, and the rules
        // are installed in that order, each normalized under those before it.
        let mut listed: BTreeMap<String, (bool, String)> = BTreeMap::new();
        let mut expected: [BTreeMap<String, Vec<String>>; 2] = [BTreeMap::new(), BTreeMap::new()];
        for (key, typing) in [("computationRules", false), ("typingRules", true)] {
            if snapshot.get(key).is_none() {
                continue;
            }
            for (name, list) in pairs(snapshot, key)? {
                let theorems = string_list(list, "rule list")?;
                if theorems.is_empty() || expected[typing as usize].contains_key(name) {
                    return fail("malformed environment snapshot");
                }
                for theorem in &theorems {
                    if listed.insert(theorem.clone(), (typing, name.to_string())).is_some() {
                        return fail(format!("rule {theorem} is listed twice in the environment snapshot"));
                    }
                }
                expected[typing as usize].insert(name.to_string(), theorems);
            }
        }
        let order = match snapshot.get("ruleOrder") {
            Some(value) => {
                let order = string_list(value, "rule order")?;
                if order.is_empty() {
                    return fail("malformed environment snapshot");
                }
                order
            }
            None => Vec::new(),
        };
        let distinct: std::collections::BTreeSet<&String> = order.iter().collect();
        if distinct.len() != order.len() || order.len() != listed.len() || order.iter().any(|item| !listed.contains_key(item)) {
            return fail("environment rule order does not list every rule exactly once");
        }
        for theorem in order {
            let (kind, key, patterns) = result.classify_rule(&theorem)?;
            if Some(&(kind, key.clone())) != listed.get(&theorem) {
                return fail(format!("malformed rule {theorem} in the environment snapshot"));
            }
            let table = if kind { &mut result.typing_rules } else { &mut result.computation_rules };
            table.entry(key).or_default().push(theorem.clone());
            result.rule_patterns.insert(theorem.clone(), patterns);
            result.rule_order.push(theorem);
        }
        if result.computation_rules != expected[0] || result.typing_rules != expected[1] {
            return fail("environment rule lists disagree with the rule order");
        }
        Ok(result)
    }

    pub fn from_file(path: &str) -> Result<Environment> {
        let text = crate::support::read_text(path)?;
        let document = crate::support::parse_json(&text)?;
        Environment::from_document(&document)
    }

    /// An empty environment of a foundation profile, before any axiom.
    pub fn empty_foundation(profile: &str) -> Result<Environment> {
        if !matches!(profile, "ZF" | "ZFC" | "ZFG") {
            return fail(format!("unsupported foundation profile: {profile}"));
        }
        // Exactly the capability object of the reference checkers; the
        // digest of the foundation depends on these keys and no others.
        let mut capabilities = Map::new();
        capabilities.insert("separation".into(), Value::Bool(true));
        capabilities.insert("replacement".into(), Value::Bool(true));
        capabilities.insert("inductiveDefinitions".into(), Value::Bool(true));
        capabilities.insert("setTheory".into(), Value::String(profile.into()));
        Ok(Environment {
            capabilities: Value::Object(capabilities),
            digest: String::new(),
            functions: BTreeMap::new(),
            predicates: BTreeMap::new(),
            axioms: BTreeMap::new(),
            theorems: BTreeMap::new(),
            definitions: BTreeMap::new(),
            datatypes: BTreeMap::new(),
            recursive: BTreeMap::new(),
            bodies: BTreeMap::new(),
            computation_rules: BTreeMap::new(),
            typing_rules: BTreeMap::new(),
            rule_patterns: BTreeMap::new(),
            rule_order: Vec::new(),
            receipts: BTreeMap::new(),
        })
    }

    pub fn capability(&self, name: &str) -> bool {
        self.capabilities.get(name) == Some(&Value::Bool(true))
    }

    pub fn profile(&self) -> Option<&str> {
        self.capabilities.get("setTheory").and_then(Value::as_str)
    }

    fn sorted<'a, T>(map: &'a BTreeMap<String, T>) -> Vec<(&'a String, &'a T)> {
        let mut items: Vec<(&String, &T)> = map.iter().collect();
        items.sort_by(|left, right| utf16_compare(left.0, right.0));
        items
    }

    /// The canonical snapshot whose SHA-256 is the digest.
    pub fn snapshot(&self) -> Value {
        let arity_pairs = |map: &BTreeMap<String, usize>| {
            Value::Array(
                Self::sorted(map)
                    .into_iter()
                    .map(|(name, arity)| Value::Array(vec![Value::String(name.clone()), Value::Number((*arity as u64).into())]))
                    .collect(),
            )
        };
        let formula_pairs = |map: &BTreeMap<String, Formula>| {
            Value::Array(
                Self::sorted(map)
                    .into_iter()
                    .map(|(name, formula)| Value::Array(vec![Value::String(name.clone()), formula.to_json()]))
                    .collect(),
            )
        };
        let definitions = Value::Array(
            Self::sorted(&self.definitions)
                .into_iter()
                .map(|(name, item)| {
                    let mut properties: Vec<&(String, Formula)> = item.properties.iter().collect();
                    properties.sort_by(|left, right| utf16_compare(&left.0, &right.0));
                    let mut record = Map::new();
                    record.insert("kind".into(), Value::String(item.kind.clone()));
                    record.insert("parameters".into(), Value::Array(item.parameters.iter().map(|p| Value::String(p.clone())).collect()));
                    record.insert(
                        "properties".into(),
                        Value::Array(
                            properties
                                .into_iter()
                                .map(|(property, formula)| Value::Array(vec![Value::String(property.clone()), formula.to_json()]))
                                .collect(),
                        ),
                    );
                    Value::Array(vec![Value::String(name.clone()), Value::Object(record)])
                })
                .collect(),
        );
        let datatypes = Value::Array(
            Self::sorted(&self.datatypes)
                .into_iter()
                .map(|(name, item)| Value::Array(vec![Value::String(name.clone()), item.raw.clone()]))
                .collect(),
        );
        let recursive = Value::Array(
            Self::sorted(&self.recursive)
                .into_iter()
                .map(|(name, item)| Value::Array(vec![Value::String(name.clone()), item.raw.clone()]))
                .collect(),
        );
        let bodies = Value::Array(
            Self::sorted(&self.bodies)
                .into_iter()
                .map(|(name, item)| {
                    let mut record = Map::new();
                    record.insert("parameters".into(), Value::Array(item.parameters.iter().map(|p| Value::String(p.clone())).collect()));
                    record.insert("body".into(), item.body.to_json());
                    Value::Array(vec![Value::String(name.clone()), Value::Object(record)])
                })
                .collect(),
        );
        let mut snapshot = Map::new();
        snapshot.insert("capabilities".into(), self.capabilities.clone());
        snapshot.insert("functions".into(), arity_pairs(&self.functions));
        snapshot.insert("predicates".into(), arity_pairs(&self.predicates));
        snapshot.insert("axioms".into(), formula_pairs(&self.axioms));
        snapshot.insert("theorems".into(), formula_pairs(&self.theorems));
        snapshot.insert("definitions".into(), definitions);
        snapshot.insert("datatypes".into(), datatypes);
        snapshot.insert("recursiveFunctions".into(), recursive);
        snapshot.insert("functionBodies".into(), bodies);
        // Present only when some rule is registered, so environments without
        // rules keep their digests.
        let rule_pairs = |map: &BTreeMap<String, Vec<String>>| {
            Value::Array(
                Self::sorted(map)
                    .into_iter()
                    .map(|(name, rules)| {
                        Value::Array(vec![Value::String(name.clone()), Value::Array(rules.iter().map(|item| Value::String(item.clone())).collect())])
                    })
                    .collect(),
            )
        };
        if !self.computation_rules.is_empty() {
            snapshot.insert("computationRules".into(), rule_pairs(&self.computation_rules));
        }
        if !self.typing_rules.is_empty() {
            snapshot.insert("typingRules".into(), rule_pairs(&self.typing_rules));
        }
        // Every rule theorem in registration order, which normalizing a
        // rule's patterns depends on.
        if !self.rule_order.is_empty() {
            snapshot.insert("ruleOrder".into(), Value::Array(self.rule_order.iter().map(|item| Value::String(item.clone())).collect()));
        }
        Value::Object(snapshot)
    }

    pub fn refresh_digest(&mut self) -> Result<String> {
        self.digest = sha256_hex(canonical(&self.snapshot())?.as_bytes());
        Ok(self.digest.clone())
    }

    /// The declarations this environment adds to `base`, as an environment
    /// holding only those: what one module's replay over `base` admitted.
    /// Replay only adds declarations, so a changed or missing declaration of
    /// `base` is rejected.
    pub fn extension_of(&self, base: &Environment) -> Result<Environment> {
        if self.capabilities != base.capabilities {
            return fail("replay changed the environment capabilities");
        }
        let same_definition = |left: &Definition, right: &Definition| {
            left.kind == right.kind && left.parameters == right.parameters && left.properties == right.properties
        };
        Ok(Environment {
            capabilities: self.capabilities.clone(),
            digest: String::new(),
            functions: added(&self.functions, &base.functions, |a, b| a == b, "function")?,
            predicates: added(&self.predicates, &base.predicates, |a, b| a == b, "predicate")?,
            axioms: added(&self.axioms, &base.axioms, |a, b| a == b, "axiom")?,
            theorems: added(&self.theorems, &base.theorems, |a, b| a == b, "theorem")?,
            definitions: added(&self.definitions, &base.definitions, same_definition, "definition")?,
            datatypes: added(&self.datatypes, &base.datatypes, |a, b| a.raw == b.raw, "datatype")?,
            recursive: added(&self.recursive, &base.recursive, |a, b| a.raw == b.raw, "recursive function")?,
            bodies: added(&self.bodies, &base.bodies, |a, b| a.parameters == b.parameters && a.body == b.body, "function body")?,
            computation_rules: added_rules(&self.computation_rules, &base.computation_rules)?,
            typing_rules: added_rules(&self.typing_rules, &base.typing_rules)?,
            rule_patterns: self.rule_patterns.iter().filter(|(name, _)| !base.rule_patterns.contains_key(*name)).map(|(k, v)| (k.clone(), v.clone())).collect(),
            rule_order: {
                let prefix = base.rule_order.len();
                if self.rule_order.len() < prefix || self.rule_order[..prefix] != base.rule_order[..] {
                    return fail("replay changed the earlier rule order");
                }
                self.rule_order[prefix..].to_vec()
            },
            receipts: BTreeMap::new(),
        })
    }

    /// Add an extension computed by `extension_of` under the freshness
    /// conditions its replay met: every logical symbol, axiom, theorem,
    /// datatype, recursive function, and body it adds must be new here.
    /// Extensions checked over smaller environments then combine to exactly
    /// the environment that replaying their modules in sequence produces.
    /// The digest is left stale; the caller refreshes it.
    pub fn merge_extension(&mut self, extension: &Environment) -> Result<()> {
        if extension.capabilities != self.capabilities {
            return fail("extension belongs to a different foundation");
        }
        // A lifted lambda or set-builder both sides define identically is one definition.
        let shared = |name: &String| {
            (lifted_symbol(name) || lifted_separation(name))
                && match (self.definitions.get(name), extension.definitions.get(name)) {
                    (Some(left), Some(right)) => same_definition(left, right),
                    _ => false,
                }
        };
        for name in extension.functions.keys().chain(extension.predicates.keys()).chain(extension.definitions.keys()) {
            if !shared(name) {
                self.fresh_name(name)?;
            }
        }
        for name in extension.axioms.keys() {
            if self.axioms.contains_key(name) || self.theorems.contains_key(name) {
                return fail(format!("duplicate theorem or axiom: {name}"));
            }
        }
        for (name, formula) in &extension.theorems {
            let again = lifted_symbol(name.split('.').next().unwrap_or(""))
                && self.theorems.get(name).is_some_and(|existing| same_formula(existing, formula));
            if self.axioms.contains_key(name) || (self.theorems.contains_key(name) && !again) {
                return fail(format!("duplicate theorem or axiom: {name}"));
            }
        }
        let clashes = [
            ("datatype", extension.datatypes.keys().find(|name| self.datatypes.contains_key(*name))),
            ("recursive function", extension.recursive.keys().find(|name| self.recursive.contains_key(*name))),
            ("function body", extension.bodies.keys().find(|name| self.bodies.contains_key(*name))),
        ];
        if let Some((what, Some(name))) = clashes.into_iter().find(|(_, name)| name.is_some()) {
            return fail(format!("duplicate {what}: {name}"));
        }
        // A lifted lambda's rule both sides register is one rule.
        let repeated: BTreeSet<String> = extension
            .computation_rules
            .values()
            .chain(extension.typing_rules.values())
            .flatten()
            .filter(|theorem| self.is_rule_theorem(theorem))
            .cloned()
            .collect();
        if let Some(theorem) = repeated.iter().find(|theorem| !lifted_law(theorem)) {
            return fail(format!("duplicate computation rule: {theorem}"));
        }
        self.functions.extend(extension.functions.iter().map(|(k, v)| (k.clone(), *v)));
        self.predicates.extend(extension.predicates.iter().map(|(k, v)| (k.clone(), *v)));
        self.axioms.extend(extension.axioms.iter().map(|(k, v)| (k.clone(), v.clone())));
        self.theorems.extend(extension.theorems.iter().map(|(k, v)| (k.clone(), v.clone())));
        self.definitions.extend(extension.definitions.iter().map(|(k, v)| (k.clone(), v.clone())));
        self.datatypes.extend(extension.datatypes.iter().map(|(k, v)| (k.clone(), v.clone())));
        self.recursive.extend(extension.recursive.iter().map(|(k, v)| (k.clone(), v.clone())));
        self.bodies.extend(extension.bodies.iter().map(|(k, v)| (k.clone(), v.clone())));
        // Rules append in merge order, which is replay order; a theorem is
        // registered at most once.
        self.rule_patterns.extend(
            extension.rule_patterns.iter().filter(|(k, _)| !repeated.contains(*k)).map(|(k, v)| (k.clone(), v.clone())),
        );
        self.rule_order.extend(extension.rule_order.iter().filter(|theorem| !repeated.contains(*theorem)).cloned());
        for (table, added) in [(&mut self.computation_rules, &extension.computation_rules), (&mut self.typing_rules, &extension.typing_rules)] {
            for (name, rules) in added {
                table.entry(name.clone()).or_default().extend(rules.iter().filter(|theorem| !repeated.contains(*theorem)).cloned());
            }
        }
        Ok(())
    }

    pub fn property(&self, name: &str, property: &str) -> Option<&Formula> {
        self.definitions
            .get(name)
            .and_then(|definition| definition.properties.iter().find(|(key, _)| key == property).map(|(_, formula)| formula))
    }

    pub fn is_constructor(&self, name: &str) -> bool {
        self.datatypes.values().any(|datatype| datatype.constructors.iter().any(|ctor| ctor.name == name))
    }

    pub fn constructor(&self, name: &str) -> Option<&Constructor> {
        self.datatypes.values().flat_map(|datatype| datatype.constructors.iter()).find(|ctor| ctor.name == name)
    }

    /// A logical symbol is fresh when no function, predicate, or definition
    /// already uses it, as in the reference checkers.
    pub fn fresh_name(&self, name: &str) -> Result<()> {
        if name.is_empty() || self.functions.contains_key(name) || self.predicates.contains_key(name) || self.definitions.contains_key(name) {
            return fail(format!("duplicate logical symbol: {name}"));
        }
        Ok(())
    }

    pub fn check_parameters(&self, parameters: &[String]) -> Result<()> {
        let mut seen = std::collections::BTreeSet::new();
        for parameter in parameters {
            if parameter.is_empty() || !seen.insert(parameter.clone()) {
                return fail("duplicate or empty parameter");
            }
        }
        Ok(())
    }

    /// Every application is a declared function at its arity.
    pub fn check_term(&self, term: &Term) -> Result<()> {
        match term {
            Term::Var(name) => {
                if name.is_empty() {
                    return fail("empty variable");
                }
                Ok(())
            }
            Term::Nat(_) => Ok(()),
            Term::App(fn_name, args) => {
                if self.functions.get(fn_name) != Some(&args.len()) {
                    return fail(format!("unknown or misapplied function {fn_name}"));
                }
                for arg in args {
                    self.check_term(arg)?;
                }
                Ok(())
            }
        }
    }

    pub fn check_formula(&self, formula: &Formula) -> Result<()> {
        match formula {
            Formula::Bottom => Ok(()),
            Formula::Eq(left, right) => {
                self.check_term(left)?;
                self.check_term(right)
            }
            Formula::Pred(name, args) => {
                if self.predicates.get(name) != Some(&args.len()) {
                    return fail(format!("unknown or misapplied predicate {name}"));
                }
                for arg in args {
                    self.check_term(arg)?;
                }
                Ok(())
            }
            Formula::Imp(left, right) | Formula::And(left, right) | Formula::Or(left, right) | Formula::Iff(left, right) => {
                self.check_formula(left)?;
                self.check_formula(right)
            }
            Formula::Forall(variable, body) | Formula::Exists(variable, body) => {
                if variable.is_empty() {
                    return fail("empty bound variable");
                }
                self.check_formula(body)
            }
        }
    }

    pub fn record_definition(&mut self, name: &str, kind: &str, parameters: &[String], properties: Vec<(String, Formula)>) -> Result<()> {
        for (_, formula) in &properties {
            self.check_formula(formula)?;
            if !crate::ast::free_formula(formula).is_empty() {
                return fail(format!("definition property of {name} is not closed"));
            }
        }
        self.definitions.insert(name.to_string(), Definition { kind: kind.to_string(), parameters: parameters.to_vec(), properties });
        Ok(())
    }

    pub fn add_axiom(&mut self, name: &str, formula: Formula) -> Result<()> {
        if name.is_empty() || self.axioms.contains_key(name) || self.theorems.contains_key(name) {
            return fail(format!("duplicate proposition name: {name}"));
        }
        self.check_formula(&formula)?;
        if !crate::ast::free_formula(&formula).is_empty() {
            return fail(format!("axiom {name} is not closed"));
        }
        self.axioms.insert(name.to_string(), formula);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::{pred, v};

    fn foundation() -> Environment {
        let mut env = Environment::empty_foundation("ZFG").unwrap();
        env.predicates.insert("in".into(), 2);
        env
    }

    #[test]
    fn extensions_merge_to_the_sequential_environment() {
        let base = foundation();
        let mut left = base.clone();
        left.functions.insert("f".into(), 1);
        let mut right = base.clone();
        right.theorems.insert("t".into(), pred("in", vec![v("x"), v("x")]));
        let mut merged = base.clone();
        merged.merge_extension(&left.extension_of(&base).unwrap()).unwrap();
        merged.merge_extension(&right.extension_of(&base).unwrap()).unwrap();
        let mut sequential = left.clone();
        sequential.theorems.insert("t".into(), pred("in", vec![v("x"), v("x")]));
        assert_eq!(merged.refresh_digest().unwrap(), sequential.refresh_digest().unwrap());
    }

    #[test]
    fn merge_rejects_a_name_two_extensions_add() {
        let base = foundation();
        let mut left = base.clone();
        left.functions.insert("f".into(), 1);
        let mut right = base.clone();
        right.predicates.insert("f".into(), 1);
        let mut merged = base.clone();
        merged.merge_extension(&left.extension_of(&base).unwrap()).unwrap();
        assert!(merged.merge_extension(&right.extension_of(&base).unwrap()).is_err());
    }

    #[test]
    fn extension_rejects_a_changed_declaration() {
        let base = foundation();
        let mut changed = base.clone();
        changed.predicates.insert("in".into(), 3);
        assert!(changed.extension_of(&base).is_err());
    }
}
