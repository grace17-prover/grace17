// Ground computation: the checked equation interpreter with the admitted
// big-integer shortcuts, and rational class equality.
// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

use crate::ast::{app, eq, forall, imp, nat, natural_value, pred, v, Formula, Pattern, Term};
use crate::environment::{rule_shape, Environment, Equation, Recursive, RuleConclusion};
use crate::support::{fail, Result};
use num_bigint::BigUint;
use num_traits::{One, Zero};
use std::collections::{BTreeSet, HashMap};
use std::sync::atomic::{AtomicI64, Ordering};

/// Steps of ground evaluation one computation may spend; `--fuel` sets it.
static FUEL: AtomicI64 = AtomicI64::new(1_000_000);

pub fn set_fuel(steps: i64) {
    FUEL.store(steps, Ordering::Relaxed);
}

pub fn fuel() -> i64 {
    FUEL.load(Ordering::Relaxed)
}

/// A normalized value: an arbitrary-precision natural or an application.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Val {
    Nat(BigUint),
    App(String, Vec<Val>),
}

pub const NAT_MOD: &str = "Grace.Cumulus.Nat.Mod.";
pub const NAT_REC: &str = "Grace.Core.Nat.Rec.";
pub const BOOL_OPS: &str = "Grace.Core.Data.BoolOps.";
pub const BOOL: &str = "Grace.Core.Data.Bool.";
pub const RAT_OPS: &str = "Grace.Cumulus.Rat.Computable.RationalCellOps.";
pub const NAT_SUB: &str = "Grace.Cumulus.Nat.Subtraction.";
pub const NAT_DIV: &str = "Grace.Cumulus.Nat.Division.";

fn bind(name: &str) -> Pattern {
    Pattern::Bind(name.to_string())
}

fn ctor(name: &str, args: Vec<Pattern>) -> Pattern {
    Pattern::Ctor(name.to_string(), args)
}

fn equations_equal(actual: &[Equation], expected: &[(Vec<Pattern>, Term)]) -> bool {
    actual.len() == expected.len()
        && actual.iter().zip(expected).all(|(item, (patterns, body))| item.patterns == *patterns && item.body == *body)
}

/// Exact recognition of a structural recursion by its admitted equations.
fn exact(env: &Environment, name: &str, parameters: &[&str], expected: &[(Vec<Pattern>, Term)]) -> bool {
    exact_at(env, name, parameters, 0, expected)
}

/// Exact recognition of a structural recursion descending on the given parameter.
fn exact_at(env: &Environment, name: &str, parameters: &[&str], decreasing: usize, expected: &[(Vec<Pattern>, Term)]) -> bool {
    match env.recursive.get(name) {
        Some(record) => {
            record.admission == "structural"
                && record.decreasing_parameter == decreasing
                && record.parameters.iter().map(String::as_str).eq(parameters.iter().copied())
                && equations_equal(&record.equations, expected)
        }
        None => false,
    }
}

/// Exact recognition of an explicit (non-recursive) definition by its admitted body.
fn exact_body(env: &Environment, name: &str, parameters: &[&str], expected: &Term) -> bool {
    match env.bodies.get(name) {
        Some(record) => record.parameters.iter().map(String::as_str).eq(parameters.iter().copied()) && record.body == *expected,
        None => false,
    }
}

/// The natural decision procedures (equality, order, truncated subtraction)
/// recognized exactly from their admitted equations and helper equations.
pub fn decision_equations(env: &Environment, name: &str, allowed: Option<&BTreeSet<String>>) -> Option<(String, Vec<String>)> {
    let decision = if name == format!("{NAT_MOD}equalNat") {
        "equal"
    } else if name == format!("{RAT_OPS}less") {
        "less"
    } else if name == format!("{RAT_OPS}minus") {
        "minus"
    } else {
        return None;
    };
    let shared = vec![format!("{NAT_MOD}isZero"), format!("{NAT_REC}predecessor")];
    let dependencies: Vec<String> = if decision == "minus" {
        [shared, vec![format!("{NAT_MOD}chooseNat"), format!("{RAT_OPS}minus")]].concat()
    } else {
        [shared, vec![format!("{BOOL_OPS}not"), format!("{BOOL_OPS}and"), name.to_string()]].concat()
    };
    if !dependencies.iter().all(|item| allowed.map_or(true, |allowed| allowed.contains(item))) {
        return None;
    }
    let zero = ctor("zero", vec![]);
    let succ = |n: &str| ctor("succ", vec![bind(n)]);
    let is_zero = |n: &str| app(&format!("{NAT_MOD}isZero"), vec![v(n)]);
    let predecessor = |n: &str| app(&format!("{NAT_REC}predecessor"), vec![v(n)]);
    let nonzero = |n: &str| app(&format!("{BOOL_OPS}not"), vec![is_zero(n)]);
    let true_ = || app(&format!("{BOOL}true"), vec![]);
    let false_ = || app(&format!("{BOOL}false"), vec![]);

    let helpers = exact(env, &format!("{NAT_MOD}isZero"), &["n"], &[(vec![zero.clone()], true_()), (vec![succ("n")], false_())])
        && exact(
            env,
            &format!("{NAT_REC}predecessor"),
            &["n"],
            &[(vec![zero.clone()], app("zero", vec![])), (vec![succ("n")], v("n"))],
        );
    let logical = if decision == "minus" {
        exact(
            env,
            &format!("{NAT_MOD}chooseNat"),
            &["condition", "yes", "no"],
            &[
                (vec![ctor(&format!("{BOOL}false"), vec![]), bind("yes"), bind("no")], v("no")),
                (vec![ctor(&format!("{BOOL}true"), vec![]), bind("yes"), bind("no")], v("yes")),
            ],
        )
    } else {
        exact(
            env,
            &format!("{BOOL_OPS}not"),
            &["b"],
            &[(vec![ctor(&format!("{BOOL}false"), vec![])], true_()), (vec![ctor(&format!("{BOOL}true"), vec![])], false_())],
        ) && exact(
            env,
            &format!("{BOOL_OPS}and"),
            &["a", "b"],
            &[
                (vec![ctor(&format!("{BOOL}false"), vec![]), bind("b")], false_()),
                (vec![ctor(&format!("{BOOL}true"), vec![]), bind("b")], v("b")),
            ],
        )
    };
    let (first, other) = if decision == "equal" { ("m", "n") } else { ("a", "b") };
    let base = if decision == "minus" {
        nat(0)
    } else if decision == "equal" {
        is_zero(other)
    } else {
        nonzero(other)
    };
    let recurse = app(name, vec![v(first), predecessor(other)]);
    let step = if decision == "minus" {
        app(&format!("{NAT_MOD}chooseNat"), vec![is_zero(other), app("succ", vec![v(first)]), recurse])
    } else {
        app(&format!("{BOOL_OPS}and"), vec![nonzero(other), recurse])
    };
    if helpers
        && logical
        && exact(env, name, &[first, other], &[(vec![zero, bind(other)], base), (vec![succ(first), bind(other)], step)])
    {
        Some((decision.to_string(), dependencies))
    } else {
        None
    }
}

/// The remainder's fixed dependency list: its own equations, the helper
/// equations, and the equality decision with the helpers that one names.
fn mod_definitions() -> Vec<String> {
    vec![
        format!("{NAT_MOD}mod"),
        format!("{NAT_MOD}nextRemainder"),
        format!("{NAT_MOD}chooseNat"),
        format!("{NAT_MOD}equalNat"),
        format!("{NAT_MOD}isZero"),
        format!("{NAT_REC}predecessor"),
        format!("{BOOL_OPS}not"),
        format!("{BOOL_OPS}and"),
    ]
}

/// The descent-by-ones natural operators (predecessor, truncated subtraction,
/// remainder, quotient) recognized exactly from their admitted equations and
/// helper equations, each with a fixed dependency list recorded whatever the
/// arguments are.
pub fn shortcut_equations(env: &Environment, name: &str, allowed: Option<&BTreeSet<String>>) -> Option<(String, Vec<String>)> {
    let shortcut = if name == format!("{NAT_REC}predecessor") {
        "predecessor"
    } else if name == format!("{NAT_SUB}sub") {
        "sub"
    } else if name == format!("{NAT_MOD}mod") {
        "mod"
    } else if name == format!("{NAT_DIV}quotientNat") {
        "quotient"
    } else {
        return None;
    };
    let dependencies: Vec<String> = match shortcut {
        "predecessor" => vec![format!("{NAT_REC}predecessor")],
        "sub" => vec![format!("{NAT_SUB}sub"), format!("{NAT_REC}predecessor")],
        "mod" => mod_definitions(),
        _ => [vec![format!("{NAT_DIV}quotientNat")], mod_definitions()].concat(),
    };
    if !dependencies.iter().all(|item| allowed.map_or(true, |allowed| allowed.contains(item))) {
        return None;
    }
    let zero = ctor("zero", vec![]);
    let succ = |n: &str| ctor("succ", vec![bind(n)]);
    let predecessor_name = format!("{NAT_REC}predecessor");
    let sub_name = format!("{NAT_SUB}sub");
    let mod_name = format!("{NAT_MOD}mod");
    let quotient_name = format!("{NAT_DIV}quotientNat");
    let choose_name = format!("{NAT_MOD}chooseNat");
    let equal_name = format!("{NAT_MOD}equalNat");
    let predecessor_exact =
        exact(env, &predecessor_name, &["n"], &[(vec![zero.clone()], app("zero", vec![])), (vec![succ("n")], v("n"))]);
    let recognized = if shortcut == "predecessor" {
        predecessor_exact
    } else if shortcut == "sub" {
        predecessor_exact
            && exact_at(
                env,
                &sub_name,
                &["m", "n"],
                1,
                &[
                    (vec![bind("m"), zero.clone()], v("m")),
                    (vec![bind("m"), succ("n")], app(&predecessor_name, vec![app(&sub_name, vec![v("m"), v("n")])])),
                ],
            )
    } else {
        // The remainder equations, shared by the quotient.
        let remainder = |n: &str, d: &str| app(&mod_name, vec![v(n), v(d)]);
        let mod_exact = decision_equations(env, &equal_name, allowed).is_some()
            && exact(
                env,
                &choose_name,
                &["condition", "yes", "no"],
                &[
                    (vec![ctor(&format!("{BOOL}false"), vec![]), bind("yes"), bind("no")], v("no")),
                    (vec![ctor(&format!("{BOOL}true"), vec![]), bind("yes"), bind("no")], v("yes")),
                ],
            )
            && exact_body(
                env,
                &format!("{NAT_MOD}nextRemainder"),
                &["d", "r"],
                &app(
                    &choose_name,
                    vec![app(&equal_name, vec![app("succ", vec![v("r")]), v("d")]), nat(0), app("succ", vec![v("r")])],
                ),
            )
            && exact(
                env,
                &mod_name,
                &["n", "d"],
                &[
                    (vec![zero.clone(), bind("d")], app("zero", vec![])),
                    (vec![succ("n"), bind("d")], app(&format!("{NAT_MOD}nextRemainder"), vec![v("d"), remainder("n", "d")])),
                ],
            );
        if shortcut == "mod" {
            mod_exact
        } else {
            mod_exact
                && exact(
                    env,
                    &quotient_name,
                    &["n", "d"],
                    &[
                        (vec![zero.clone(), bind("d")], app("zero", vec![])),
                        (
                            vec![succ("n"), bind("d")],
                            app(
                                &choose_name,
                                vec![
                                    app(&equal_name, vec![app("succ", vec![remainder("n", "d")]), v("d")]),
                                    app("succ", vec![app(&quotient_name, vec![v("n"), v("d")])]),
                                    app(&quotient_name, vec![v("n"), v("d")]),
                                ],
                            ),
                        ),
                    ],
                )
        }
    };
    if recognized {
        Some((shortcut.to_string(), dependencies))
    } else {
        None
    }
}

fn execute_shortcut(shortcut: &str, first: &BigUint, second: &BigUint) -> BigUint {
    match shortcut {
        "predecessor" => {
            if first.is_zero() {
                BigUint::zero()
            } else {
                first - BigUint::one()
            }
        }
        "sub" => {
            if first > second {
                first - second
            } else {
                BigUint::zero()
            }
        }
        // The remainder by zero never wraps, so n % 0 = n; the quotient by zero is zero.
        "mod" => {
            if second.is_zero() {
                first.clone()
            } else {
                first % second
            }
        }
        _ => {
            if second.is_zero() {
                BigUint::zero()
            } else {
                first / second
            }
        }
    }
}

pub fn equation_for<'a>(recursive: &'a Recursive, constructor: &str) -> Option<&'a Equation> {
    let position = recursive.decreasing_parameter;
    recursive.equations.iter().find(|equation| match equation.patterns.get(position) {
        Some(Pattern::Ctor(name, _)) => name == constructor,
        _ => false,
    })
}

pub fn match_pattern(pattern: &Pattern, value: &Val, bindings: &mut HashMap<String, Val>) -> bool {
    match pattern {
        Pattern::Bind(name) => {
            if let Some(previous) = bindings.get(name) {
                return previous == value;
            }
            bindings.insert(name.clone(), value.clone());
            true
        }
        Pattern::Ctor(name, args) if name == "zero" => args.is_empty() && *value == Val::Nat(BigUint::zero()),
        Pattern::Ctor(name, args) if name == "succ" => match value {
            Val::Nat(number) if args.len() == 1 && !number.is_zero() => {
                match_pattern(&args[0], &Val::Nat(number - BigUint::one()), bindings)
            }
            _ => false,
        },
        Pattern::Ctor(name, args) => match value {
            Val::App(head, items) => {
                head == name
                    && items.len() == args.len()
                    && args.iter().zip(items).all(|(child, item)| match_pattern(child, item, bindings))
            }
            Val::Nat(_) => false,
        },
    }
}

/// Match a computation rule's pattern, a term, against a value: a variable
/// binds (a second occurrence needs an equal value), a literal matches that
/// natural, `zero()` and `succ(p)` match naturals, and any other application
/// matches an application with the same head and arity.
pub fn match_rule(pattern: &Term, value: &Val, bindings: &mut HashMap<String, Val>) -> bool {
    match pattern {
        Term::Var(name) => {
            if let Some(previous) = bindings.get(name) {
                return previous == value;
            }
            bindings.insert(name.clone(), value.clone());
            true
        }
        Term::Nat(number) => matches!(value, Val::Nat(actual) if actual == number),
        Term::App(name, args) => {
            if name == "zero" && args.is_empty() && matches!(value, Val::Nat(actual) if actual.is_zero()) {
                return true;
            }
            if name == "succ" && args.len() == 1 {
                if let Val::Nat(actual) = value {
                    if !actual.is_zero() {
                        return match_rule(&args[0], &Val::Nat(actual - BigUint::one()), bindings);
                    }
                }
            }
            match value {
                Val::App(head, items) => {
                    head == name && items.len() == args.len() && args.iter().zip(items).all(|(child, item)| match_rule(child, item, bindings))
                }
                Val::Nat(_) => false,
            }
        }
    }
}

/// The reserved head of the opaque value a rule variable stands for while
/// its patterns are normalized; no rule or definition applies to it.
const OPAQUE: &str = "\u{0}pattern:";

/// Normalize a rule pattern once with the ground evaluator: no allow-list,
/// nothing recorded, each variable an opaque value, then the variables
/// substituted back in.
pub fn normalize_pattern(env: &Environment, term: &Term) -> Result<Term> {
    fn variables(term: &Term, bindings: &mut HashMap<String, Val>) {
        match term {
            Term::Var(name) => {
                bindings.insert(name.clone(), Val::App(format!("{OPAQUE}{name}"), vec![]));
            }
            Term::App(_, args) => args.iter().for_each(|arg| variables(arg, bindings)),
            Term::Nat(_) => {}
        }
    }
    fn restore(value: Val) -> Term {
        match value {
            Val::Nat(number) => Term::Nat(number),
            Val::App(head, args) if args.is_empty() && head.starts_with(OPAQUE) => Term::Var(head[OPAQUE.len()..].to_string()),
            Val::App(head, args) => Term::App(head, args.into_iter().map(restore).collect()),
        }
    }
    let mut bindings = HashMap::new();
    variables(term, &mut bindings);
    let mut evaluator = Evaluator::with_allowed(env, None);
    evaluator.fuel = 1_000_000;
    evaluator.pattern = true;
    Ok(restore(evaluator.evaluate(term, &bindings, None)?))
}

/// The parameter a selector equation returns: the position, after the first,
/// of the binder its body names.
fn selector_choice(equation: &Equation) -> Option<usize> {
    let name = match &equation.body {
        Term::Var(name) => name,
        _ => return None,
    };
    let index = equation.patterns.iter().position(|pattern| matches!(pattern, Pattern::Bind(item) if item == name))?;
    (index > 0).then_some(index)
}

/// A term with its variables replaced by their values, as a value of the same
/// shape, nothing evaluated.
fn close(term: &Term, bindings: &HashMap<String, Val>) -> Result<Val> {
    match term {
        Term::Nat(value) => Ok(Val::Nat(value.clone())),
        Term::Var(name) => match bindings.get(name) {
            Some(value) => Ok(value.clone()),
            None => fail(format!("ground computation contains free variable {name}")),
        },
        Term::App(fn_name, args) => Ok(Val::App(fn_name.clone(), args.iter().map(|arg| close(arg, bindings)).collect::<Result<Vec<_>>>()?)),
    }
}

fn find_recursive_call<'a>(term: &'a Term, name: &str, patterns: &[Pattern], position: usize, predecessor: &str) -> Option<&'a Term> {
    if let Term::App(fn_name, args) = term {
        if fn_name == name && args.len() == patterns.len() {
            let good = args.iter().enumerate().all(|(index, argument)| {
                let expected: Option<&str> = if index == position {
                    Some(predecessor)
                } else {
                    match &patterns[index] {
                        Pattern::Bind(variable) => Some(variable.as_str()),
                        _ => None,
                    }
                };
                matches!((argument, expected), (Term::Var(actual), Some(expected)) if actual == expected)
            });
            if good {
                return Some(term);
            }
        }
        for argument in args {
            if let Some(found) = find_recursive_call(argument, name, patterns, position, predecessor) {
                return Some(found);
            }
        }
    }
    None
}

fn is_other_body(term: &Term, patterns: &[Pattern], position: usize) -> bool {
    match term {
        Term::Var(name) => patterns
            .iter()
            .enumerate()
            .any(|(index, pattern)| index != position && matches!(pattern, Pattern::Bind(variable) if variable == name)),
        _ => false,
    }
}

fn is_successor_of(term: &Term, variable: Option<&str>) -> bool {
    match (term, variable) {
        (Term::App(fn_name, args), Some(variable)) => {
            fn_name == "succ" && args.len() == 1 && args[0] == Term::Var(variable.to_string())
        }
        _ => false,
    }
}

pub struct Evaluator<'a> {
    env: &'a Environment,
    /// The allow-list; `None` permits every definition and rule.
    allowed: Option<BTreeSet<String>>,
    fuel: i64,
    pub used: BTreeSet<String>,
    memo: HashMap<(String, Vec<Val>), Val>,
    prefixes: HashMap<(String, Vec<Val>), (BigUint, Val)>,
    classifications: HashMap<String, Option<(String, Vec<String>)>>,
    decisions: HashMap<String, Option<(String, Vec<String>)>>,
    shortcuts: HashMap<String, Option<(String, Vec<String>)>>,
    selectors: HashMap<String, bool>,
    /// Normalizing a rule pattern: succ of a non-natural stays succ(...).
    pattern: bool,
}

type Override = (String, Vec<Val>, Val);

impl<'a> Evaluator<'a> {
    pub fn new(env: &'a Environment, allowed: BTreeSet<String>) -> Self {
        Self::with_allowed(env, Some(allowed))
    }

    fn with_allowed(env: &'a Environment, allowed: Option<BTreeSet<String>>) -> Self {
        Evaluator {
            env,
            allowed,
            fuel: fuel(),
            used: BTreeSet::new(),
            memo: HashMap::new(),
            prefixes: HashMap::new(),
            classifications: HashMap::new(),
            decisions: HashMap::new(),
            shortcuts: HashMap::new(),
            selectors: HashMap::new(),
            pattern: false,
        }
    }

    fn permits(&self, name: &str) -> bool {
        self.allowed.as_ref().map_or(true, |allowed| allowed.contains(name))
    }

    fn spend(&mut self) -> Result<()> {
        self.fuel -= 1;
        if self.fuel < 0 {
            return fail("ground evaluation exhausted its fuel");
        }
        Ok(())
    }

    pub fn evaluate(&mut self, term: &Term, bindings: &HashMap<String, Val>, override_: Option<&Override>) -> Result<Val> {
        self.spend()?;
        match term {
            Term::Nat(value) => Ok(Val::Nat(value.clone())),
            Term::Var(name) => match bindings.get(name) {
                Some(value) => Ok(value.clone()),
                None => fail(format!("ground computation contains free variable {name}")),
            },
            Term::App(fn_name, args) => {
                // A selector, boolChoice(test, yes, no): its first argument,
                // then only the argument its equation chooses.
                if self.permits(fn_name) && self.is_selector(fn_name) {
                    let env = self.env;
                    let record = env.recursive.get(fn_name).expect("selector");
                    let first = self.evaluate(&args[0], bindings, override_)?;
                    for equation in &record.equations {
                        if !match_pattern(&equation.patterns[0], &first, &mut HashMap::new()) {
                            continue;
                        }
                        let chosen = selector_choice(equation).expect("selector");
                        self.spend()?;
                        self.used.insert(fn_name.clone());
                        return self.evaluate(&args[chosen], bindings, override_);
                    }
                    // A test that is not a constructor leaves the choice
                    // standing, its branches as written (closed under the
                    // bindings), so a stuck test never evaluates both.
                    self.spend()?;
                    let mut items = Vec::with_capacity(args.len());
                    items.push(first);
                    for arg in &args[1..] {
                        items.push(close(arg, bindings)?);
                    }
                    return Ok(Val::App(fn_name.clone(), items));
                }
                let mut values = Vec::with_capacity(args.len());
                for arg in args {
                    values.push(self.evaluate(arg, bindings, override_)?);
                }
                self.invoke(fn_name, values, override_)
            }
        }
    }

    pub fn invoke(&mut self, fn_name: &str, args: Vec<Val>, override_: Option<&Override>) -> Result<Val> {
        self.spend()?;
        if fn_name == "zero" && args.is_empty() {
            return Ok(Val::Nat(BigUint::zero()));
        }
        if fn_name == "succ" && args.len() == 1 {
            if let Val::Nat(value) = &args[0] {
                return Ok(Val::Nat(value + BigUint::one()));
            }
            if self.pattern {
                return Ok(Val::App(fn_name.to_string(), args));
            }
        }
        if let Some((name, expected, value)) = override_ {
            if name == fn_name && *expected == args {
                return Ok(value.clone());
            }
        }
        let key = (fn_name.to_string(), args.clone());
        if let Some(value) = self.memo.get(&key) {
            return Ok(value.clone());
        }
        // A computation rule in the allow-list whose patterns match and whose
        // guards hold, in registration order.
        let env = self.env;
        // Only the permitted rules of a function make it compute by rules alone.
        let ruled = env.computation_rules.get(fn_name).filter(|rules| rules.iter().any(|theorem| self.permits(theorem)));
        if let Some(rules) = ruled {
            for theorem in rules {
                if !self.permits(theorem) {
                    continue;
                }
                let shape = match env.theorems.get(theorem) {
                    Some(statement) => rule_shape(statement),
                    None => return fail(format!("missing computation rule theorem {theorem}")),
                };
                let right = match shape.conclusion {
                    Some(RuleConclusion::Equation(_, _, right)) => right,
                    _ => return fail(format!("malformed computation rule {theorem}")),
                };
                let patterns = match env.rule_patterns.get(theorem) {
                    Some(patterns) => patterns,
                    None => return fail(format!("computation rule {theorem} has no normalized patterns")),
                };
                let mut found = HashMap::new();
                if patterns.len() != args.len() || !patterns.iter().zip(&args).all(|(pattern, arg)| match_rule(pattern, arg, &mut found)) {
                    continue;
                }
                if !self.guards_hold(&shape.guards, &found, override_, 0)? {
                    continue;
                }
                self.used.insert(theorem.clone());
                let result = self.evaluate(right, &found, override_)?;
                self.memo.insert(key, result.clone());
                return Ok(result);
            }
            // A function with rules computes by them alone: when none
            // applies, the application is a value.
            let result = Val::App(fn_name.to_string(), args);
            self.memo.insert(key, result.clone());
            return Ok(result);
        }
        if self.permits(fn_name) {
            if let Some(recursive) = self.env.recursive.get(fn_name) {
                if !self.decisions.contains_key(fn_name) {
                    let decision = decision_equations(self.env, fn_name, self.allowed.as_ref());
                    self.decisions.insert(fn_name.to_string(), decision);
                }
                let decision = self.decisions.get(fn_name).cloned().flatten();
                if let Some((operator, definitions)) = decision {
                    if let [Val::Nat(left), Val::Nat(right)] = args.as_slice() {
                        self.used.extend(definitions.iter().cloned());
                        let result = if operator == "minus" {
                            Val::Nat(if left >= right { left - right } else { BigUint::zero() })
                        } else {
                            let truth = if operator == "equal" { left == right } else { left < right };
                            Val::App(format!("{BOOL}{}", if truth { "true" } else { "false" }), vec![])
                        };
                        self.memo.insert(key, result.clone());
                        return Ok(result);
                    }
                }
                if !self.shortcuts.contains_key(fn_name) {
                    let shortcut = shortcut_equations(self.env, fn_name, self.allowed.as_ref());
                    self.shortcuts.insert(fn_name.to_string(), shortcut);
                }
                let shortcut = self.shortcuts.get(fn_name).cloned().flatten();
                if let Some((operator, definitions)) = shortcut {
                    let value = match (operator.as_str(), args.as_slice()) {
                        ("predecessor", [Val::Nat(first)]) => Some(execute_shortcut(&operator, first, &BigUint::zero())),
                        ("predecessor", _) => None,
                        (_, [Val::Nat(first), Val::Nat(second)]) => Some(execute_shortcut(&operator, first, second)),
                        _ => None,
                    };
                    if let Some(value) = value {
                        self.used.extend(definitions.iter().cloned());
                        let result = Val::Nat(value);
                        self.memo.insert(key, result.clone());
                        return Ok(result);
                    }
                }
                let classification = self.classify(fn_name, &mut BTreeSet::new());
                if let Some((operator, definitions)) = classification {
                    if args.iter().all(|arg| matches!(arg, Val::Nat(_))) {
                        self.used.extend(definitions.iter().cloned());
                        let numbers: Vec<&BigUint> = args
                            .iter()
                            .map(|arg| match arg {
                                Val::Nat(value) => value,
                                Val::App(..) => unreachable!(),
                            })
                            .collect();
                        let result = match operator.as_str() {
                            "add" => Val::Nat(numbers[0] + numbers[1]),
                            "mul" => Val::Nat(numbers[0] * numbers[1]),
                            _ => {
                                let mut product = BigUint::one();
                                let mut value = BigUint::from(2u32);
                                while &value <= numbers[0] {
                                    self.spend()?;
                                    product *= &value;
                                    value += BigUint::one();
                                }
                                Val::Nat(product)
                            }
                        };
                        self.memo.insert(key, result.clone());
                        return Ok(result);
                    }
                }
                if let Some(primitive) = self.primitive(fn_name, recursive, &args)? {
                    self.used.insert(fn_name.to_string());
                    self.memo.insert(key, primitive.clone());
                    return Ok(primitive);
                }
                for equation in &recursive.equations {
                    let mut found = HashMap::new();
                    if equation.patterns.len() == args.len()
                        && equation.patterns.iter().zip(&args).all(|(pattern, arg)| match_pattern(pattern, arg, &mut found))
                    {
                        self.used.insert(fn_name.to_string());
                        let result = self.evaluate(&equation.body, &found, override_)?;
                        self.memo.insert(key, result.clone());
                        return Ok(result);
                    }
                }
            }
            if let Some(explicit) = self.env.bodies.get(fn_name) {
                self.used.insert(fn_name.to_string());
                let found: HashMap<String, Val> = explicit.parameters.iter().cloned().zip(args.iter().cloned()).collect();
                let result = self.evaluate(&explicit.body, &found, override_)?;
                self.memo.insert(key, result.clone());
                return Ok(result);
            }
        }
        let result = Val::App(fn_name.to_string(), args);
        self.memo.insert(key, result.clone());
        Ok(result)
    }

    /// Whether a permitted recursive definition only selects: its decreasing
    /// parameter is the first, it has at least two parameters, and each
    /// equation's later patterns are binders and its body one of them.
    fn is_selector(&mut self, name: &str) -> bool {
        if let Some(known) = self.selectors.get(name) {
            return *known;
        }
        let result = match self.env.recursive.get(name) {
            Some(record) => {
                record.decreasing_parameter == 0
                    && record.parameters.len() >= 2
                    && record.equations.iter().all(|equation| {
                        selector_choice(equation).is_some()
                            && equation.patterns.iter().skip(1).all(|pattern| matches!(pattern, Pattern::Bind(_)))
                    })
            }
            None => false,
        };
        self.selectors.insert(name.to_string(), result);
        result
    }

    /// Every guard, in order, a predicate whose arguments, evaluated under
    /// the bindings, satisfy it.
    fn guards_hold(&mut self, guards: &[&Formula], bindings: &HashMap<String, Val>, override_: Option<&Override>, depth: usize) -> Result<bool> {
        for guard in guards {
            let (predicate, args) = match guard {
                Formula::Pred(predicate, args) => (predicate, args),
                _ => return Ok(false),
            };
            let mut values = Vec::with_capacity(args.len());
            for arg in args {
                values.push(self.evaluate(arg, bindings, override_)?);
            }
            if !self.decide_guard(predicate, &values, override_, depth)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Decide a guard on values: `Nat` of a natural, membership of a natural
    /// in `omega`, a datatype predicate by the constructor tree, or a
    /// registered typing rule whose own guards hold, to a bounded depth.
    fn decide_guard(&mut self, predicate: &str, args: &[Val], override_: Option<&Override>, depth: usize) -> Result<bool> {
        if depth > 10_000 {
            return Ok(false);
        }
        if predicate == "Nat" && args.len() == 1 {
            return Ok(matches!(args[0], Val::Nat(_)) || self.typed(predicate, args, override_, depth)?);
        }
        if predicate == "in" && args.len() == 2 {
            return self.member(&args[0], &args[1], override_, depth);
        }
        if self.typed(predicate, args, override_, depth)? {
            return Ok(true);
        }
        let env = self.env;
        let datatype = match env.datatypes.values().find(|item| item.predicate == predicate && item.parameters.len() + 1 == args.len()) {
            Some(datatype) => datatype,
            None => return Ok(false),
        };
        let (parameters, last) = args.split_at(args.len() - 1);
        self.datatype_holds(datatype, parameters, &last[0], override_, depth)
    }

    fn datatype_holds(&mut self, datatype: &crate::environment::Datatype, parameters: &[Val], value: &Val, override_: Option<&Override>, depth: usize) -> Result<bool> {
        let (head, fields) = match value {
            Val::App(head, fields) => (head, fields),
            Val::Nat(_) => return Ok(false),
        };
        let constructor = match datatype.constructors.iter().find(|item| item.name == *head) {
            Some(constructor) if constructor.arity == fields.len() => constructor,
            _ => return Ok(false),
        };
        for (index, field) in fields.iter().enumerate() {
            let holds = if constructor.recursive_fields.contains(&index) {
                self.datatype_holds(datatype, parameters, field, override_, depth)?
            } else if let Some((_, parameter)) = constructor.parameter_fields.iter().find(|(item, _)| *item == index) {
                match parameters.get(*parameter) {
                    Some(set) => self.member(field, set, override_, depth)?,
                    None => return fail("datatype parameter field out of range"),
                }
            } else {
                true
            };
            if !holds {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn member(&mut self, element: &Val, set: &Val, override_: Option<&Override>, depth: usize) -> Result<bool> {
        if matches!(set, Val::App(name, items) if name == "omega" && items.is_empty()) && matches!(element, Val::Nat(_)) {
            return Ok(true);
        }
        self.typed("in", &[element.clone(), set.clone()], override_, depth)
    }

    /// A permitted typing rule of the predicate, in registration order,
    /// whose patterns match the values and whose own guards hold. The rule
    /// that decides the guard is recorded.
    fn typed(&mut self, predicate: &str, values: &[Val], override_: Option<&Override>, depth: usize) -> Result<bool> {
        let env = self.env;
        let rules = match env.typing_rules.get(predicate) {
            Some(rules) => rules,
            None => return Ok(false),
        };
        for theorem in rules {
            if !self.permits(theorem) {
                continue;
            }
            let shape = match env.theorems.get(theorem) {
                Some(statement) => rule_shape(statement),
                None => return fail(format!("missing typing rule theorem {theorem}")),
            };
            if !matches!(shape.conclusion, Some(RuleConclusion::Typing(..))) {
                return fail(format!("malformed typing rule {theorem}"));
            }
            let patterns = match env.rule_patterns.get(theorem) {
                Some(patterns) => patterns,
                None => return fail(format!("typing rule {theorem} has no normalized patterns")),
            };
            if patterns.len() != values.len() {
                continue;
            }
            let mut found = HashMap::new();
            if !patterns.iter().zip(values).all(|(pattern, value)| match_rule(pattern, value, &mut found)) {
                continue;
            }
            if self.guards_hold(&shape.guards, &found, override_, depth + 1)? {
                self.used.insert(theorem.clone());
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// A primitive recursion on a natural argument evaluated as a prefix
    /// iteration, so deep recursion never grows the host stack.
    fn primitive(&mut self, name: &str, recursive: &Recursive, args: &[Val]) -> Result<Option<Val>> {
        let position = recursive.decreasing_parameter;
        let count = match args.get(position) {
            Some(Val::Nat(value)) => value.clone(),
            _ => return Ok(None),
        };
        let (zero, successor) = match (equation_for(recursive, "zero"), equation_for(recursive, "succ")) {
            (Some(zero), Some(successor)) => (zero.clone(), successor.clone()),
            _ => return Ok(None),
        };
        let mut current = args.to_vec();
        current[position] = Val::Nat(BigUint::zero());
        let mut bindings = HashMap::new();
        if zero.patterns.len() != current.len()
            || !zero.patterns.iter().zip(&current).all(|(pattern, value)| match_pattern(pattern, value, &mut bindings))
        {
            return Ok(None);
        }
        let prefix_key = (name.to_string(), current.clone());
        let (mut index, mut value) = match self.prefixes.get(&prefix_key) {
            Some((start, value)) if start <= &count => (start.clone(), value.clone()),
            _ => {
                let value = self.evaluate(&zero.body, &bindings, None)?;
                self.memo.insert(prefix_key.clone(), value.clone());
                (BigUint::zero(), value)
            }
        };
        while index < count {
            let mut next_args = args.to_vec();
            next_args[position] = Val::Nat(&index + BigUint::one());
            let mut bindings = HashMap::new();
            if successor.patterns.len() != next_args.len()
                || !successor.patterns.iter().zip(&next_args).all(|(pattern, item)| match_pattern(pattern, item, &mut bindings))
            {
                return Ok(None);
            }
            let mut previous = args.to_vec();
            previous[position] = Val::Nat(index.clone());
            let override_: Override = (name.to_string(), previous, value.clone());
            value = self.evaluate(&successor.body, &bindings, Some(&override_))?;
            self.memo.insert((name.to_string(), next_args), value.clone());
            index += BigUint::one();
            self.prefixes.insert(prefix_key.clone(), (index.clone(), value.clone()));
        }
        Ok(Some(value))
    }

    /// Recognize the admitted addition, multiplication, and factorial schemas.
    fn classify(&mut self, name: &str, visiting: &mut BTreeSet<String>) -> Option<(String, Vec<String>)> {
        if let Some(cached) = self.classifications.get(name) {
            return cached.clone();
        }
        if !self.permits(name) || visiting.contains(name) || !self.env.recursive.contains_key(name) {
            return None;
        }
        visiting.insert(name.to_string());
        let recursive = self.env.recursive.get(name).expect("checked").clone();
        let mut result: Option<(String, Vec<String>)> = None;
        if let (Some(zero), Some(successor)) = (equation_for(&recursive, "zero"), equation_for(&recursive, "succ")) {
            let position = recursive.decreasing_parameter;
            let predecessor: Option<String> = match &successor.patterns[position] {
                Pattern::Ctor(_, args) if args.len() == 1 => match &args[0] {
                    Pattern::Bind(variable) => Some(variable.clone()),
                    _ => None,
                },
                _ => None,
            };
            let call = predecessor
                .as_deref()
                .and_then(|variable| find_recursive_call(&successor.body, name, &successor.patterns, position, variable))
                .cloned();
            let body = &successor.body;
            let parameter_count = recursive.parameters.len();
            if let Some(call) = &call {
                if parameter_count == 2
                    && is_other_body(&zero.body, &zero.patterns, position)
                    && matches!(body, Term::App(fn_name, args) if fn_name == "succ" && args.len() == 1 && &args[0] == call)
                {
                    result = Some(("add".to_string(), vec![name.to_string()]));
                }
            }
            if result.is_none() {
                if let Term::App(fn_name, args) = body {
                    let nested = self.classify(fn_name, visiting);
                    if let (Some(call), Some((operator, definitions))) = (&call, &nested) {
                        let mut names: BTreeSet<String> = definitions.iter().cloned().collect();
                        names.insert(name.to_string());
                        let zero_value = natural_value(&zero.body);
                        if parameter_count == 2
                            && zero_value == Some(BigUint::zero())
                            && args.len() == 2
                            && operator == "add"
                            && args.iter().any(|arg| arg == call)
                            && args.iter().any(|arg| is_other_body(arg, &successor.patterns, position))
                        {
                            result = Some(("mul".to_string(), names.into_iter().collect()));
                        } else if parameter_count == 1
                            && zero_value == Some(BigUint::one())
                            && args.len() == 2
                            && operator == "mul"
                            && args.iter().any(|arg| arg == call)
                            && args.iter().any(|arg| is_successor_of(arg, predecessor.as_deref()))
                        {
                            result = Some(("factorial".to_string(), names.into_iter().collect()));
                        }
                    }
                }
            }
        }
        visiting.remove(name);
        self.classifications.insert(name.to_string(), result.clone());
        result
    }
}

/// The ground computation rule of a proof tape: both sides normalize to the
/// same value, and the definitions unfolded are exactly those listed.
pub fn check_computation(env: &Environment, left: &Term, right: &Term, definitions: &[String], require_known: bool) -> Result<()> {
    let mut sorted: Vec<String> = definitions.to_vec();
    sorted.sort();
    sorted.dedup();
    if sorted != definitions {
        return fail("computation dependencies must be unique and sorted");
    }
    if require_known
        && definitions
            .iter()
            .any(|name| !env.bodies.contains_key(name) && !env.recursive.contains_key(name) && !env.is_rule_theorem(name))
    {
        return fail("unknown computational definition");
    }
    let allowed: BTreeSet<String> = definitions.iter().cloned().collect();
    let mut left_eval = Evaluator::new(env, allowed.clone());
    let mut right_eval = Evaluator::new(env, allowed);
    let left_value = left_eval.evaluate(left, &HashMap::new(), None)?;
    let right_value = right_eval.evaluate(right, &HashMap::new(), None)?;
    let used: Vec<String> = left_eval.used.union(&right_eval.used).cloned().collect();
    if used != definitions {
        return fail("computation certificate has an inexact definition dependency list");
    }
    if left_value != right_value {
        return fail("closed terms have different normal forms");
    }
    Ok(())
}

/// Equality of two rational classes by the proved quotient criterion and an
/// exact natural cross-product computation.
pub fn check_rational_class_equality(env: &Environment, left: &Term, right: &Term) -> Result<()> {
    let class = "Grace.Cumulus.Rat.Operations.rationalClass";
    let theorem = format!("{class}.eq");
    let add_name = format!("{NAT_REC}add");
    let mul_name = format!("{NAT_REC}mul");
    let cross = |first: &[Term], second: &[Term]| -> Formula {
        eq(
            app(&add_name, vec![app(&mul_name, vec![second[2].clone(), first[0].clone()]), app(&mul_name, vec![first[2].clone(), second[1].clone()])]),
            app(&add_name, vec![app(&mul_name, vec![first[2].clone(), second[0].clone()]), app(&mul_name, vec![second[2].clone(), first[1].clone()])]),
        )
    };
    let arguments = |term: &Term| -> Option<Vec<Term>> {
        match term {
            Term::App(fn_name, args) if fn_name == class && args.len() == 3 => Some(args.clone()),
            _ => None,
        }
    };
    let (left_args, right_args) = match (arguments(left), arguments(right)) {
        (Some(left_args), Some(right_args)) => (left_args, right_args),
        _ => return fail("rational computation needs ground classes with positive denominators"),
    };
    let all_natural = left_args.iter().chain(right_args.iter()).all(|arg| natural_value(arg).is_some());
    let positive = |term: &Term| natural_value(term).map(|value| !value.is_zero()).unwrap_or(false);
    if !env.datatypes.contains_key("Naturals") || !all_natural || !positive(&left_args[2]) || !positive(&right_args[2]) {
        return fail("rational computation needs ground classes with positive denominators");
    }
    let names = ["a", "b", "m", "c", "d", "n"];
    let variables: Vec<Term> = names.iter().map(|name| v(name)).collect();
    let zero_equal = |variable: &Term| imp(eq(variable.clone(), nat(0)), Formula::Bottom);
    let mut premises: Vec<Formula> = variables.iter().map(|item| pred("Nat", vec![item.clone()])).collect();
    premises.push(zero_equal(&variables[2]));
    premises.push(zero_equal(&variables[5]));
    premises.push(cross(&variables[0..3], &variables[3..6]));
    let mut schema = eq(app(class, variables[0..3].to_vec()), app(class, variables[3..6].to_vec()));
    for premise in premises.into_iter().rev() {
        schema = imp(premise, schema);
    }
    for name in names.iter().rev() {
        schema = forall(name, schema);
    }
    match env.theorems.get(&theorem) {
        Some(actual) if *actual == schema => {}
        _ => return fail("rational computation requires proved quotient criterion"),
    }
    let concrete = cross(&left_args, &right_args);
    let allowed: BTreeSet<String> = [add_name.clone(), mul_name.clone()].into_iter().collect();
    let (concrete_left, concrete_right) = match concrete {
        Formula::Eq(left, right) => (*left, *right),
        _ => unreachable!(),
    };
    let mut left_eval = Evaluator::new(env, allowed.clone());
    let mut right_eval = Evaluator::new(env, allowed.clone());
    let first = left_eval.evaluate(&concrete_left, &HashMap::new(), None)?;
    let second = right_eval.evaluate(&concrete_right, &HashMap::new(), None)?;
    let used: BTreeSet<String> = left_eval.used.union(&right_eval.used).cloned().collect();
    if first != second || used != allowed {
        return fail("rational cross-product computation failed");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::environment::parse_recursive;
    use serde_json::json;

    /// A selector `pick(b, x, y)`, a function `f` with rules, and a typing rule.
    fn environment() -> Environment {
        let mut env = Environment::empty_foundation("ZFG").unwrap();
        for (name, arity) in [("pick", 3), ("f", 2), ("g", 1), ("boom", 0), ("T", 0), ("F", 0), ("omega", 0)] {
            env.functions.insert(name.into(), arity);
        }
        env.predicates.insert("Nat".into(), 1);
        env.predicates.insert("in".into(), 2);
        env.predicates.insert("Good".into(), 1);
        let bind = |name: &str| json!({"tag": "bind", "name": name});
        let raw = json!({
            "parameters": ["b", "x", "y"], "datatype": "Bool", "decreasingParameter": 0, "admission": "structural",
            "equations": [
                {"patterns": [{"tag": "ctor", "name": "F", "args": []}, bind("x"), bind("y")], "body": {"tag": "var", "name": "y"}},
                {"patterns": [{"tag": "ctor", "name": "T", "args": []}, bind("x"), bind("y")], "body": {"tag": "var", "name": "x"}},
            ]
        });
        env.recursive.insert("pick".into(), parse_recursive(&raw).unwrap());
        // boom() unfolds to itself: evaluating it exhausts the fuel.
        env.bodies.insert("boom".into(), crate::environment::Body { parameters: vec![], body: app("boom", vec![]) });
        // f(x, x) = 0 when Nat(x); f(succ(x), y) = g(x) when Good(y); Good(g(n)) when Nat(n).
        let same = forall("x", imp(pred("Nat", vec![v("x")]), eq(app("f", vec![v("x"), v("x")]), nat(0))));
        let step = forall(
            "x",
            forall("y", imp(pred("Good", vec![v("y")]), eq(app("f", vec![app("succ", vec![v("x")]), v("y")]), app("g", vec![v("x")])))),
        );
        let good = forall("n", imp(pred("Nat", vec![v("n")]), pred("Good", vec![app("g", vec![v("n")])])));
        env.theorems.insert("f.same".into(), same);
        env.theorems.insert("f.step".into(), step);
        env.theorems.insert("g.good".into(), good);
        env
    }

    fn registered() -> Environment {
        let mut env = environment();
        for theorem in ["f.same", "f.step", "g.good"] {
            env.register_computation_rule(theorem).unwrap();
        }
        env
    }

    fn evaluate(env: &Environment, allowed: &[&str], term: &Term) -> Result<(Val, Vec<String>)> {
        let mut evaluator = Evaluator::new(env, allowed.iter().map(|item| item.to_string()).collect());
        let value = evaluator.evaluate(term, &HashMap::new(), None)?;
        Ok((value, evaluator.used.into_iter().collect()))
    }

    #[test]
    fn registration_validates_and_orders_rules() {
        let mut env = registered();
        assert_eq!(env.computation_rules.get("f").unwrap(), &vec!["f.same".to_string(), "f.step".to_string()]);
        assert_eq!(env.typing_rules.get("Good").unwrap(), &vec!["g.good".to_string()]);
        assert!(env.register_computation_rule("f.same").is_err());
        assert!(env.register_computation_rule("missing").is_err());
        env.theorems.insert("unbound".into(), forall("x", eq(app("g", vec![nat(1)]), v("x"))));
        assert!(env.register_computation_rule("unbound").is_err());
        // Any predicate is a guard, at a variable or not.
        env.theorems.insert("any.guard".into(), forall("x", imp(pred("Nat", vec![nat(1)]), eq(app("g", vec![v("x")]), v("x")))));
        assert!(env.register_computation_rule("any.guard").is_ok());
        env.theorems.insert("not.pred".into(), forall("x", imp(Formula::Bottom, eq(app("g", vec![v("x")]), v("x")))));
        assert!(env.register_computation_rule("not.pred").is_err());
        env.theorems.insert("succ.rule".into(), forall("x", eq(app("succ", vec![v("x")]), v("x"))));
        assert!(env.register_computation_rule("succ.rule").is_err());
        let snapshot = env.snapshot();
        assert_eq!(snapshot["computationRules"], json!([["f", ["f.same", "f.step"]], ["g", ["any.guard"]]]));
        assert_eq!(snapshot["typingRules"], json!([["Good", ["g.good"]]]));
        assert_eq!(snapshot["ruleOrder"], json!(["f.same", "f.step", "g.good", "any.guard"]));
        assert!(environment().snapshot().get("computationRules").is_none());
        assert!(environment().snapshot().get("ruleOrder").is_none());
        // An environment document installs its rules in ruleOrder.
        let document = |kernel: serde_json::Value| {
            let digest = crate::support::sha256_hex(crate::support::canonical(&kernel).unwrap().as_bytes());
            json!({"format": "grace17.environment", "version": 1, "kernel": kernel, "digest": digest})
        };
        let loaded = Environment::from_document(&document(snapshot.clone())).unwrap();
        assert_eq!(loaded.rule_order, env.rule_order);
        assert_eq!(loaded.rule_patterns, env.rule_patterns);
        let mut broken = snapshot.clone();
        broken["ruleOrder"] = json!(["f.same", "f.step", "g.good"]);
        assert!(Environment::from_document(&document(broken)).is_err());
        let mut swapped = snapshot;
        swapped["ruleOrder"] = json!(["f.step", "f.same", "g.good", "any.guard"]);
        assert!(Environment::from_document(&document(swapped)).is_err());
    }

    #[test]
    fn selectors_evaluate_only_the_chosen_argument() {
        let env = environment();
        let chosen = app("pick", vec![app("T", vec![]), nat(7), app("boom", vec![])]);
        let (value, used) = evaluate(&env, &["boom", "pick"], &chosen).unwrap();
        assert_eq!(value, Val::Nat(BigUint::from(7u32)));
        assert_eq!(used, vec!["pick".to_string()]);
        // A stuck test keeps both branches as written.
        let stuck = app("pick", vec![app("g", vec![nat(0)]), app("boom", vec![]), app("boom", vec![])]);
        let (value, used) = evaluate(&env, &["boom", "pick"], &stuck).unwrap();
        assert_eq!(
            value,
            Val::App("pick".into(), vec![Val::App("g".into(), vec![Val::Nat(BigUint::zero())]), Val::App("boom".into(), vec![]), Val::App("boom".into(), vec![])])
        );
        assert!(used.is_empty());
    }

    #[test]
    fn rules_match_check_guards_and_compute_alone() {
        let env = registered();
        // Nonlinear pattern with a Nat guard.
        let (value, used) = evaluate(&env, &["f.same", "f.step"], &app("f", vec![nat(3), nat(3)])).unwrap();
        assert_eq!(value, Val::Nat(BigUint::zero()));
        assert_eq!(used, vec!["f.same".to_string()]);
        // succ pattern, guard by a typing rule with its own guard; the
        // typing rule is allowed and recorded like the rule.
        let term = app("f", vec![nat(3), app("g", vec![nat(4)])]);
        let (value, used) = evaluate(&env, &["f.same", "f.step", "g.good"], &term).unwrap();
        assert_eq!(value, Val::App("g".into(), vec![Val::Nat(BigUint::from(2u32))]));
        assert_eq!(used, vec!["f.step".to_string(), "g.good".to_string()]);
        // Without the typing rule allowed, the guard is not decided.
        let (value, _) = evaluate(&env, &["f.same", "f.step"], &term).unwrap();
        assert!(matches!(value, Val::App(head, _) if head == "f"));
        // A rule outside the allow-list is skipped; no rule applies, so f is a value.
        let (value, used) = evaluate(&env, &["f.same"], &term).unwrap();
        assert_eq!(value, Val::App("f".into(), vec![Val::Nat(BigUint::from(3u32)), Val::App("g".into(), vec![Val::Nat(BigUint::from(4u32))])]));
        assert!(used.is_empty());
        // A failing guard: g(T) is not Good, since T is not a natural.
        let term = app("f", vec![nat(3), app("g", vec![app("T", vec![])])]);
        let (value, _) = evaluate(&env, &["f.same", "f.step", "g.good"], &term).unwrap();
        assert!(matches!(value, Val::App(head, _) if head == "f"));
        // Certificates may name rule theorems.
        assert!(check_computation(&env, &app("f", vec![nat(2), nat(2)]), &nat(0), &["f.same".to_string()], true).is_ok());
        assert!(check_computation(&env, &app("f", vec![nat(2), nat(2)]), &nat(0), &[], true).is_err());
    }

    #[test]
    fn datatype_guards_follow_the_constructor_tree() {
        let mut env = environment();
        for (name, arity) in [("nil", 0), ("cons", 2), ("len", 1)] {
            env.functions.insert(name.into(), arity);
        }
        env.predicates.insert("IsList".into(), 2);
        let raw = json!({"predicate": "IsList", "parameters": ["A"], "constructors": [
            {"name": "nil", "arity": 0, "recursiveFields": []},
            {"name": "cons", "arity": 2, "recursiveFields": [1], "parameterFields": [{"field": 0, "parameter": 0}]},
        ]});
        env.datatypes.insert("List".into(), crate::environment::parse_datatype(&raw).unwrap());
        env.theorems.insert(
            "len.rule".into(),
            forall("l", imp(pred("IsList", vec![app("omega", vec![]), v("l")]), eq(app("len", vec![v("l")]), nat(1)))),
        );
        env.register_computation_rule("len.rule").unwrap();
        let list = |head: Term| app("len", vec![app("cons", vec![head, app("cons", vec![nat(2), app("nil", vec![])])])]);
        let (value, used) = evaluate(&env, &["len.rule"], &list(nat(1))).unwrap();
        assert_eq!(value, Val::Nat(BigUint::one()));
        assert_eq!(used, vec!["len.rule".to_string()]);
        let (value, used) = evaluate(&env, &["len.rule"], &list(app("T", vec![]))).unwrap();
        assert!(matches!(value, Val::App(head, _) if head == "len"));
        assert!(used.is_empty());
    }

    #[test]
    fn patterns_are_normalized_at_registration() {
        let mut env = environment();
        env.functions.insert("h".into(), 1);
        env.functions.insert("k".into(), 1);
        env.bodies.insert("h".into(), crate::environment::Body { parameters: vec!["x".into()], body: app("g", vec![app("g", vec![v("x")])]) });
        env.bodies.insert("k".into(), crate::environment::Body { parameters: vec!["x".into()], body: nat(0) });
        env.theorems.insert("f.h".into(), forall("x", eq(app("f", vec![app("h", vec![v("x")]), app("zero", vec![])]), v("x"))));
        env.register_computation_rule("f.h").unwrap();
        assert_eq!(env.rule_patterns["f.h"], vec![app("g", vec![app("g", vec![v("x")])]), nat(0)]);
        // Matching uses the normalized pattern: h(5) evaluates to g(g(5)).
        let (value, used) = evaluate(&env, &["f.h", "h"], &app("f", vec![app("h", vec![nat(5)]), nat(0)])).unwrap();
        assert_eq!(value, Val::Nat(BigUint::from(5u32)));
        assert_eq!(used, vec!["f.h".to_string(), "h".to_string()]);
        // A pattern that loses its variable when evaluated is rejected.
        env.theorems.insert("f.k".into(), forall("x", eq(app("f", vec![app("k", vec![v("x")]), nat(1)]), nat(1))));
        assert!(env.register_computation_rule("f.k").is_err());
    }

    #[test]
    fn extensions_carry_rules_in_order() {
        let base = environment();
        let mut first = base.clone();
        first.register_computation_rule("f.same").unwrap();
        let mut second = first.clone();
        second.register_computation_rule("f.step").unwrap();
        let mut merged = base.clone();
        merged.merge_extension(&first.extension_of(&base).unwrap()).unwrap();
        merged.merge_extension(&second.extension_of(&first).unwrap()).unwrap();
        assert_eq!(merged.computation_rules, second.computation_rules);
        assert_eq!(merged.rule_order, second.rule_order);
        assert!(merged.merge_extension(&second.extension_of(&first).unwrap()).is_err());
    }

    #[test]
    fn a_lifted_rule_registers_once() {
        let law = "λ0123456789abcdef.value";
        let mut base = environment();
        base.theorems.insert(law.into(), forall("x", imp(pred("Nat", vec![v("x")]), eq(app("g", vec![v("x")]), v("x")))));
        // Registered again, a lifted lambda's law is a no-op; an ordinary rule is a duplicate.
        let mut once = base.clone();
        once.register_computation_rule(law).unwrap();
        let mut twice = once.clone();
        twice.register_computation_rule(law).unwrap();
        assert_eq!(twice.snapshot(), once.snapshot());
        once.register_computation_rule("f.same").unwrap();
        assert!(once.register_computation_rule("f.same").is_err());
        // Two extensions that each register it merge to one rule.
        let mut first = base.clone();
        first.register_computation_rule(law).unwrap();
        let mut second = base.clone();
        second.register_computation_rule("f.same").unwrap();
        second.register_computation_rule(law).unwrap();
        let mut merged = base.clone();
        merged.merge_extension(&first.extension_of(&base).unwrap()).unwrap();
        merged.merge_extension(&second.extension_of(&base).unwrap()).unwrap();
        assert_eq!(merged.computation_rules.get("g").unwrap(), &vec![law.to_string()]);
        assert_eq!(merged.rule_order, vec![law.to_string(), "f.same".to_string()]);
        let mut sequential = first.clone();
        sequential.register_computation_rule("f.same").unwrap();
        sequential.register_computation_rule(law).unwrap();
        assert_eq!(merged.snapshot(), sequential.snapshot());
    }
}
