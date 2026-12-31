(* Exact arithmetic and checked equation evaluation.
   Part of the Grace17 proof assistant for mathematics based on set theory.
   Copyright (c) 2026 Grant Passmore.
   Released under the Apache License 2.0. See LICENSE in the repository root.
   Authors: Grant Passmore *)

open Support
open Logic

(* Natural subtraction is truncated; Zarith subtraction itself is signed. *)
let truncated_sub a b = Z.max Z.zero (Z.sub a b)

(* Keep the evaluator's allocation limit, now measured directly in bits. *)
let multiply a b =
  require (Z.numbits a + Z.numbits b <= 3321928) "arithmetic bit limit" ;
  Z.mul a b

let bounded_int n limit =
  require (Z.sign n >= 0 && Z.leq n (Z.of_int limit)) "computation fuel exhausted" ;
  Z.to_int n

let lookup xs k =
  match List.assoc_opt k xs with
  | Some x -> x
  | None -> fail ("unknown computational definition " ^ k)

let sorted xs = List.sort_uniq (fun a b -> compare (utf16 a) (utf16 b)) xs

let bind n = Obj [("tag", Str "bind"); ("name", Str n)]

let ctor n args = Obj [("tag", Str "ctor"); ("name", Str n); ("args", Arr args)]

let matches_equation actual (patterns, body) =
  canonical (get actual "patterns") = canonical (Arr patterns)
  && term_json [] (get actual "body") = body

(* A registered computation or typing rule, read from its theorem
   ∀ x̄, G₁ → … → Gₘ → C: its guards, the patterns of its conclusion (the
   left side's arguments, or the predicate's arguments), and for a
   computation rule its right side. *)
type rule =
  { theorem: string
  ; guards: (string * term list) list
  ; patterns: term list
  ; right: term }

let parse_rule theorem statement =
  let rec quantifiers f =
    match str (get f "tag") with "forall" -> quantifiers (get f "body") | _ -> f
  in
  let rec premises acc f =
    match str (get f "tag") with
    | "imp" ->
        let g = get f "left" in
        require (str (get g "tag") = "pred") "computation rule guard" ;
        premises
          ((str (get g "pred"), List.map (term_json []) (arr (get g "args"))) :: acc)
          (get f "right")
    | _ -> (List.rev acc, f)
  in
  let guards, body = premises [] (quantifiers statement) in
  match str (get body "tag") with
  | "pred" ->
      {theorem; guards; patterns= List.map (term_json []) (arr (get body "args")); right= N Z.zero}
  | "eq" ->
      let left = get body "left" in
      { theorem
      ; guards
      ; patterns= List.map (term_json []) (arr (get left "args"))
      ; right= term_json [] (get body "right") }
  | _ -> fail "malformed computation rule"

(* Every theorem registered as a computation or typing rule. *)
let rule_theorems env =
  List.concat_map
    (fun (_, names) -> List.map str (arr names))
    ( pairs (optional env "computationRules" (Arr []))
    @ pairs (optional env "typingRules" (Arr [])) )

(* Steps of ground evaluation one computation may spend; `--fuel` sets it. *)
let default_fuel = ref 1000000

(* The evaluator over the given rule tables; `permitted` is the allow-list,
   or every name when a pattern is normalized. *)
let evaluator_with ?(in_pattern = false) (computation_rules, typing_rules) env permitted =
  let recursive = pairs (get env "recursiveFunctions")
  and bodies = pairs (get env "functionBodies") in
  let rules_of table name = Option.value (Hashtbl.find_opt table name) ~default:[] in
  let datatypes = lazy (List.map snd (pairs (get env "datatypes"))) in
  let used = Hashtbl.create 16
  and memo = Hashtbl.create 128
  and classifications = Hashtbl.create 16
  and prefixes = Hashtbl.create 128 in
  let fuel = ref !default_fuel in
  let spend () =
    decr fuel ;
    require (!fuel >= 0) "ground evaluation exhausted its fuel"
  in
  let note names = List.iter (fun n -> Hashtbl.replace used n ()) names in
  let exact_at decreasing name params equations =
    permitted name
    &&
    match List.assoc_opt name recursive with
    | None -> false
    | Some r ->
        optional r "admission" Null = Str "structural"
        && get r "parameters" = Arr (List.map (fun x -> Str x) params)
        && num (get r "decreasingParameter") = decreasing
        &&
        let es = arr (get r "equations") in
        List.length es = List.length equations
        && List.for_all2 matches_equation es equations
  in
  let exact name params equations = exact_at 0 name params equations in
  (* An explicit (non-recursive) definition admitted with exactly this body. *)
  let exact_body name params body =
    permitted name
    &&
    match List.assoc_opt name bodies with
    | None -> false
    | Some b ->
        get b "parameters" = Arr (List.map (fun x -> Str x) params)
        && term_json [] (get b "body") = body
  in
  let decision name =
    let nm = "Grace.Cumulus.Nat.Mod."
    and nr = "Grace.Core.Nat.Rec."
    and bo = "Grace.Core.Data.BoolOps."
    and bt = "Grace.Core.Data.Bool."
    and rat = "Grace.Cumulus.Rat.Computable.RationalCellOps." in
    let zero = ctor "zero" [] and s n = ctor "succ" [bind n] in
    let call n xs = App (n, xs) and v n = V n in
    let iz n = call (nm ^ "isZero") [v n] and pr n = call (nr ^ "predecessor") [v n] in
    let nz n = call (bo ^ "not") [iz n] in
    let minus = name = rat ^ "minus"
    and equal = name = nm ^ "equalNat"
    and less = name = rat ^ "less" in
    if not (minus || equal || less) then None
    else
      let helpers =
        exact (nm ^ "isZero") ["n"]
          [([zero], call (bt ^ "true") []); ([s "n"], call (bt ^ "false") [])]
        && exact (nr ^ "predecessor") ["n"] [([zero], N Z.zero); ([s "n"], v "n")]
      in
      let logical =
        if minus then
          exact (nm ^ "chooseNat") ["condition"; "yes"; "no"]
            [ ([ctor (bt ^ "false") []; bind "yes"; bind "no"], v "no")
            ; ([ctor (bt ^ "true") []; bind "yes"; bind "no"], v "yes") ]
        else
          exact (bo ^ "not") ["b"]
            [ ([ctor (bt ^ "false") []], call (bt ^ "true") [])
            ; ([ctor (bt ^ "true") []], call (bt ^ "false") []) ]
          && exact (bo ^ "and") ["a"; "b"]
               [ ([ctor (bt ^ "false") []; bind "b"], call (bt ^ "false") [])
               ; ([ctor (bt ^ "true") []; bind "b"], v "b") ]
      in
      let a, b = if equal then ("m", "n") else ("a", "b") in
      let base = if minus then N Z.zero else if equal then iz b else nz b in
      let recurse = call name [v a; pr b] in
      let step =
        if minus then call (nm ^ "chooseNat") [iz b; app "succ" [v a]; recurse]
        else call (bo ^ "and") [nz b; recurse]
      in
      if
        helpers && logical
        && exact name [a; b] [([zero; bind b], base); ([s a; bind b], step)]
      then
        Some
          ( (if minus then "minus" else if equal then "equal" else "less")
          , if minus then [nm ^ "isZero"; nr ^ "predecessor"; nm ^ "chooseNat"; name]
            else [nm ^ "isZero"; nr ^ "predecessor"; bo ^ "not"; bo ^ "and"; name] )
      else None
  in
  (* The descent-by-ones natural operators (predecessor, truncated subtraction,
     remainder, quotient) recognized exactly from their admitted equations and
     helper equations, each with a fixed dependency list recorded whatever the
     arguments are. *)
  let shortcuts = Hashtbl.create 16 in
  let shortcut name =
    match Hashtbl.find_opt shortcuts name with
    | Some c -> c
    | None ->
        let nm = "Grace.Cumulus.Nat.Mod."
        and nr = "Grace.Core.Nat.Rec."
        and ns = "Grace.Cumulus.Nat.Subtraction."
        and nd = "Grace.Cumulus.Nat.Division."
        and bo = "Grace.Core.Data.BoolOps."
        and bt = "Grace.Core.Data.Bool." in
        (* The remainder's fixed dependency list: its own equations, the helper
           equations, and the equality decision with the helpers that one names. *)
        let mod_definitions =
          [ nm ^ "mod"; nm ^ "nextRemainder"; nm ^ "chooseNat"; nm ^ "equalNat"
          ; nm ^ "isZero"; nr ^ "predecessor"; bo ^ "not"; bo ^ "and" ]
        in
        let operation =
          if name = nr ^ "predecessor" then Some ("predecessor", [nr ^ "predecessor"])
          else if name = ns ^ "sub" then Some ("sub", [ns ^ "sub"; nr ^ "predecessor"])
          else if name = nm ^ "mod" then Some ("mod", mod_definitions)
          else if name = nd ^ "quotientNat" then
            Some ("quotient", (nd ^ "quotientNat") :: mod_definitions)
          else None
        in
        let result =
          match operation with
          | Some (op, deps) when List.for_all permitted deps ->
              let zero = ctor "zero" [] and s n = ctor "succ" [bind n] in
              let call n xs = App (n, xs) and v n = V n in
              let predecessor_exact =
                exact (nr ^ "predecessor") ["n"] [([zero], N Z.zero); ([s "n"], v "n")]
              in
              (* The remainder equations, shared by the quotient. *)
              let remainder n d = call (nm ^ "mod") [v n; v d] in
              let mod_exact () =
                decision (nm ^ "equalNat") <> None
                && exact (nm ^ "chooseNat") ["condition"; "yes"; "no"]
                     [ ([ctor (bt ^ "false") []; bind "yes"; bind "no"], v "no")
                     ; ([ctor (bt ^ "true") []; bind "yes"; bind "no"], v "yes") ]
                && exact_body (nm ^ "nextRemainder") ["d"; "r"]
                     (call (nm ^ "chooseNat")
                        [ call (nm ^ "equalNat") [app "succ" [v "r"]; v "d"]
                        ; N Z.zero
                        ; app "succ" [v "r"] ] )
                && exact (nm ^ "mod") ["n"; "d"]
                     [ ([zero; bind "d"], N Z.zero)
                     ; ( [s "n"; bind "d"]
                       , call (nm ^ "nextRemainder") [v "d"; remainder "n" "d"] ) ]
              in
              let recognized =
                match op with
                | "predecessor" -> predecessor_exact
                | "sub" ->
                    predecessor_exact
                    && exact_at 1 (ns ^ "sub") ["m"; "n"]
                         [ ([bind "m"; zero], v "m")
                         ; ( [bind "m"; s "n"]
                           , call (nr ^ "predecessor") [call (ns ^ "sub") [v "m"; v "n"]] )
                         ]
                | "mod" -> mod_exact ()
                | _ ->
                    mod_exact ()
                    && exact (nd ^ "quotientNat") ["n"; "d"]
                         [ ([zero; bind "d"], N Z.zero)
                         ; ( [s "n"; bind "d"]
                           , call (nm ^ "chooseNat")
                               [ call (nm ^ "equalNat") [app "succ" [remainder "n" "d"]; v "d"]
                               ; app "succ" [call (nd ^ "quotientNat") [v "n"; v "d"]]
                               ; call (nd ^ "quotientNat") [v "n"; v "d"] ] ) ]
              in
              if recognized then Some (op, deps) else None
          | _ -> None
        in
        Hashtbl.replace shortcuts name result ;
        result
  in
  let rec classify visiting name =
    match Hashtbl.find_opt classifications name with
    | Some c -> c
    | None ->
        if List.mem name visiting || not (permitted name) then None
        else
          let result =
            match List.assoc_opt name recursive with
            | None -> None
            | Some r -> (
                let es = arr (get r "equations")
                and params = arr (get r "parameters") in
                let pos = num (get r "decreasingParameter") in
                if List.length es <> 2 || pos < 0 || pos >= List.length params then
                  None
                else
                  let equation root =
                    List.find_opt
                      (fun e ->
                        let ps = arr (get e "patterns") in
                        List.length ps = List.length params
                        &&
                        let p = nth ps pos in
                        optional p "tag" Null = Str "ctor"
                        && optional p "name" Null = Str root )
                      es
                  in
                  match (equation "zero", equation "succ") with
                  | Some z, Some s -> (
                      let zp = arr (get z "patterns")
                      and sp = arr (get s "patterns") in
                      let root = nth sp pos in
                      let fields = arr (get root "args") in
                      if
                        arr (get (nth zp pos) "args") <> []
                        || List.length fields <> 1
                        || optional (List.hd fields) "tag" Null <> Str "bind"
                      then None
                      else
                        let predecessor = str (get (List.hd fields) "name") in
                        let regular ps =
                          List.for_all
                            (fun (i, p) ->
                              i = pos || optional p "tag" Null = Str "bind" )
                            (List.mapi (fun i p -> (i, p)) ps)
                        in
                        if not (regular zp && regular sp) then None
                        else
                          let args =
                            List.mapi
                              (fun i p ->
                                V (if i = pos then predecessor else str (get p "name"))
                                )
                              sp
                          in
                          let call = App (name, args)
                          and zb = term_json [] (get z "body")
                          and sb = term_json [] (get s "body") in
                          let other ps body =
                            List.exists
                              (fun (i, p) -> i <> pos && body = V (str (get p "name")))
                              (List.mapi (fun i p -> (i, p)) ps)
                          in
                          if
                            List.length params = 2
                            && other zp zb
                            && sb = app "succ" [call]
                          then Some ("add", [name])
                          else
                            match sb with
                            | App (fn, [a; b]) -> (
                              match classify (name :: visiting) fn with
                              | Some ("add", deps)
                                when List.length params = 2
                                     && zb = N Z.zero
                                     && ( (a = call && other sp b)
                                        || (b = call && other sp a) ) ->
                                  Some ("mul", sorted (name :: deps))
                              | Some ("mul", deps)
                                when List.length params = 1
                                     && zb = N Z.one
                                     && ( (a = call && b = app "succ" [V predecessor])
                                        || (b = call && a = app "succ" [V predecessor])
                                        ) ->
                                  Some ("factorial", sorted (name :: deps))
                              | _ -> None )
                            | _ -> None )
                  | _ -> None )
          in
          Hashtbl.replace classifications name result ;
          result
  in
  let rec pattern bindings pat value =
    match str (get pat "tag") with
    | "bind" -> (
        let n = str (get pat "name") in
        match List.assoc_opt n !bindings with
        | Some old -> old = value
        | None ->
            bindings := (n, value) :: !bindings ;
            true )
    | "ctor" -> (
        let name = str (get pat "name") and ps = arr (get pat "args") in
        match (name, ps, value) with
        | "zero", [], N n when Z.equal n Z.zero -> true
        | "succ", [p], N n when Z.sign n > 0 -> pattern bindings p (N (Z.pred n))
        | _, _, App (fn, args) when fn = name && List.length ps = List.length args ->
            List.for_all2 (pattern bindings) ps args
        | _ -> false )
    | _ -> fail "bad computation pattern"
  in
  (* A selector, as boolChoice(test, yes, no): a recursive definition on its
     first argument, with at least two parameters, whose equations bind every
     later pattern and return one of those binders. *)
  let selectors = Hashtbl.create 16 in
  let selector fn =
    match Hashtbl.find_opt selectors fn with
    | Some s -> s
    | None ->
        let result =
          match List.assoc_opt fn recursive with
          | None -> None
          | Some r ->
              (* Each equation's first pattern, with the position of the
                 binder its body names, when every later pattern binds. *)
              let shape e =
                let body = get e "body" and ps = arr (get e "patterns") in
                let rec index i = function
                  | [] -> None
                  | p :: rest ->
                      if
                        optional p "tag" Null = Str "bind"
                        && optional p "name" Null = optional body "name" Null
                      then Some i
                      else index (i + 1) rest
                in
                match (str (get body "tag"), index 0 ps) with
                | "var", Some i
                  when i > 0
                       && List.for_all
                            (fun p -> optional p "tag" Null = Str "bind")
                            (List.tl ps) ->
                    Some (List.hd ps, i)
                | _ -> None
              in
              let shapes = List.map shape (arr (get r "equations")) in
              if
                num (get r "decreasingParameter") = 0
                && List.length (arr (get r "parameters")) >= 2
                && List.for_all (fun s -> s <> None) shapes
              then Some (List.map Option.get shapes)
              else None
        in
        Hashtbl.replace selectors fn result ;
        result
  in
  (* A rule pattern against a value: a variable bound twice meets equal
     values; succ(p) matches a positive natural with p against one less. *)
  let rec match_rule bindings pat value =
    match (pat, value) with
    | V n, _ -> (
      match List.assoc_opt n !bindings with
      | Some old -> term_equal old value
      | None ->
          bindings := (n, value) :: !bindings ;
          true )
    | N k, _ -> ( match value with N n -> Z.equal k n | _ -> false )
    | App ("succ", [p]), N n when Z.sign n > 0 -> match_rule bindings p (N (Z.pred n))
    | App (f, ps), App (g, vs) when f = g && List.length ps = List.length vs ->
        List.for_all2 (match_rule bindings) ps vs
    | _ -> false
  in
  (* The closed term of a selector's unchosen arguments, as written. *)
  let rec close bindings = function
    | N _ as t -> t
    | V n -> (
      match List.assoc_opt n bindings with
      | Some v -> v
      | None -> fail ("free variable in ground computation " ^ n) )
    | B _ -> fail "bound index in ground computation"
    | App (f, ts) -> App (f, List.map (close bindings) ts)
  in
  let rec evaluate bindings override term =
    spend () ;
    match term with
    | N _ -> term
    | V n -> (
      match List.assoc_opt n bindings with
      | Some v -> v
      | None -> fail ("free variable in ground computation " ^ n) )
    | B _ -> fail "bound index in ground computation"
    | App (fn, first :: rest) when permitted fn && selector fn <> None -> (
        let equations = Option.get (selector fn) in
        let test = evaluate bindings override first in
        match
          List.find_opt
            (fun (p, _) -> pattern (ref []) p test)
            equations
        with
        | Some (_, chosen) ->
            spend () ;
            note [fn] ;
            evaluate bindings override (nth (first :: rest) chosen)
        | None ->
            (* A test that is not a constructor leaves the choice standing,
               its branches as written, so a stuck test never evaluates both. *)
            spend () ;
            App (fn, test :: List.map (close bindings) rest) )
    | App (fn, args) -> invoke override fn (List.map (evaluate bindings override) args)
  (* Decide a rule guard on values: Nat at a natural, membership in ω of a
     natural, a datatype predicate by its constructor tree, or a typing
     rule whose patterns match and whose own guards hold. *)
  and decide override depth predicate values =
    depth <= 10000
    &&
    let typed target values =
      List.exists
        (fun r ->
          (* Only permitted typing rules decide a guard; the one that does
             is noted. *)
          permitted r.theorem
          && List.length r.patterns = List.length values
          &&
          let b = ref [] in
          List.for_all2 (match_rule b) r.patterns values
          && List.for_all
               (fun (q, ts) ->
                 decide override (depth + 1) q (List.map (evaluate !b override) ts) )
               r.guards
          && (note [r.theorem] ; true) )
        (rules_of typing_rules target)
    in
    let member element set =
      (match (set, element) with App ("omega", []), N _ -> true | _ -> false)
      || typed "in" [element; set]
    in
    match (predicate, values) with
    | "Nat", [x] -> (match x with N _ -> true | _ -> false) || typed predicate values
    | "in", [x; s] -> member x s
    | _ -> (
        typed predicate values
        ||
        let count = List.length values in
        match
          List.find_opt
            (fun d ->
              get d "predicate" = Str predicate
              && List.length (arr (optional d "parameters" (Arr []))) + 1 = count )
            (Lazy.force datatypes)
        with
        | None -> false
        | Some d ->
            let parameters = List.filteri (fun i _ -> i < count - 1) values in
            let constructors = arr (get d "constructors") in
            let rec holds = function
              | App (fn, fields) -> (
                match
                  List.find_opt
                    (fun c ->
                      get c "name" = Str fn && num (get c "arity") = List.length fields )
                    constructors
                with
                | None -> false
                | Some c ->
                    let recursive = arr (get c "recursiveFields")
                    and typed_fields = arr (optional c "parameterFields" (Arr [])) in
                    List.for_all
                      (fun (i, field) ->
                        if List.mem (Num i) recursive then holds field
                        else
                          match
                            List.find_opt (fun f -> get f "field" = Num i) typed_fields
                          with
                          | Some f -> member field (nth parameters (num (get f "parameter")))
                          | None -> true )
                      (List.mapi (fun i x -> (i, x)) fields) )
              | _ -> false
            in
            holds (nth values (count - 1)) )
  and invoke override fn args =
    spend () ;
    let key = (fn, args) in
    match (fn, args, override) with
    | "zero", [], _ -> N Z.zero
    | "succ", [N n], _ -> N (Z.succ n)
    (* Normalizing a rule pattern: succ of a non-natural stays succ(...). *)
    | "succ", [_], _ when in_pattern -> App (fn, args)
    | _, _, Some (k, v) when k = key -> v
    | _ -> (
      match Hashtbl.find_opt memo key with
      | Some v -> v
      | None
        when List.exists (fun r -> permitted r.theorem) (rules_of computation_rules fn) ->
          (* Only the permitted rules of a function make it compute by
             rules alone. *)
          (* The first permitted rule whose patterns match and whose guards
             hold; a function with rules computes by them alone. *)
          let applies r =
            permitted r.theorem
            && List.length r.patterns = List.length args
            &&
            let b = ref [] in
            List.for_all2 (match_rule b) r.patterns args
            && List.for_all
                 (fun (p, ts) -> decide override 0 p (List.map (evaluate !b override) ts))
                 r.guards
            && ( note [r.theorem] ;
                 let result = evaluate !b override r.right in
                 Hashtbl.replace memo key result ;
                 true )
          in
          if List.exists applies (rules_of computation_rules fn) then Hashtbl.find memo key
          else (
            Hashtbl.replace memo key (App (fn, args)) ;
            App (fn, args) )
      | None ->
          let recdef =
            if permitted fn then List.assoc_opt fn recursive else None
          in
          let result =
            match recdef with
            | Some r -> (
                let fast =
                  match (args, decision fn) with
                  | [N a; N b], Some (op, deps) ->
                      note deps ;
                      Some
                        ( if op = "minus" then N (truncated_sub a b)
                        else
                          App
                            ( ( "Grace.Core.Data.Bool."
                              ^
                              if
                                if op = "equal" then Z.equal a b else Z.compare a b < 0
                              then "true"
                              else "false" )
                            , [] ) )
                  | _ -> (
                    match (shortcut fn, args) with
                    | Some ("predecessor", deps), [N a] ->
                        note deps ;
                        Some (N (if Z.sign a > 0 then Z.pred a else Z.zero))
                    | Some ("sub", deps), [N a; N b] ->
                        note deps ;
                        Some (N (truncated_sub a b))
                    (* The remainder by zero never wraps, so n % 0 = n; the
                       quotient by zero is zero. *)
                    | Some ("mod", deps), [N a; N b] ->
                        note deps ;
                        Some (N (if Z.sign b = 0 then a else Z.rem a b))
                    | Some ("quotient", deps), [N a; N b] ->
                        note deps ;
                        Some (N (if Z.sign b = 0 then Z.zero else Z.div a b))
                    | _ -> (
                      match (classify [] fn, args) with
                      | Some ("add", deps), [N a; N b] ->
                          note deps ;
                          Some (N (Z.add a b))
                      | Some ("mul", deps), [N a; N b] ->
                          note deps ;
                          Some (N (multiply a b))
                      | Some ("factorial", deps), [N n] ->
                          note deps ;
                          let count = bounded_int n !fuel in
                          let value = ref Z.one in
                          for i = 2 to count do
                            spend () ;
                            value := multiply !value (Z.of_int i)
                          done ;
                          Some (N !value)
                      | _ -> None ) )
                in
                match fast with
                | Some v -> v
                | None -> (
                    let equations = arr (get r "equations") in
                    let matched values =
                      List.find_map
                        (fun e ->
                          let ps = arr (get e "patterns") in
                          require
                            (List.length ps = List.length values)
                            "recursive arity" ;
                          let bindings = ref [] in
                          if List.for_all2 (pattern bindings) ps values then
                            Some (e, !bindings)
                          else None )
                        equations
                    in
                    (* Iterating primitive Nat recursion avoids host-stack growth. The override
        replaces only the exact preceding call at the preceding argument tuple. *)
                    let pos = num (get r "decreasingParameter") in
                    let primitive =
                      match nth args pos with
                      | N n -> (
                          let zero =
                            List.mapi (fun i x -> if i = pos then N Z.zero else x) args
                          in
                          match matched zero with
                          | None -> None
                          | Some (e, b) ->
                              let count = bounded_int n !fuel in
                              let prefix_key = (fn, zero) in
                              let start, initial =
                                match Hashtbl.find_opt prefixes prefix_key with
                                | Some (index, value) when index <= count ->
                                    (index, value)
                                | _ ->
                                    let value =
                                      evaluate b override (term_json [] (get e "body"))
                                    in
                                    Hashtbl.replace memo prefix_key value ;
                                    (0, value)
                              in
                              let value = ref initial in
                              (* Retain exact evaluated prefixes for this fixed argument tuple. *)
                              for i = start to count - 1 do
                                let previous =
                                  List.mapi
                                    (fun j x -> if j = pos then N (Z.of_int i) else x)
                                    args
                                in
                                let next =
                                  List.mapi
                                    (fun j x ->
                                      if j = pos then N (Z.of_int (i + 1)) else x )
                                    args
                                in
                                match matched next with
                                | None -> fail "unmatched recursive constructor"
                                | Some (e, b) ->
                                    value :=
                                      evaluate b
                                        (Some ((fn, previous), !value))
                                        (term_json [] (get e "body")) ;
                                    Hashtbl.replace memo (fn, next) !value ;
                                    Hashtbl.replace prefixes prefix_key (i + 1, !value)
                              done ;
                              Some !value )
                      | _ -> None
                    in
                    match primitive with
                    | Some v ->
                        note [fn] ;
                        v
                    | None -> (
                      match matched args with
                      | Some (e, b) ->
                          note [fn] ;
                          evaluate b override (term_json [] (get e "body"))
                      | None -> App (fn, args) ) ) )
            | None -> (
              match if permitted fn then List.assoc_opt fn bodies else None with
              | Some body ->
                  let params = List.map str (arr (get body "parameters")) in
                  require (List.length params = List.length args) "function body arity" ;
                  note [fn] ;
                  evaluate (List.combine params args) override
                    (term_json [] (get body "body"))
              | None -> App (fn, args) )
          in
          Hashtbl.replace memo key result ;
          result )
  in
  ( (fun bindings term -> evaluate bindings None term)
  , fun () -> sorted (Hashtbl.fold (fun n () acc -> n :: acc) used []) )

(* A rule pattern normalized once, as evaluation leaves values: every name
   permitted, nothing recorded, each variable an opaque value that no rule or
   definition applies to, then the variables restored. *)
let opaque = "\000pattern:"

let normalize_with rules env term =
  let evaluate, _ = evaluator_with ~in_pattern:true rules env (fun _ -> true) in
  let rec variables acc = function
    | V n -> if List.mem n acc then acc else n :: acc
    | App (_, ts) -> List.fold_left variables acc ts
    | _ -> acc
  in
  let bindings = List.map (fun n -> (n, App (opaque ^ n, []))) (variables [] term) in
  let prefix = String.length opaque in
  let rec restore = function
    | App (f, []) when String.length f >= prefix && String.sub f 0 prefix = opaque ->
        V (String.sub f prefix (String.length f - prefix))
    | App (f, ts) -> App (f, List.map restore ts)
    | t -> t
  in
  restore (evaluate bindings term)

let rec term_to_json = function
  | V n -> Obj [("tag", Str "var"); ("name", Str n)]
  | N n -> Obj [("tag", Str "nat"); ("value", Str (Z.to_string n))]
  | App (f, ts) -> Obj [("tag", Str "app"); ("fn", Str f); ("args", Arr (List.map term_to_json ts))]
  | B _ -> fail "bound index in a rule pattern"

(* The rules of an environment by function and by predicate, parsed once per
   environment snapshot. They are installed in `ruleOrder`, each normalized
   under the rules before it unless the checking snapshot carries its patterns
   as normalized at registration (`normalizedPatterns`). Every theorem in
   `computationRules` and `typingRules` appears exactly once in `ruleOrder`,
   and conversely, with the conclusion its list requires and the lists in
   that order. *)
let rule_cache = ref None

let environment_rules env =
  match !rule_cache with
  | Some (e, rules) when e == env -> rules
  | _ ->
      let computation = pairs (optional env "computationRules" (Arr []))
      and typing = pairs (optional env "typingRules" (Arr []))
      and order = List.map str (arr (optional env "ruleOrder" (Arr [])))
      and stored = pairs (optional env "normalizedPatterns" (Arr [])) in
      let rules = Hashtbl.create 16 and typings = Hashtbl.create 16 in
      let owners = Hashtbl.create 16 in
      let own kind (name, names) =
        List.iter
          (fun j ->
            let t = str j in
            require (not (Hashtbl.mem owners t)) ("rule listed twice " ^ t) ;
            Hashtbl.replace owners t (kind, name) )
          (arr names)
      in
      List.iter (own true) computation ;
      List.iter (own false) typing ;
      Logic.unique order ;
      require
        ( List.length order = Hashtbl.length owners
        && List.for_all (Hashtbl.mem owners) order )
        "ruleOrder must list every rule theorem exactly once" ;
      ( if order <> [] then
        let theorems = Hashtbl.create 4096 in
        List.iter (fun (n, f) -> Hashtbl.replace theorems n f) (pairs (get env "theorems")) ;
        let functions = pairs (get env "functions") in
        let constructors =
          List.concat_map
            (fun (_, d) -> List.map (fun c -> str (get c "name")) (arr (get d "constructors")))
            (pairs (get env "datatypes"))
        in
        List.iter
          (fun t ->
            let computes, name = Hashtbl.find owners t in
            let statement =
              match Hashtbl.find_opt theorems t with
              | Some f -> f
              | None -> fail ("unknown computation rule theorem " ^ t)
            in
            let rec conclusion f =
              match str (get f "tag") with
              | "forall" -> conclusion (get f "body")
              | "imp" -> conclusion (get f "right")
              | _ -> f
            in
            let c = conclusion statement in
            require
              ( if computes then
                str (get c "tag") = "eq"
                && str (get (get c "left") "tag") = "app"
                && str (get (get c "left") "fn") = name
                && name <> "zero" && name <> "succ"
                && List.mem_assoc name functions
                && not (List.mem name constructors)
              else
                str (get c "tag") = "pred"
                && str (get c "pred") = name
                && arr (get c "args") <> [] )
              ("rule theorem does not conclude as its list requires " ^ t) ;
            let rule = parse_rule t statement in
            let table = if computes then rules else typings in
            let patterns =
              match List.assoc_opt t stored with
              | Some ps -> List.map (term_json []) (arr ps)
              | None -> List.map (normalize_with (rules, typings) env) rule.patterns
            in
            let rec quantified acc f =
              if str (get f "tag") = "forall" then
                quantified (str (get f "variable") :: acc) (get f "body")
              else acc
            in
            let rec mentions x = function
              | V n -> n = x
              | App (_, ts) -> List.exists (mentions x) ts
              | _ -> false
            in
            require
              (List.for_all
                 (fun x -> List.exists (mentions x) patterns)
                 (quantified [] statement))
              ("rule loses a variable when its patterns are evaluated " ^ t) ;
            let previous = Option.value (Hashtbl.find_opt table name) ~default:[] in
            Hashtbl.replace table name (previous @ [{rule with patterns}]) )
          order ;
        (* Each list is its rules in registration order. *)
        let ordered table (name, names) =
          require
            ( List.map (fun r -> r.theorem) (Hashtbl.find table name)
            = List.map str (arr names) )
            ("rules of " ^ name ^ " out of registration order")
        in
        List.iter (ordered rules) computation ;
        List.iter (ordered typings) typing ) ;
      let result = (rules, typings) in
      rule_cache := Some (env, result) ;
      result

(* Normalize a registered rule's pattern (named JSON) in this environment. *)
let normalize_pattern env pattern =
  term_to_json (normalize_with (environment_rules env) env (term_json [] pattern))

let evaluator env allowed =
  evaluator_with (environment_rules env) env (fun n -> List.mem n allowed)

let check env formula definitions =
  require
    (definitions = sorted definitions)
    "computation dependencies must be sorted and unique" ;
  let known =
    pairs (get env "functionBodies") @ pairs (get env "recursiveFunctions")
  and rules = rule_theorems env in
  List.iter
    (fun n -> if not (List.mem n rules) then ignore (lookup known n))
    definitions ;
  let left, right =
    match formula with
    | Eq (a, b) -> (a, b)
    | _ -> fail "computation requires equality"
  in
  let ev1, used1 = evaluator env definitions
  and ev2, used2 = evaluator env definitions in
  let a = ev1 [] left and b = ev2 [] right in
  require (a = b) "different computed normal forms" ;
  require
    (sorted (used1 () @ used2 ()) = definitions)
    "inexact computation dependencies"

let rational env formula =
  let cls = "Grace.Cumulus.Rat.Operations.rationalClass"
  and add = "Grace.Core.Nat.Rec.add"
  and mul = "Grace.Core.Nat.Rec.mul" in
  let left, right =
    match formula with
    | Eq (App (l, [N a; N b; N m]), App (r, [N c; N d; N n]))
      when l = cls && r = cls && Z.sign m > 0 && Z.sign n > 0 ->
        ([N a; N b; N m], [N c; N d; N n])
    | _ -> fail "rational computation needs natural classes with positive denominators"
  in
  require
    (List.mem_assoc "Naturals" (pairs (get env "datatypes")))
    "rational computation requires Naturals" ;
  let cross first second =
    match (first, second) with
    | [a; b; m], [c; d; n] ->
        Eq
          ( App (add, [App (mul, [n; a]); App (mul, [m; d])])
          , App (add, [App (mul, [m; c]); App (mul, [n; b])]) )
    | _ -> assert false
  in
  let names = ["a"; "b"; "m"; "c"; "d"; "n"] in
  let vars = List.map (fun n -> V n) names in
  let a = List.filteri (fun i _ -> i < 3) vars
  and b = List.filteri (fun i _ -> i >= 3) vars in
  let premises =
    List.map (fun x -> Pred ("Nat", [x])) vars
    @ [Imp (Eq (V "m", N Z.zero), False); Imp (Eq (V "n", N Z.zero), False); cross a b]
  in
  let schema =
    List.fold_right
      (fun n body -> All (abstract n body))
      names
      (List.fold_right
         (fun p body -> Imp (p, body))
         premises
         (Eq (App (cls, a), App (cls, b))))
  in
  let theorem = lookup (pairs (get env "theorems")) (cls ^ ".eq") in
  require
    (formula_json [] theorem = schema)
    "rational computation requires proved quotient criterion" ;
  check env (cross left right) [add; mul]
