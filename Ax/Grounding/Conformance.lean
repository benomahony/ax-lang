import Ax.Grounding

namespace Ax.Grounding.Conformance

open Ax.Syntax Ax.Grounding

private def ancestor : Definition := {
  name := "ancestor_of"
  parameters := [⟨"a", "Person"⟩, ⟨"p", "Person"⟩]
  body := .disj
    (.relation "parent_of" [.bound "a", .bound "p"])
    (.ex "q" "Person" (.conj
      (.relation "parent_of" [.bound "a", .bound "q"])
      (.relation "ancestor_of" [.bound "q", .bound "p"])))
  assertions := [.truth false]
}

private def family : Program := [
  .finiteType "Person" ["Alice", "Bob", "Charlie"],
  .relation "parent_of" [⟨"a", "Person"⟩, ⟨"p", "Person"⟩] .closed,
  .fact "parent_of" [.entity "Alice", .entity "Bob"] true,
  .fact "parent_of" [.entity "Bob", .entity "Charlie"] true,
  .define ancestor]

private def relation (name : Name) (args : List Name) : Expr :=
  .relation name (args.map Term.entity)

private def status (program : Program) (expr : Expr) (expected : Ax.Status)
    (bindings : List Binding := []) : Bool :=
  match groundProgram program with
  | .error _ => false
  | .ok g =>
    match groundExpr g.environment.signature bindings expr with
    | .error _ => false
    | .ok formula => decide ((Ax.reason g.model formula).outcome.status = expected)

#guard status family (relation "ancestor_of" ["Alice", "Charlie"]) .entailed
#guard status family (relation "ancestor_of" ["Bob", "Charlie"]) .entailed
#guard status family (relation "ancestor_of" ["Charlie", "Alice"]) .refuted
#guard status family (relation "ancestor_of" ["Alice", "Alice"]) .refuted
#guard status family (.all "p" "Person" (.neg (.relation "ancestor_of" [.bound "p", .bound "p"]))) .entailed
#guard status (family ++ [.fact "parent_of" [.entity "Charlie", .entity "Alice"] true])
  (.all "p" "Person" (.neg (.relation "ancestor_of" [.bound "p", .bound "p"]))) .refuted
#guard status family (.relation "ancestor_of" [.bound "x", .entity "Charlie"]) .entailed [⟨"x", "Person", "Alice"⟩]
#guard status family (.ex "x" "Person" (.relation "ancestor_of" [.bound "x", .entity "Charlie"])) .entailed
#guard status family (.all "x" "Person" (.relation "ancestor_of" [.bound "x", .entity "Charlie"])) .refuted
#guard status family (.truth true) .entailed
#guard status [.define ⟨"r", [], .truth true, []⟩] (relation "r" []) .entailed
#guard status [.define ⟨"r", [], .truth false, []⟩] (relation "r" []) .refuted
#guard status [.define ⟨"r", [], relation "r" [], []⟩] (relation "r" []) .refuted
#guard status [.finiteType "Empty" []] (.all "x" "Empty" (.truth false)) .entailed
#guard status [.finiteType "Empty" []] (.ex "x" "Empty" (.truth true)) .refuted
#guard status [.finiteType "Empty" [], .define ⟨"r", [], .all "x" "Empty" (.truth false), []⟩] (relation "r" []) .entailed
#guard status [.finiteType "Empty" [], .define ⟨"r", [], .ex "x" "Empty" (.truth true), []⟩] (relation "r" []) .refuted
#guard status [.relation "r" [] .openWorld] (relation "r" []) .contingent
#guard status [.relation "r" [] .openWorld, .fact "r" [] false] (relation "r" []) .refuted
#guard status [.relation "r" [] .closed] (relation "r" []) .refuted
#guard status [.relation "r" [] .openWorld, .define ⟨"s", [], relation "r" [], []⟩] (relation "s" []) .contingent
#guard status [.finiteType "T" ["A"], .finiteType "U" ["A"],
  .relation "t" [⟨"x", "T"⟩] .closed, .relation "u" [⟨"x", "U"⟩] .closed,
  .fact "t" [.entity "A"] true] (relation "u" ["A"]) .refuted
#guard status (family ++ [.finiteType "Other" ["X"]])
  (.ex "x" "Person" (.relation "ancestor_of" [.bound "x", .entity "Charlie"]))
  .entailed [⟨"x", "Other", "X"⟩]
#guard (match groundProgram [.relation "r" [] .closed, .fact "r" [] true, .fact "r" [] false] with
  | .error (.coreError .inconsistentFacts) => true
  | _ => false)
#guard (match groundProgram [.fact "missing" [] true] with
  | .error (.staticError _) => true
  | _ => false)
#guard (match groundProgram family with
  | .ok g =>
    match groundExpr g.environment.signature [⟨"x", "Person", "Missing"⟩] (.truth true) with
    | .error (.invalidBinding "x") => true
    | _ => false
  | .error _ => false)
#guard (match groundProgram family with
  | .ok g => g.model.closedAtoms.length == 9 && g.model.derivedAtoms.length == 9 &&
      g.model.rules.length == 36 && g.model.axioms.isEmpty
  | .error _ => false)

end Ax.Grounding.Conformance
