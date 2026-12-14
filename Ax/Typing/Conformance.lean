import Ax.Typing

namespace Ax.Typing.Conformance

open Ax.Syntax Ax.Typing

def sig : Signature := {
  domains := [("Person", ["Alice", "Bob", "Charlie"]), ("Payment", ["P1"])]
  relations := [
    ("parent_of", ["Person", "Person"]),
    ("ancestor_of", ["Person", "Person"]),
    ("authenticated", ["Payment"])]
}

def ancestry : Definition := {
  name := "ancestor_of"
  parameters := [⟨"a", "Person"⟩, ⟨"p", "Person"⟩]
  body := .disj
    (.relation "parent_of" [.bound "a", .bound "p"])
    (.ex "q" "Person" (.conj
      (.relation "parent_of" [.bound "a", .bound "q"])
      (.relation "ancestor_of" [.bound "q", .bound "p"])))
  assertions := [
    .all "person" "Person" (.neg (.relation "ancestor_of"
      [.bound "person", .bound "person"]))]
}

#guard sig.valid
#guard checkDefinition sig ancestry
#guard checkExpr sig [] (.relation "parent_of" [.entity "Alice", .entity "Bob"])
#guard !(checkExpr sig [] (.relation "parent_of" [.entity "P1", .entity "Bob"]))
#guard !(checkExpr sig [] (.relation "parent_of" [.entity "Alice"]))
#guard !(checkExpr sig [] (.relation "parent_of" [.entity "Alice", .entity "Bob", .entity "Charlie"]))
#guard !(checkExpr sig [] (.relation "missing" []))
#guard !(checkExpr sig [] (.relation "parent_of" [.bound "a", .entity "Bob"]))
#guard !(checkExpr sig [] (.all "p" "Missing" (.truth true)))
#guard checkExpr sig [] (.all "p" "Person" (.relation "parent_of" [.bound "p", .entity "Bob"]))
#guard !(checkExpr sig [] (.all "p" "Payment" (.relation "parent_of" [.bound "p", .entity "Bob"])))
#guard checkExpr sig [("p", "Payment")] (.all "p" "Person" (.relation "parent_of" [.bound "p", .entity "Bob"]))
#guard !(checkExpr sig [] (.conj (.truth false) (.relation "missing" [])))
#guard !(checkDefinition sig { ancestry with assertions := [.relation "missing" []] })
#guard !(checkDefinition sig { ancestry with parameters := [⟨"a", "Person"⟩, ⟨"a", "Person"⟩] })
#guard !(checkDefinition sig { ancestry with name := "missing" })
#guard !(Signature.valid { sig with domains := [("Person", ["Alice", "Alice"])] })
#guard !(Signature.valid { sig with relations := [("parent_of", ["Missing"])] })
#guard (checkedExpr sig [] (.relation "authenticated" [.entity "P1"])).isSome
#guard !(checkedExpr sig [] (.relation "authenticated" [.entity "Alice"])).isSome

end Ax.Typing.Conformance
