import Ax.Formatting

namespace Ax.Formatting.Conformance

open Ax.Formatting Ax.Parsing

private def formatted (source : String) : String :=
  match formatSource source with
  | .ok result => result
  | .error _ => "<error>"

private def tokenTexts (source : String) : List String :=
  match lex source with
  | .ok tokens => tokens.map Token.text
  | .error _ => []

private def stable (source : String) : Bool :=
  match formatSource source with
  | .error _ => false
  | .ok result =>
    formatted result == result && tokenTexts source == tokenTexts result &&
      (match parse result with | .ok _ => true | .error _ => false)

#guard formatted "" == ""
#guard formatted "  \n  " == ""
#guard formatted "Type T={ A , B } . Relation r ( x : T ) is closed ." ==
  "Type T = {A, B}.\nRelation r(x: T) is closed.\n"
#guard formatted "Define r ( )= true Assert r ( ) ." ==
  "Define r() =\n    true\n    Assert r().\n"
#guard formatted "Assert not(true and false)." == "Assert not (true and false).\n"
#guard formatted "Find{ x in T | r (x) } ." == "Find {x in T | r(x)}.\n"
#guard formatted "# hello\nType T={A}. # bye" == "# hello\nType T = {A}.\n# bye\n"
#guard formatted "  # comment only" == "# comment only\n"
#guard formatted "Assert true # explanation\n and false." == "Assert true\n# explanation\nand false.\n"
#guard formatted "Fact missing()." == "Fact missing().\n"
#guard (match formatSource "Assert true" with | .error _ => true | .ok _ => false)
#guard stable "Define r()= true Assert r()."
#guard stable "Assert (not(true) implies (false or true))."
#guard stable "Type T={A,B}.\n# hello\nRelation r(x:T) is closed.\nFind {x in T | r(x)}."
#guard stable "Assert true # inline\n and false. # trailing"
#guard stable "# one\n\n# two"
#guard stable "Defer proof obligation: true. Prove true assuming obligation."
#guard stable "Assert forall p in T: exists q in T: r(p,q)."

#guard formatted "Define same(x:T,y:T)=x=y." == "Define same(x: T, y: T) =\n    x = y.\n"
#guard stable "Type T={A}. Prove A=A in T."

end Ax.Formatting.Conformance
