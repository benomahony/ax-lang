import Ax.Parsing

namespace Ax.Formatting

open Ax.Parsing

private def commentsBetween (source : List Char) (start stop : Nat) : List String :=
  let gap := String.mk ((source.drop start).take (stop - start))
  (gap.splitOn "\n").filterMap (fun line =>
    let chars := line.toList.dropWhile Char.isWhitespace
    if chars.head? == some '#' then some (String.mk chars) else none)

private def separator (previous next : String) (definition header : Bool) : String :=
  if previous.isEmpty then ""
  else if previous == "." then "\n"
  else if definition && ((previous == "=" && header) || next == "Assert") then "\n    "
  else if ["(", "{"].contains previous || [")", "}", ",", ":", "."].contains next then ""
  else if next == "(" &&
      !["not", "and", "or", "implies", ":", "=", "Assert", "Prove", "|"].contains previous then ""
  else " "

private def renderTokens (source : List Char) (previous : String) (lastEnd : Nat)
    (definition header : Bool) : List Token → List String
  | [] => []
  | token :: rest =>
    let comments := commentsBetween source lastEnd token.offset
    let commentText :=
      if comments.isEmpty then ""
      else (if previous.isEmpty then "" else "\n") ++ String.intercalate "\n" comments ++ "\n"
    if token.text.isEmpty then
      if comments.isEmpty then
        if previous.isEmpty then [] else ["\n"]
      else [commentText]
    else
      let space :=
        if comments.isEmpty then separator previous token.text definition header
        else commentText ++ (if definition then "    " else "")
      let nextDefinition := if token.text == "." then false else definition || token.text == "Define"
      let nextHeader := token.text == "Define" || (header && previous != "=")
      space :: token.text :: renderTokens source token.text
        (token.offset + token.text.length) nextDefinition nextHeader rest

/-- Canonical lexical layout for syntactically valid source. Comments remain
    anchored between the same tokens; no AST information is discarded.
    Formatting does not require successful type checking. -/
def formatSource (source : String) : Except ParseError String := do
  let _ ← parseLocated source
  let tokens ← lex source
  pure (String.join (renderTokens source.toList "" 0 false false tokens))

end Ax.Formatting
