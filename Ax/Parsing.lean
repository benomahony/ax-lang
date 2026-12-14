import Ax.Syntax

namespace Ax.Parsing

open Ax.Syntax

structure Token where
  text : String
  offset : Nat
  deriving Repr

structure ParseError where
  code : String
  offset : Nat
  expected : String
  found : String
  deriving Repr

private def wordChar (c : Char) : Bool :=
  c.isAlpha || c.isDigit || c == '_'

private def flushWord (word : List Char) (start : Nat) : List Token :=
  if word.isEmpty then [] else [⟨String.mk word.reverse, start⟩]

private def scan : List Char → Nat → List Char → Nat → Bool →
    Except ParseError (List Token)
  | [], offset, word, start, _ =>
    .ok (flushWord word start ++ [⟨"", offset⟩])
  | c :: cs, offset, word, start, comment =>
    if comment then
      scan cs (offset + 1) [] (offset + 1) (c != '\n')
    else if wordChar c then
      scan cs (offset + 1) (c :: word) (if word.isEmpty then offset else start) false
    else do
      let emitted := flushWord word start
      if c == '#' then
        let rest ← scan cs (offset + 1) [] (offset + 1) true
        pure (emitted ++ rest)
      else if c.isWhitespace then
        let rest ← scan cs (offset + 1) [] (offset + 1) false
        pure (emitted ++ rest)
      else if "{}(),.:=|".toList.contains c then
        let rest ← scan cs (offset + 1) [] (offset + 1) false
        pure (emitted ++ (⟨String.singleton c, offset⟩ :: rest))
      else
        .error ⟨"invalid-character", offset, "identifier or punctuation", String.singleton c⟩

def lex (source : String) : Except ParseError (List Token) :=
  scan source.toList 0 [] 0 false

abbrev Parser (α : Type) := List Token → Except ParseError (α × List Token)

private def peek : List Token → String
  | [] => ""
  | t :: _ => t.text

private def parseError (code expected : String) (ts : List Token) : ParseError :=
  match ts with
  | [] => ⟨code, 0, expected, "end of input"⟩
  | t :: _ => ⟨code, t.offset, expected, if t.text == "" then "end of input" else t.text⟩

private def expect (text : String) : Parser Unit := fun ts =>
  match ts with
  | t :: rest =>
    if t.text == text then .ok ((), rest)
    else .error (parseError "unexpected-token" text ts)
  | [] => .error (parseError "unexpected-token" text ts)

private def reserved : List String :=
  ["Type", "Relation", "Fact", "Define", "Assert", "Prove", "Defer", "Find",
   "is", "closed", "open", "proof", "assuming", "in", "forall", "exists",
   "true", "false", "not", "and", "or", "implies"]

private def identifier : Parser Name := fun ts =>
  match ts with
  | t :: rest =>
    match t.text.toList with
    | c :: _ =>
      if (c.isAlpha || c == '_') && t.text.toList.all wordChar &&
          !reserved.contains t.text then .ok (t.text, rest)
      else .error (parseError "expected-identifier" "identifier" ts)
    | [] => .error (parseError "expected-identifier" "identifier" ts)
  | [] => .error (parseError "expected-identifier" "identifier" ts)

private def items (item : Parser α) (closing : String) :
    Nat → Bool → Parser (List α)
  | 0, _, ts => .error (parseError "parser-budget" closing ts)
  | fuel + 1, allowEmpty, ts => do
    if allowEmpty && peek ts == closing then
      let (_, rest) ← expect closing ts
      pure ([], rest)
    else
      let (value, rest) ← item ts
      if peek rest == closing then
        let (_, next) ← expect closing rest
        pure ([value], next)
      else
        let (_, next) ← expect "," rest
        let (values, remaining) ← items item closing fuel false next
        pure (value :: values, remaining)

private def parameter : Parser Parameter := fun ts => do
  let (name, rest) ← identifier ts
  let (_, rest) ← expect ":" rest
  let (ty, rest) ← identifier rest
  pure (⟨name, ty⟩, rest)

private def parameters : Parser (List Parameter) := fun ts => do
  let (_, rest) ← expect "(" ts
  items parameter ")" (rest.length + 1) true rest

private def term (scope : List Name) : Parser Term := fun ts => do
  let (name, rest) ← identifier ts
  pure (if scope.contains name then .bound name else .entity name, rest)

private def arguments (scope : List Name) : Parser (List Term) := fun ts => do
  let (_, rest) ← expect "(" ts
  items (term scope) ")" (rest.length + 1) true rest

private def application (scope : List Name) : Parser (Name × List Term) := fun ts => do
  let (name, rest) ← identifier ts
  let (args, rest) ← arguments scope rest
  pure ((name, args), rest)

private def binder : Parser (Name × Name) := fun ts => do
  let (name, rest) ← identifier ts
  let (_, rest) ← expect "in" rest
  let (ty, rest) ← identifier rest
  pure ((name, ty), rest)

/-- Left and right binding powers; implication is right associative. -/
private def infixOp : String → Option (Nat × Nat × (Expr → Expr → Expr))
  | "implies" => some (1, 1, Expr.implies)
  | "or" => some (2, 3, Expr.disj)
  | "and" => some (3, 4, Expr.conj)
  | _ => none

mutual
  private def expression : Nat → Nat → List Name → Parser Expr
    | 0, _, _, ts => .error (parseError "parser-budget" "expression" ts)
    | fuel + 1, minPrec, scope, ts => do
      let (lhs, rest) ←
        match peek ts with
        | "true" => pure (Expr.truth true, ts.drop 1)
        | "false" => pure (Expr.truth false, ts.drop 1)
        | "(" => do
          let (p, rest) ← expression fuel 0 scope (ts.drop 1)
          let (_, rest) ← expect ")" rest
          pure (p, rest)
        | "not" => do
          let (p, rest) ← expression fuel 4 scope (ts.drop 1)
          pure (Expr.neg p, rest)
        | "forall" => do
          let ((name, ty), rest) ← binder (ts.drop 1)
          let (_, rest) ← expect ":" rest
          let (p, rest) ← expression fuel 0 (name :: scope) rest
          pure (Expr.all name ty p, rest)
        | "exists" => do
          let ((name, ty), rest) ← binder (ts.drop 1)
          let (_, rest) ← expect ":" rest
          let (p, rest) ← expression fuel 0 (name :: scope) rest
          pure (Expr.ex name ty p, rest)
        | _ => do
          if peek (ts.drop 1) == "=" then
            let (lhs, rest) ← term scope ts
            let (_, rest) ← expect "=" rest
            let (rhs, rest) ← term scope rest
            if peek rest == "in" then
              let (ty, rest) ← identifier (rest.drop 1)
              pure (Expr.equal lhs rhs (some ty), rest)
            else
              pure (Expr.equal lhs rhs none, rest)
          else
            let ((name, args), rest) ← application scope ts
            pure (Expr.relation name args, rest)
      expressionTail fuel minPrec scope lhs rest

  private def expressionTail : Nat → Nat → List Name → Expr → Parser Expr
    | 0, _, _, _, ts => .error (parseError "parser-budget" "expression" ts)
    | fuel + 1, minPrec, scope, lhs, ts => do
      match infixOp (peek ts) with
      | none => pure (lhs, ts)
      | some (left, right, op) =>
        if left < minPrec then pure (lhs, ts)
        else
          let (rhs, rest) ← expression fuel right scope (ts.drop 1)
          expressionTail fuel minPrec scope (op lhs rhs) rest
end

private def expr (scope : List Name) : Parser Expr := fun ts =>
  expression (2 * (ts.length + 1)) 0 scope ts

private def localAssertions (scope : List Name) :
    Nat → Parser (List Expr)
  | 0, ts => .error (parseError "parser-budget" "Assert or period" ts)
  | fuel + 1, ts => do
    if peek ts == "Assert" then
      let (p, rest) ← expr scope (ts.drop 1)
      let (ps, next) ← localAssertions scope fuel rest
      pure (p :: ps, next)
    else
      let (_, rest) ← expect "." ts
      pure ([], rest)

private def declaration : Parser Declaration := fun ts => do
  let rest := ts.drop 1
  match peek ts with
  | "Type" =>
    let (name, rest) ← identifier rest
    let (_, rest) ← expect "=" rest
    let (_, rest) ← expect "{" rest
    let (entities, rest) ← items identifier "}" (rest.length + 1) true rest
    let (_, rest) ← expect "." rest
    pure (.finiteType name entities, rest)
  | "Relation" =>
    let (name, rest) ← identifier rest
    let (params, rest) ← parameters rest
    let (_, rest) ← expect "is" rest
    let mode ← match peek rest with
      | "closed" => pure RelationMode.closed
      | "open" => pure RelationMode.openWorld
      | _ => .error (parseError "unexpected-token" "open or closed" rest)
    let (_, rest) ← expect "." (rest.drop 1)
    pure (.relation name params mode, rest)
  | "Fact" =>
    let positive := peek rest != "not"
    let rest := if positive then rest else rest.drop 1
    let ((name, args), rest) ← application [] rest
    let (_, rest) ← expect "." rest
    pure (.fact name args positive, rest)
  | "Define" =>
    let (name, rest) ← identifier rest
    let (params, rest) ← parameters rest
    let (_, rest) ← expect "=" rest
    let scope := params.map Parameter.name
    let (body, rest) ← expr scope rest
    let (assertions, rest) ← localAssertions scope (rest.length + 1) rest
    pure (.define (Definition.mk name params body assertions), rest)
  | "Assert" =>
    let (p, rest) ← expr [] rest
    let (_, rest) ← expect "." rest
    pure (.assertion p, rest)
  | "Prove" =>
    let (p, rest) ← expr [] rest
    if peek rest == "assuming" then
      let (names, rest) ← items identifier "." (rest.length + 1) false (rest.drop 1)
      pure (.prove p names, rest)
    else
      let (_, rest) ← expect "." rest
      pure (.prove p [], rest)
  | "Defer" =>
    let (_, rest) ← expect "proof" rest
    let (name, rest) ← identifier rest
    let (_, rest) ← expect ":" rest
    let (p, rest) ← expr [] rest
    let (_, rest) ← expect "." rest
    pure (.deferProof name p, rest)
  | "Find" =>
    let (_, rest) ← expect "{" rest
    let ((name, ty), rest) ← binder rest
    let (_, rest) ← expect "|" rest
    let (p, rest) ← expr [name] rest
    let (_, rest) ← expect "}" rest
    let (_, rest) ← expect "." rest
    pure (.find name ty p, rest)
  | _ => .error (parseError "expected-declaration" "declaration keyword" ts)

structure LocatedDeclaration where
  offset : Nat
  value : Declaration
  deriving Repr

private def declarations : Nat → List Token → Except ParseError (List LocatedDeclaration)
  | 0, ts => .error (parseError "parser-budget" "declaration" ts)
  | fuel + 1, ts => do
    if peek ts == "" then pure []
    else
      let offset := (ts.head?.map Token.offset).getD 0
      let (d, rest) ← declaration ts
      let ds ← declarations fuel rest
      pure (⟨offset, d⟩ :: ds)

/-- Offsets count Unicode code points from the start of the source. -/
def parseLocated (source : String) : Except ParseError (List LocatedDeclaration) := do
  let tokens ← lex source
  declarations (tokens.length + 1) tokens

def parse (source : String) : Except ParseError Program := do
  let ds ← parseLocated source
  pure (ds.map LocatedDeclaration.value)

end Ax.Parsing
