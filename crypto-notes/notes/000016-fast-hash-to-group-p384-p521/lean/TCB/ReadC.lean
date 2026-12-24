import Isa.Word.Text
import NistP.Word.Table
import Std.Data.HashMap
/-!
# The reader of C functions on words

The trusted reading of code/c/field/portable.c and of the files that Gen/flatten.py writes. It takes unsigned arithmetic
on 64 and 128 bits, tables of constants, arrays at constant indices, loops with a constant number of turns, calls, and
the helpers of code/c/field/helpers.h, whose meanings are built in. There is no preprocessor: the one directive that
it takes is the inclusion of helpers.h at the head of a file.

A function becomes a straight-line function on words. Its inputs are its word parameters and the elements of the arrays
that it reads (a byte is a word below 256); its results are the elements of the arrays that it may write and the returned
value. Loops are unrolled and calls stay calls. Literals are `int` below 2^31 and are otherwise used with 64-bit
operands only; `u8` and `carry` values occur under casts only, so no other promotion takes place. The barriers against
optimisation (`hide`, `keep`, `keep128`, `in_memory`) and the hints that keep addresses in vector registers (`hold`, `take`,
`room`) have no effect.

The reader refuses all other text, and what C leaves undefined here: indices out of range, reads of elements without a
value, shifts by the width or more, and overlapping arguments that change the result of the callee. Entries
(`FASTP_PUBLIC`) have to read their inputs before they write their results, so that the reading holds for overlapping
buffers. No index may depend on data. Only functions named as counted may branch on a word, where both arms are merged,
or have one loop that ends at a limit from a word: it runs all its turns, each under the condition that it is due, and
its body becomes a function `f_turn1`.
-/
namespace HashToGroup.ReadC
open NistP Isa NistP.Word Isa.Word Lean Elab Command

inductive Ty | u8 | carry | u64 | u128 | void
  deriving DecidableEq, Repr, Inhabited

inductive Ex
  | num (n : Nat) | var (x : String) | idx (a : String) (i : Ex) | addr (e : Ex) | cast (t : Ty) (e : Ex)
  | un (op : String) (e : Ex) | bin (op : String) (a b : Ex) | call (f : String) (args : List Ex)
  deriving Repr, Inhabited

inductive St
  | array (t : Ty) (x : String) (n : Nat) (zero : Bool) | decl (t : Ty) (x : String) (e : Ex) | assign (l e : Ex) | expr (e : Ex)
  | loop (i : String) (n : Nat) (limit : Option String) (body : List St) | ite (c : Ex) (a b : List St) | ret (e : Ex)
  | unset (t : Ty) (x : String)
  deriving Repr, Inhabited

structure Param where
  name : String
  ty : Ty
  len : Option Nat
  const : Bool
  restrict : Bool
  deriving Inhabited

structure Func where
  name : String
  ret : Ty
  params : List Param
  body : List St
  pub : Bool
  deriving Inhabited

/-! ## Tokens and syntax -/

partial def tokens : List Char → Array String → Array String
  | [], acc => acc
  | '/' :: '*' :: r, acc =>
    let rec skip : List Char → List Char
      | '*' :: '/' :: r => r
      | _ :: r => skip r
      | [] => ['/']
    tokens (skip r) acc
  | '\n' :: '#' :: r, acc =>          -- a directive is one token
    let (w, r) := r.span (· != '\n')
    tokens r (acc.push (String.ofList ('#' :: w)))
  | c :: r, acc =>
    if c.isWhitespace then tokens r acc
    else if c.isAlphanum || c == '_' then
      let (w, r) := (c :: r).span fun c => c.isAlphanum || c == '_'
      tokens r (acc.push (String.ofList w))
    else match r with
      | d :: r' =>
        if ["<<", ">>", "++", "--", "!=", "&&"].contains (String.ofList [c, d]) then tokens r' (acc.push (String.ofList [c, d]))
        else tokens r (acc.push c.toString)
      | [] => acc.push c.toString

abbrev P := ReaderT (Array String) (StateT Nat (Except String))

def peek (k := 0) : P String := do pure ((← read).getD ((← get) + k) "")
def next : P String := do let t ← peek; modify (· + 1); pure t
def fail {α : Type} (msg : String) : P α := do
  throw s!"{msg} near: {((← read).extract ((← get) - 6) ((← get) + 6)).toList}"
def expect (s : String) : P Unit := do if (← peek) == s then modify (· + 1) else fail s!"expected {s}"
def accept (s : String) : P Bool := do if (← peek) == s then modify (· + 1); pure true else pure false

def keywords : List String :=
  ["alignas", "alignof", "asm", "auto", "bool", "break", "case", "char", "const", "constexpr", "continue", "default", "do", "double",
   "else", "enum", "extern", "false", "float", "for", "goto", "if", "inline", "int", "long", "nullptr", "register", "restrict", "return",
   "short", "signed", "sizeof", "static", "static_assert", "struct", "switch", "thread_local", "true", "typedef", "typeof",
   "typeof_unqual", "union", "unsigned", "void", "volatile", "while",
   -- C++: keywords and the spellings of operators
   "and", "and_eq", "bitand", "bitor", "catch", "char8_t", "char16_t", "char32_t", "class", "compl", "concept", "consteval",
   "constinit", "const_cast", "co_await", "co_return", "co_yield", "decltype", "delete", "dynamic_cast", "explicit", "export",
   "friend", "mutable", "namespace", "new", "noexcept", "not", "not_eq", "operator", "or", "or_eq", "private", "protected",
   "public", "reinterpret_cast", "requires", "static_cast", "template", "this", "throw", "try", "typeid", "typename", "using",
   "virtual", "wchar_t", "xor", "xor_eq",
   -- names that a preprocessor defines for some targets, or that the headers define as macros
   "linux", "unix", "sun", "i386", "NULL", "offsetof", "unreachable"]

def ident : P String := do
  let t ← next
  if t.endsWith "_held" || t.endsWith "_room" || t == "here_" then fail "a name that hold, room or here makes"
  if t.front.isAlpha && !t.startsWith "FASTP_" && !keywords.contains t && t.all (fun c => c.isAlphanum || c == '_') then pure t else fail "name expected"

def tyOf (s : String) : Option Ty :=
  [("u8", Ty.u8), ("uint8_t", .u8), ("carry", .carry), ("u64", .u64), ("uint64_t", .u64), ("u128", .u128),
   ("void", .void)].lookup s

def number (s : String) : Option Nat :=
  if s.endsWith "u" then (parseHex ((s.drop 2).dropEnd 1).toString).filter fun n => s.startsWith "0x" && 2 ^ 32 ≤ n && n < 2 ^ 64
  else if s.startsWith "0x" then (parseHex (s.drop 2).toString).filter fun n => s.length > 2 && n < 2 ^ 64
  else if s.length > 1 && s.startsWith "0" || !s.all Char.isDigit then none else s.toNat?.filter (· < 2 ^ 63)

def nat : P Nat := do
  match number (← peek) with
  | some n => modify (· + 1); pure n
  | none => fail "number expected"

/-- Binary operators, loosest first, all associating to the left. -/
def levels : List (List String) := [["|"], ["^"], ["&"], ["!="], ["<<", ">>"], ["+", "-"], ["*"]]

mutual
partial def binary : List (List String) → P Ex
  | [] => unary
  | ops :: r => do
    let mut e ← binary r
    while ops.contains (← peek) do
      let o ← next
      e := .bin o e (← binary r)
    pure e
partial def unary : P Ex := do
  let t ← next
  if t == "~" || t == "-" then return .un t (← unary)
  if t == "&" then return .addr (← unary)
  if t == "(" then
    if let some ty := tyOf (← peek) then
      modify (· + 1); expect ")"
      return .cast ty (← unary)
    let e ← binary levels
    expect ")"
    return e
  if let some n := number t then return .num n
  unless t.front.isAlpha do fail "expression expected"
  if ← accept "[" then
    let i ← binary levels
    expect "]"
    return .idx t i
  if ← accept "(" then
    let mut args := #[]
    while !(← accept ")") do
      args := args.push (← binary levels)
      discard (accept ",")
    return .call t args.toList
  pure (.var t)
end

def expr : P Ex := binary levels

/-- The expression names the variable. -/
partial def Ex.names (x : String) : Ex → Bool
  | .num _ => false
  | .var y => y == x
  | .idx a i => a == x || i.names x
  | .addr e | .cast _ e | .un _ e => e.names x
  | .bin _ a b => a.names x || b.names x
  | .call f l => f == x || l.any (·.names x)

/-- `u64 x, y; adds2(&c, &x, a, b, &y, d, e);` is read as `u64 x = addc(&c, a, b); u64 y = addc(&c, d, e);`, and so for up to six links
and for `subs4`, `subs6`.  C computes the operands before the first link, so they must name neither the results nor the carry. -/
def chain (xs : Array String) : P (Array St) := do
  let some f := [(s!"adds{xs.size}", "addc"), (s!"subs{xs.size}", "subb")].lookup (← next) | fail "chain"
  unless if f == "addc" then xs.size ≤ 6 else [4, 6].contains xs.size do fail "chain"
  expect "("; expect "&"
  let c ← ident
  let links ← xs.mapM fun x => do
    for s in [",", "&", x, ","] do expect s
    let a ← expr
    expect ","
    let b ← expr
    if (xs.push c).any fun y => a.names y || b.names y then fail "operand of a chain"
    pure (St.decl .u64 x (.call f [.addr (.var c), a, b]))
  expect ")"; expect ";"
  pure links

/-- `hold(x);` declares a copy of `x`, and `take(x);` assigns it to `x`.  `room(x, n);` declares an array and a pointer `x` to it. -/
def parked : P (Array St) := do
  let f ← next
  expect "("
  let x ← ident
  if f == "room" then
    expect ","
    let n + 1 ← nat | fail "room"
    expect ")"; expect ";"
    return #[.array .u64 x (n + 1) false, .unset .void ("#pointer " ++ x)]
  expect ")"; expect ";"
  pure (#[.expr (.call ("#" ++ f) [.var x])] ++ if f == "hold" then #[.unset .void ("#held " ++ x)] else #[])

mutual
partial def block : P (List St) := do
  expect "{"
  let mut r := #[]
  while !(← accept "}") do r := r ++ (← statements)
  pure r.toList
/-- Statements between the declaration of words and their chain don't know these words. -/
partial def statements : P (Array St) := do
  if ["hold", "take", "room"].contains (← peek) then return ← parked
  unless (← peek) == "u64" && (← peek 2) == "," do return #[← statement]
  expect "u64"
  let mut xs := #[← ident]
  while ← accept "," do xs := xs.push (← ident)
  expect ";"
  let mut r := #[]
  while (← peek 1) != "(" || (← peek 5) != "&" || (← peek 6) != xs[0]! do r := r ++ (← statements)
  pure (r ++ (← chain xs))
partial def statement : P St := do
  if ← accept "for" then
    expect "("; expect "size_t"
    let i ← ident
    for s in ["=", "0", ";", i, "<"] do expect s
    let n ← nat
    let limit ← if ← accept "&&" then do expect i; expect "<"; some <$> ident else pure none
    for s in [";", i, "++", ")"] do expect s
    return .loop i n limit (← block)
  if ← accept "if" then
    expect "("
    let .bin "!=" c (.num 0) ← expr | fail "condition"
    expect ")"
    let a ← block
    return .ite c a (← if ← accept "else" then block else pure [])
  if ← accept "return" then
    let e ← expr
    expect ";"
    return .ret e
  if let some t := tyOf (← peek) then
    modify (· + 1)
    let x ← ident
    if ← accept "[" then
      let n ← nat
      expect "]"
      unless t == .u8 || t == .u64 do fail "type of an array"
      let zero ← accept "="
      if zero then for s in ["{", "0", "}"] do expect s
      expect ";"
      return .array t x n zero
    if ← accept ";" then return .unset t x
    expect "="
    let e ← expr
    expect ";"
    return .decl t x e
  let e ← expr
  if ← accept "=" then
    let v ← expr
    expect ";"
    return .assign e v
  expect ";"
  let .call .. := e | fail "statement"
  pure (.expr e)
end

def param : P Param := do
  let const ← accept "const"
  let some ty := tyOf (← next) | fail "type expected"
  let name ← ident
  if ← accept "[" then
    let restrict ← accept "restrict"
    let n ← nat
    expect "]"
    unless ty == .u8 || ty == .u64 do fail "type of an array"
    return ⟨name, ty, some n, const, restrict⟩
  pure ⟨name, ty, none, const, false⟩

/-- Constant tables and functions. -/
partial def file (tabs : Array (String × Array Nat)) (fs : Array Func) : P (Array (String × Array Nat) × Array Func) := do
  if (← get) == (← read).size then return (tabs, fs)
  if ← accept "static" then
    expect "const"
    unless tyOf (← next) == some .u64 do fail "type of a table"
    let x ← ident
    if x.any Char.isLower then fail "name of a table"
    expect "["
    let n ← nat
    for s in ["]", "=", "{"] do expect s
    let mut d := #[]
    while !(← accept "}") do
      d := d.push (← nat)
      expect ","
    expect ";"
    unless d.size == n do fail "table"
    return ← file (tabs.push (x, d)) fs
  let kind ← next
  unless ["FASTP_STATIC", "FASTP_LAYER", "FASTP_PUBLIC"].contains kind do fail "definition expected"
  let some ret := tyOf (← next) | fail "type expected"
  let name ← ident
  -- a prefix such as p384_ or fastp384_ keeps the names apart from those of the C library
  let digits := ((name.dropPrefix "fast").dropPrefix "p").takeWhile Char.isDigit
  unless !digits.isEmpty && ["p", "fastp"].any (name.startsWith s!"{·}{digits}_") do fail "name of a function"
  expect "("
  let mut ps := #[]
  while !(← accept ")") do
    ps := ps.push (← param)
    discard (accept ",")
  file tabs (fs.push ⟨name, ret, ps.toList, ← block, kind == "FASTP_PUBLIC"⟩)

/-! ## Meaning -/

inductive Val
  | lit (n : Int)                     -- literals, loop counters and index arithmetic
  | w (t : Ty) (a : Atom)             -- u8, carry (0 or 1) or u64
  | d (lo hi : Atom)
  | counter (x : Atom)                -- the counter of a loop that ends at a limit
  | ptr (arr off : Nat)
  | ref (x : String)                  -- address of a carry variable
  | unset (t : Ty)                    -- a variable without a value
  | unit
  deriving Inhabited

structure Arr where
  ty : Ty
  cells : Array (Option Atom)
  writable : Bool
  param : Bool := false
  deriving Inhabited

/-- What callers need to know of a function: which parameters it reads. -/
structure Sig where
  id : Nat
  f : Func
  reads : List Bool
  fn : Fn
  early : Bool       -- no parameter is read after one was written
  varies : Bool      -- a branch depends on data
  deriving Inhabited

structure S where
  body : Array Stmt := #[]
  next : Nat
  arrs : Array Arr
  vars : Std.HashMap String Val
  ret : Option Val := none
  aliasOk : List (String × List Nat) := []
  names : Array String := #[]         -- in the order of their declarations
  fresh : Nat := 0                    -- the number of the next function
  extra : Array (String × Fn) := #[]
  varies : Bool := false
  wrote : Bool := false
  late : Bool := false

abbrev M := ReaderT (Std.HashMap String Sig × Array Arr × Std.HashMap String Val) (StateT S (Except String))

def emit (s : Stmt) : M Atom :=
  modifyGet fun st => (.n st.next, { st with body := st.body.push s, next := st.next + s.width })
def op (o : Op) (a : Atom) (b : Atom := .c 0) (c : Atom := .c 0) : M Atom := emit (.op o a b c)
def k (n : Nat) : Atom := .c (BitVec.ofNat 64 n)
def funnel (lo hi : Atom) (n : Nat) : M Atom := do op .or (← op .shr lo (k n)) (← op .shl hi (k (64 - n)))

def word : Val → M Atom
  | .w .u64 a => pure a
  | .lit n => if 0 ≤ n ∧ n < 2 ^ 64 then pure (k n.toNat) else throw "constant out of range"
  | _ => throw "a 64-bit word is expected"
def wide : Val → M (Atom × Atom)
  | .d a b => pure (a, b)
  | v => do pure (← word v, .c 0)
def add128 : Atom × Atom → Atom × Atom → M Val
  | (a, b), (c, d) => do pure (.d (← op .add a c) (← op .adc b d (← op (.carry 64) a c)))
def sub128 : Atom × Atom → Atom × Atom → M Val
  | (a, b), (c, d) => do pure (.d (← op .sub a c) (← op .sbb b d (← op (.borrow 64) a c)))
def bit : Val → M Atom
  | .w .carry a => pure a
  | .lit n => if n = 0 ∨ n = 1 then pure (k n.toNat) else throw "carry"
  | _ => throw "a carry is expected"
def count (v : Val) (lo hi : Nat) : M Nat :=
  match v with
  | .lit n => if lo ≤ n ∧ n < hi then pure n.toNat else throw s!"constant {n} out of range"
  | _ => throw "a constant is expected"

def load (arr i : Nat) : M Atom := do
  modify fun s => { s with late := s.late || s.wrote && s.arrs[arr]!.param && !s.arrs[arr]!.writable }
  match (← get).arrs[arr]!.cells[i]? with
  | some (some a) => pure a
  | some none => throw "read of an uninitialised element"
  | none => throw "index out of range"
def store (arr i : Nat) (a : Atom) : M Unit := do
  let x := (← get).arrs[arr]!
  unless x.writable && i < x.cells.size do throw "bad store"
  modify fun s => { s with wrote := s.wrote || x.param
                           arrs := s.arrs.modify arr fun x => { x with cells := x.cells.set! i (some a) } }
def pointer (v : Val) (t : Ty) : M (Nat × Nat) := do
  let .ptr a o := v | throw "a pointer is expected"
  unless (← get).arrs[a]!.ty == t do throw "pointer to another type"
  pure (a, o)
def loads (a o n : Nat) : M (List Atom) := (List.range n).mapM fun i => load a (o + i)
def lookupVar (x : String) : M Val := do
  match (← get).vars[x]? with
  | some v => pure v
  | none => throw s!"unknown name {x}"
def setVar (x : String) (v : Val) : M Unit := modify fun s => { s with vars := s.vars.insert x v }
def plus (i : Val) (o : Nat) : M Nat := do pure (o + (← count i 0 (2 ^ 31)))
def apart (p q : Nat × Nat) (n m : Nat) : Bool := p.1 != q.1 || p.2 + n ≤ q.2 || q.2 + m ≤ p.2

def shift128 (o : Op) (lo hi : Atom) (n : Nat) : M Val := do
  let rest (a : Atom) := if n = 64 then pure a else op o a (k (n - 64))
  if o == .shl then
    if n < 64 then pure (.d (← op .shl lo (k n)) (← funnel lo hi (64 - n)))
    else pure (.d (.c 0) (← rest lo))
  else if n < 64 then pure (.d (← funnel lo hi n) (← op o hi (k n)))
  else pure (.d (← rest hi) (.c 0))

partial def assigned : St → List String
  | .assign (.var x) _ => [x]
  | .loop _ _ _ b => b.flatMap assigned
  | .ite _ a b => (a ++ b).flatMap assigned
  | _ => []

def rename (r : Atom → Atom) : Stmt → Stmt
  | .op o a b c => .op o (r a) (r b) (r c)
  | .cat l => .cat (l.map fun s => { s with src := r s.src })
  | .sel x l => .sel (r x) (l.map r)
  | .app g l n => .app g (l.map r) n
  | .assert a => .assert (r a)

/-- Leaves out the statements on which no result depends. -/
def prune (f : Fn) : Fn := Id.run do
  let total := f.nIn + (f.body.map (·.width)).sum
  let mark (u : Array Bool) (l : List Atom) := l.foldl (fun u a => match a with | .n m => u.set! m true | _ => u) u
  let mut used := mark (.replicate total false) f.outs
  let mut kept : List (Nat × Stmt) := []
  let mut next := total
  for s in f.body.reverse do
    next := next - s.width
    if (List.range s.width).any (used[next + ·]!) then
      used := mark used s.atoms
      kept := (next, s) :: kept
  let mut place := Array.range total
  let mut n := f.nIn
  for (i, s) in kept do
    for d in [0:s.width] do place := place.set! (i + d) (n + d)
    n := n + s.width
  let r : Atom → Atom := fun | .n m => .n place[m]! | a => a
  return ⟨f.nIn, kept.map (rename r ·.2), f.outs.map r⟩

def merge (c : Atom) (a b : Atom) : M Atom := if a == b then pure a else op .mux c a b

mutual
/-- Expressions without effects. -/
partial def eval : Ex → M Val
  | .num n => pure (.lit n)
  | .var x => lookupVar x
  | .idx a i => do
    let .ptr arr o ← lookupVar a | throw "not an array"
    pure (.w (← get).arrs[arr]!.ty (← load arr (← plus (← eval i) o)))
  | .addr (.idx a i) => do
    let .ptr arr o ← lookupVar a | throw "not an array"
    let o ← plus (← eval i) o
    -- an address beyond the end of its array is undefined in C, even where nothing is read there
    unless o ≤ (← get).arrs[arr]!.cells.size do throw "address out of range"
    pure (.ptr arr o)
  | .addr (.var x) => do
    let .w .carry _ ← lookupVar x | throw "address"
    pure (.ref x)
  | .addr _ => throw "address"
  | .cast t e => do
    match t, ← eval e with
    | .u64, .lit n => pure (.w .u64 (.c (BitVec.ofInt 64 n)))
    | .u64, .counter x => pure (.w .u64 x)
    | .u64, .d lo _ => pure (.w .u64 lo)
    | .u64, .w .u8 a => .w .u64 <$> emit (.cat [⟨a, 0, 8⟩])
    | .u64, .w .carry a | .u64, .w .u64 a => pure (.w .u64 a)
    | .u128, v => do let (a, b) ← wide v; pure (.d a b)
    | .u8, v => do .w .u8 <$> emit (.cat [⟨← word v, 0, 8⟩])
    | _, _ => throw "cast"
  | .un o e => do
    let .w .u64 a ← eval e | throw "unary operator"
    .w .u64 <$> if o == "~" then op .xor a (.c (-1)) else op .sub (.c 0) a
  | .bin o a b => do
    let x ← eval a
    if o == "<<" || o == ">>" then
      let s := if o == "<<" then Op.shl else .shr
      match x with
      | .w .u64 v => return .w .u64 (← op s v (k (← count (← eval b) 0 64)))
      | .d lo hi => return ← shift128 s lo hi (← count (← eval b) 1 128)
      | _ => throw "shift"
    match x, ← eval b with
    | .lit m, .lit n =>
      let r ← match o with | "+" => pure (m + n) | "-" => pure (m - n) | "*" => pure (m * n) | _ => throw "operator"
      if [m, n, r].all (·.natAbs < 2 ^ 31) then pure (.lit r) else throw "index arithmetic out of range"
    | x@(.d ..), y | x, y@(.d ..) =>
      match o with
      | "+" => add128 (← wide x) (← wide y)
      | "-" => sub128 (← wide x) (← wide y)
      | _ => throw "operator on 128 bits"
    | x, y =>
      let some s := [("+", Op.add), ("-", .sub), ("*", .mul), ("&", .and), ("|", .or), ("^", .xor)].lookup o | throw "operator"
      .w .u64 <$> op s (← word x) (← word y)
  | .call f args => do
    if let ("ld", [.var a, i]) := (f, args) then
      let .w .u64 x ← eval (.idx a i) | throw "ld of another type"
      return .w .u64 x
    match f, ← args.mapM eval with
    | "hide", [a] | "keep", [a] => .w .u64 <$> word a
    | "keep128", [a] => do let (a, b) ← wide a; pure (.d a b)
    | "mac", [s, a, b] => do let (a, b) := (← word a, ← word b); add128 (← wide s) (← op .mul a b, ← op .umulh a b)
    | "is_zero", [a] => do .w .u64 <$> op .sub (.c 0) (← op .eqz (← word a))
    | "bit_mask", [a, i] => do .w .u64 <$> op .sub (.c 0) (← op (.ext (← count i 0 64) 1) (← word a))
    | "carry_mask", [c] => do .w .u64 <$> op .sub (.c 0) (← bit c)
    | "choose", [m, a, b] => do .w .u64 <$> op (.tern 202) (← word m) (← word a) (← word b)
    | "shrd", [a, b, n] => do .w .u64 <$> funnel (← word a) (← word b) (← count n 1 64)
    | "mulw", [a, b] => do let (a, b) := (← word a, ← word b); pure (.d (← op .mul a b) (← op .umulh a b))
    | "load_be64", [p] => do
      let (a, o) ← pointer p .u8
      .w .u64 <$> emit (.cat ((← loads a o 8).reverse.map (⟨·, 0, 8⟩)))
    | _, _ => throw s!"call of {f} inside an expression"

/-- Calls with effects; they stand alone or on the right of a declaration. -/
partial def effect (e : Ex) : M Val := do
  let .call f args := e | eval e
  if let ("in_memory", [.var x]) := (f, args) then
    let .ptr .. ← lookupVar x | throw "in_memory"
    return .unit
  -- pointers and counters are not assigned to, so the copy is what the variable holds
  if let (true, [.var x]) := (f == "#hold" || f == "#take", args) then
    if f == "#take" then discard (lookupVar ("#held " ++ x))
    unless (← lookupVar x) matches .lit _ do discard (lookupVar ("#pointer " ++ x))
    return .unit
  let some sig := (← read).1[f]? | do
    unless ["addc", "subb", "store_be64", "copy"].contains f do return ← eval e
    match f, ← args.mapM eval with
    | "store_be64", [p, x] =>
      let ((a, o), x) := (← pointer p .u8, ← word x)
      for i in [0:8] do store a (o + i) (← emit (.cat [⟨x, 56 - 8 * i, 8⟩]))
      pure .unit
    | "copy", [d, s, n] =>
      let (d, s, n) := (← pointer d .u64, ← pointer s .u64, ← count n 0 (2 ^ 31))
      if d == (s.1, s.2 + 1) then throw "copy: overlap"   -- two words may go at a time
      for i in [0:n] do store d.1 (d.2 + i) (← load s.1 (s.2 + i))
      pure .unit
    | _, [.ref c, a, b] =>
      let (a, b, x) := (← word a, ← word b, ← bit (← lookupVar c))
      let r ← op (if f == "addc" then .adc else .sbb) a b x
      let y ← op (if f == "addc" then .carry 64 else .borrow 64) a b x
      modify fun s => { s with vars := s.vars.insert c (.w .carry y) }
      pure (.w .u64 r)
    | _, _ => throw s!"arguments of {f}"
  if sig.f.pub then throw s!"call of the public function {f}"
  let vs ← args.mapM eval
  unless vs.length == sig.f.params.length do throw s!"arguments of {f}"
  let mut ins : List Atom := []
  let mut back : List (Nat × Nat) := []
  let mut seen : Array (Option (Nat × Nat × Param)) := #[]
  let mut same : Array Nat := #[]
  for (v, p, reads) in vs.zip (sig.f.params.zip sig.reads) do
    let some n := p.len | ins := ins ++ [← word v]; same := same.push seen.size; seen := seen.push none
    let (a, o) ← pointer v p.ty
    unless o + n ≤ (← get).arrs[a]!.cells.size do throw s!"argument of {f} too short"
    if reads then ins := ins ++ (← loads a o n)
    if !p.const then back := back ++ (List.range n).map fun i => (a, o + i)
    let mut j := seen.size
    for (q, i) in seen.toList.zipIdx do
      if let some (a', o', q) := q then
        if !(p.const && q.const) && !apart (a, o) (a', o') n q.len.get! then
          unless o == o' && p.len == q.len && p.const != q.const && !p.restrict && !q.restrict do
            throw s!"arguments of {f} overlap"
        if a == a' && o == o' && p.len == q.len then j := min j i
    same := same.push j
    seen := seen.push (some (a, o, p))
  -- inputs that are the same need no care unless a result lies there too
  let written := (same.toList.zip sig.f.params).filterMap fun (j, p) => if p.len.isSome && !p.const then some j else none
  same := same.mapIdx fun i j => if written.contains j then j else i
  let arrs := (← get).arrs
  if (!sig.early || sig.f.params.any (·.restrict)) && back.any (arrs[·.1]!.param) && seen.any (·.any fun q => arrs[q.1]!.param && !arrs[q.1]!.writable) then
    modify ({ · with late := true })
  -- the same array for an input and a result: the callee must give the same function
  if same.toList != List.range same.size && !(← get).aliasOk.contains (f, same.toList) then
    let fn := sig.fn
    let (shared, place, s) ← (run (← read) sig.f sig.reads same.toList (← get).aliasOk 0 : Except _ _)
    let r : Atom → Atom := fun | .n i => if i < fn.nIn then .n place[i]! else .n i | a => a
    unless shared.outs == fn.outs.map r && shared.body == fn.body.map (rename r) && s.extra.isEmpty do
      throw s!"{f} does not allow its arguments to be the same"
    modify fun st => { st with aliasOk := (f, same.toList) :: s.aliasOk }
  let width := back.length + (if sig.f.ret == .void then 0 else 1)
  if sig.varies then modify ({ · with varies := true })
  let .n first ← emit (.app sig.id ins width) | unreachable!
  for ((a, i), j) in back.zipIdx do store a i (.n (first + j))
  pure (if sig.f.ret == .void then .unit else .w sig.f.ret (.n (first + back.length)))

partial def convert (t : Ty) (v : Val) : M Val :=
  match t, v with
  | .u64, v => .w .u64 <$> word v
  | .u128, v => do let (a, b) ← wide v; pure (.d a b)
  | .carry, v => .w .carry <$> bit v
  | _, _ => throw "conversion"

/-- Both arms, merged by `c`. -/
partial def branch (c : Atom) (a b : M Unit) : M Unit := do
  modify ({ · with varies := true })
  let before ← get
  a
  let yes ← get
  modify fun s => { s with arrs := before.arrs, vars := before.vars }   -- (`wrote` stays: an over-estimate)
  b
  if (← get).ret.isSome then throw "return in a branch"
  for x in before.names do
    if let (some u, some v) := (yes.vars[x]?, (← get).vars[x]?) then
      setVar x <| ← match u, v with
        | .w t p, .w _ q => .w t <$> merge c p q
        | .d p p', .d q q' => do pure (.d (← merge c p q) (← merge c p' q'))
        | .unset t, _ => pure (.unset t)
        | _, v => pure v
  for j in [0:before.arrs.size] do
    let cells ← (yes.arrs[j]!.cells.zip (← get).arrs[j]!.cells).mapM fun
      | (some p, some q) => some <$> merge c p q
      | _ => pure none
    modify fun s => { s with arrs := s.arrs.modify j ({ · with cells }) }

partial def bind (x : String) (v : Val) : M Unit := do
  if (← get).vars.contains x || (← read).1.contains x then throw s!"{x} is declared twice"
  modify fun s => { s with vars := s.vars.insert x v, names := if s.names.contains x then s.names else s.names.push x }

/-- A loop that ends at a limit. A turn is a function of the variables that change, the elements of arrays, the other
words and the counter. -/
partial def outline (i : String) (n : Nat) (limit : String) (b : List St) : M Unit := do
  let s ← get
  unless s.extra.isEmpty do throw "a second loop with a limit"
  let words := s.names.toList.filter fun x => !x.startsWith "#" && s.vars[x]? matches some (.w .u64 _)
  let (vs, fixed) := words.partition fun x => s.vars.contains ("#assigned " ++ x)
  let cells := s.arrs.toList.zipIdx.flatMap fun (a, j) =>
    if a.param || a.writable then (List.range a.cells.size).filterMap fun e => a.cells[e]!.map fun _ => (j, e) else []
  -- other variables are out of reach, and elements without a value are without one afterwards
  modify fun s => { s with vars := s.vars.map fun x v => if (vs ++ fixed).contains x || v matches .ptr .. then v else .unit }
  let total := vs.length + cells.length + fixed.length + 1
  for (x, m) in vs.zipIdx ++ fixed.zipIdx (vs.length + cells.length) do setVar x (.w .u64 (.n m))
  for ((j, e), m) in cells.zipIdx vs.length do
    modify fun s => { s with arrs := s.arrs.modify j fun a => { a with cells := a.cells.set! e (some (.n m)) } }
  modify fun s => { s with body := #[], next := total }
  bind i (.counter (.n (total - 1)))
  branch (← op .ltu (.n (total - 1)) (← word (← lookupVar limit))) (exec b) (pure ())
  let t ← get
  unless t.extra.isEmpty do throw "a second loop with a limit"
  if t.ret.isSome then throw "return in a loop"
  let after := (← vs.mapM fun x => do word (← lookupVar x)) ++ (← cells.mapM fun c => load c.1 c.2)
  let outs := after.zipIdx.filter fun (a, m) => a != .n m
  -- leave out the inputs that are not used
  let live := (prune ⟨total, t.body.toList, outs.map (·.1)⟩).body
  let used := (live.flatMap (·.atoms) ++ outs.map (·.1)).foldl
    (fun u a => match a with | .n m => u.setIfInBounds m true | _ => u) (Array.replicate total false)
  let keep := (List.range total).filter (used[·]!)
  let place := keep.zipIdx.foldl (fun p (m, q) => p.set! m q) (Array.replicate total 0)
  let r : Atom → Atom := fun | .n m => .n (if m < total then place[m]! else m - total + keep.length) | a => a
  let body := t.body.toList.map (rename r)
  let extra := #[("turn1", prune ⟨keep.length, body, outs.map (r ·.1)⟩)]
  set { s with extra, varies := true, wrote := t.wrote, late := t.late || t.wrote, aliasOk := t.aliasOk }
  for j in [0:n] do
    let now := ((← vs.mapM fun x => do word (← lookupVar x)) ++ (← cells.mapM fun c => load c.1 c.2) ++
      (← fixed.mapM fun x => do word (← lookupVar x)) ++ [k j]).toArray
    let args := keep.map (now[·]!)
    let .n first ← emit (.app t.fresh args outs.length) | unreachable!
    for ((_, m), q) in outs.zipIdx do
      if m < vs.length then setVar vs[m]! (.w .u64 (.n (first + q)))
      else let c := cells[m - vs.length]!; store c.1 c.2 (.n (first + q))

partial def exec (l : List St) : M Unit := do
  let outer := (← get).vars
  let mut mine : List String := []
  for s in l do
    if (← get).ret.isSome then throw "statement after return"
    match s with
    | .array t x n zero =>
      bind x (.ptr (← get).arrs.size 0)
      modify fun s => { s with arrs := s.arrs.push ⟨t, .replicate n (if zero then some (.c 0) else none), true, false⟩ }
      mine := x :: mine
    | .decl t x e => bind x (.unset t); setVar x (← convert t (← effect e)); mine := x :: mine
    | .assign (.var x) e =>
      let t ← match ← lookupVar x with | .w t _ | .unset t => pure t | .d .. => pure .u128 | _ => throw "assignment"
      setVar x (← convert t (← effect e))
    | .assign (.idx a i) e =>
      let .ptr arr o ← lookupVar a | throw "not an array"
      let i ← plus (← eval i) o
      match (← get).arrs[arr]!.ty, ← eval e with
      | .u8, .w .u8 x => store arr i x
      | .u64, v => store arr i (← word v)
      | _, _ => throw "store"
    | .assign .. => throw "assignment"
    | .unset t x => bind x (.unset t); mine := x :: mine
    | .expr e => discard (effect e)
    | .loop i n limit b =>
      -- neither the counter nor the limit changes, so a turn that is not due is followed by no turn that is
      if (b.flatMap assigned).any fun x => x == i || limit == some x then throw "the counter or the limit changes"
      if let some x := limit then outline i n x b
      else
        for j in [0:n] do
          bind i (.lit j)
          exec b
          modify fun s => { s with vars := s.vars.erase i }
      if (← get).ret.isSome then throw "return in a loop"
    | .ite c a b => branch (← word (← eval c)) (exec a) (exec b)
    | .ret e => let v ← eval e; modify fun s => { s with ret := some v }
  modify fun s => { s with vars := mine.foldl (·.erase ·) s.vars }
  unless (← get).vars.size == outer.size do throw "scope"

/-- The word function of `f`; parameter `i` is the same array as parameter `same[i]`.  Also gives, for each input,
the input that stands for it. -/
partial def run (env : Std.HashMap String Sig × Array Arr × Std.HashMap String Val) (f : Func) (reads : List Bool)
    (same : List Nat) (ok : List (String × List Nat)) (fresh : Nat) : Except String (Fn × Array Nat × S) := do
  let mut arrs := env.2.1
  let mut vars := (f.body.flatMap assigned).foldl (fun m x => m.insert ("#assigned " ++ x) Val.unit) env.2.2
  let mut n := 0
  let mut stands : Array Nat := #[]
  let mut place : Array Nat := #[]
  for (p, r, j) in f.params.zip (reads.zip same) do
    if vars.contains p.name || env.1.contains p.name then throw s!"{p.name} is declared twice"
    let some len := p.len | do
      unless p.ty == .u64 do throw "parameter"
      vars := vars.insert p.name (.w .u64 (.n n)); stands := stands.push n; n := n + 1; place := place.push 0
    let a := if j < place.size then place[j]! else arrs.size
    if a == arrs.size then arrs := arrs.push ⟨p.ty, .replicate len none, false, true⟩
    if !p.const then arrs := arrs.modify a ({ · with writable := true })
    if r then
      for i in [0:len] do
        match arrs[a]!.cells[i]! with
        | some (.n m) => stands := stands.push m
        | _ => arrs := arrs.modify a (fun x => { x with cells := x.cells.set! i (some (.n (n + i))) }); stands := stands.push (n + i)
      n := n + len
    vars := (vars.insert p.name (.ptr a 0)).insert ("#pointer " ++ p.name) .unit
    place := place.push a
  let act : M (List Atom) := do
    exec f.body
    let outs ← (f.params.zip place.toList).flatMapM fun (p, a) =>
      match p.len with
      | some len => if p.const then pure [] else loads a 0 len
      | none => pure []
    match f.ret, (← get).ret with
    | .void, none => pure outs
    | .u64, some v => do pure (outs ++ [← word v])
    | _, _ => throw "return"
  let names := (f.params.map (·.name)).toArray
  let (outs, s) ← (act.run env).run { next := n, arrs, vars, names, fresh, aliasOk := ok }
  pure (⟨n, s.body.toList, outs⟩, stands, s)
end

/-- The meanings of functions, in order.  An array that may be written counts as an input only if the function needs
its contents.  The functions named in `leave` are read, but the table leaves them open.  Functions other than those named
in `counted` must not branch on data, nor call a function that does. -/
def meanings (arrs : Array Arr) (vars : Std.HashMap String Val) (fs : Array Func) (leave counted : List String) :
    Except String (Array (String × Option Fn)) := do
  let mut sigs : Std.HashMap String Sig := {}
  let mut res := #[]
  for f in fs do
    if sigs.contains f.name || vars.contains f.name then
      throw s!"{f.name} is defined twice"
    let ids := List.range f.params.length
    let reads := f.params.map fun p => p.const || p.len.isNone
    -- the smallest set of written arrays that have to be inputs
    let subsets := (ids.filter (!reads[·]!)).foldr (fun i l => l ++ l.map (i :: ·)) [[]]
    let tries := (subsets.mergeSort (·.length ≤ ·.length)).map fun s => ids.map fun i => reads[i]! || s.contains i
    let attempt (r : List Bool) := (run (sigs, arrs, vars) f r ids [] res.size).map ((r, ·))
    let (reads, fn, _, s) ← (tries.foldl (fun x r => Except.orElseLazy x fun _ => attempt r) (.error "")).mapError
      (s!"{f.name}: {·}")
    if f.pub && (s.late || f.params.any (·.restrict) || (f.params.zip reads).any fun (p, r) => p.const != r) then
      throw s!"{f.name} reads an input after it wrote a result"
    if s.varies && !counted.contains f.name then throw s!"{f.name} is not constant time"
    unless leave.contains f.name do res := res ++ s.extra.map fun (n, g) => (s!"{f.name}_{n}", some g)
    sigs := sigs.insert f.name ⟨res.size, f, reads, fn, !s.late, s.varies⟩
    res := res.push (f.name, if leave.contains f.name then none else some (prune fn))
  pure res

/-- The names of types, helpers and macros (not the words in strings). -/
def takenNames (helpers routines : String) : List String :=
  let unquoted (l : String) := " ".intercalate (((l.replace "\\\"" "").splitOn "\"").zipIdx.filterMap fun (s, i) => if i % 2 == 0 then some s else none)
  let ts := (tokens ('\n' :: ("\n".intercalate ((helpers.splitOn "\n").map unquoted)).toList) #[]).toList
  ["u8", "uint8_t", "carry", "int", "size_t", "u64", "uint64_t", "u128", "two", "halves", "void", "restrict"] ++
    (ts.zip ts.tail).filterMap (fun (a, b) => if b == "(" then some a else none) ++
    (ts ++ (tokens ('\n' :: routines.toList) #[]).toList).filterMap fun a =>
      if a.startsWith "#define " then some ((a.drop 8).takeWhile fun c => c.isAlphanum || c == '_').toString else none

/-- The built-in meanings are those of one text of helpers.h and of routines.h, which it includes. A change of either
changes this number, against oversight. -/
def fingerprint (helpers routines : String) : UInt64 := hash (helpers, routines)

def readC (helpers routines text : String) (leave counted : List String) : Except String (Array (String × Option Fn)) := do
  unless fingerprint helpers routines == 15996046731953677415 do throw s!"the helpers differ: {fingerprint helpers routines}"
  if text.any (fun c => c == '\\' || c == '?' || c.toNat ≥ 127 || c.toNat < 32 && c != '\n') then
    throw "unexpected character"
  let ts := tokens ('\n' :: text.toList) #[]
  let ts := if ts[0]? == some "#include \"helpers.h\"" then ts.extract 1 else ts
  let ((tabs, fs), _) ← ((file #[] #[]).run ts).run 0
  let taken := takenNames helpers routines
  let arrs := tabs.map fun (_, d) => (⟨.u64, d.map (some <| k ·), false, false⟩ : Arr)
  let vars := tabs.zipIdx.foldl (fun m (t, i) => m.insert t.1 (Val.ptr i 0))
    (taken.foldl (fun m x => m.insert x Val.unit) {})
  unless vars.size == taken.eraseDups.length + tabs.size do throw "a table's name is taken"
  meanings arrs vars fs leave counted

/-- `c_unit N from "file.c" leave ["g", ..] counted ["h", ..]` defines `N.<function>`, `N.<function>.id`, the table `N` and `N.names`.
No function may branch on data, but for those named after `counted`. Each call in the text
has to be a call in the table: the reader drops statements whose results are not used. -/
elab "c_unit " name:ident " from " file:str " leave " "[" lv:str,* "]" " counted " "[" pub:str,* "]" : command => do
  let helpers ← readSource "../../code/c/field/helpers.h"
  let routines ← readSource "../../code/c/field/routines.h"
  let base := (← getCurrNamespace) ++ name.getId
  let text ← readSource file.getString
  match readC helpers routines text (lv.getElems.toList.map (·.getString))
      (pub.getElems.toList.map (·.getString)) with
  | .error e => throwError e
  | .ok t => liftCoreM do
    let turn (i : Nat) := t[i]!.1.endsWith "_turn1"  -- the body of a counted loop
    let calls (f : String) := ((t.find? (·.1 == f)).bind (·.2)).elim 0 (·.body.countP fun | .app g .. => !turn g | _ => false)
    let ts := (tokens text.toList #[]).toList.splitOnP (["FASTP_STATIC", "FASTP_LAYER", "FASTP_PUBLIC"].contains ·)
    for (f, part) in ((t.toList.map (·.1)).filter (!·.endsWith "_turn1")).zip ts.tail do
      let written := (part.zip part.tail).countP (fun (g, p) => p == "(" && t.any (·.1 == g)) - 1
      unless written = calls f + calls (f ++ "_turn1") do throwError "{f}: a call is dropped"
    addTable base t
    addDef (base ++ `names) (toTypeExpr (List String)) (toExpr (t.toList.map (·.1)))

end HashToGroup.ReadC
