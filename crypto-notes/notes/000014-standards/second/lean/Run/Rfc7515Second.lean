import Run.Value
import Standards.Rfc8037Second

/-! A JSON value is given in postfix form: `s` or `i` with a length of four octets and a text, `a` or `o` with a
count, or one octet for any other value. The parser is a table of texts and values, at the end of the arguments.
An operation whose name ends in `-why` gives the number of the refusal. -/
namespace Run.Rfc7515Second
open Standards Standards.Rfc7515Second Standards.Rfc7518Second

inductive J
  | string (s : String) | integer (i : Int) | array (l : List J) | object (m : List (String × J)) | other (tag : Byte)

def pairs : List J → Option (List (String × J))
  | [] => some []
  | .string k :: v :: rest => ((k, v) :: ·) <$> pairs rest
  | _ => none

def J.read (X : Bytes) : Option J := do
  let mut stack : List J := []
  let mut rest := X
  for _ in X do
    let tag :: tail := rest | break
    let n := natOfBytesBE (tail.take 4)
    let body := tail.drop 4
    match Char.ofNat tag.toNat with
    | 's' => (stack, rest) := (.string (← utf8.read (body.take n)) :: stack, body.drop n)
    | 'i' => (stack, rest) := (.integer (← (← utf8.read (body.take n)).toInt?) :: stack, body.drop n)
    | 'a' => (stack, rest) := (.array (stack.take n).reverse :: stack.drop n, body)
    | 'o' => (stack, rest) := (.object (← pairs (stack.take (2 * n)).reverse) :: stack.drop (2 * n), body)
    | _ => (stack, rest) := (.other tag :: stack, tail)
  let [v] := stack | none
  return v

def tagged (tag : Char) (n : Nat) : Bytes := .ofNat 8 tag.toNat :: (bytesBE (n := 4) (.ofNat _ n)).toList

/-- Members are written in the order of their names. -/
partial def J.write : J → Bytes
  | string s => tagged 's' (UTF8 s).length ++ UTF8 s
  | integer i => tagged 'i' (UTF8 (toString i)).length ++ UTF8 (toString i)
  | array l => l.flatMap write ++ tagged 'a' l.length
  | object m => ((m.mergeSort (·.1 ≤ ·.1)).flatMap fun (k, v) => write (string k) ++ write v) ++ tagged 'o' m.length
  | other tag => [tag]

@[reducible] def json (table : List (String × J)) : Json J where
  text s := table.lookup s
  string := ⟨.string, fun | .string s => s | _ => none⟩
  integer := ⟨.integer, fun | .integer i => i | _ => none⟩
  array := ⟨.array, fun | .array l => l | _ => none⟩
  members := ⟨.object, fun | .object m => m | _ => none⟩

instance : Json J := json []

def table : List Value → Option (List (String × J))
  | [] => some []
  | .bytes t :: .bytes v :: rest => do ((← utf8.read t, ← J.read v) :: ·) <$> table rest
  | _ => none

def Refusal.number : Refusal → Int
  | .malformed => 1 | .notObject => 2 | .duplicate => 3 | .notUnderstood => 4
  | .noKey => 5 | .invalid => 6 | .tooLong => 7 | .noRandomness => 8

/-- The operation, and the one that says why it refuses. -/
def refusing (name : String) (f : List Value → Option (Result (List Value))) : List Op :=
  let op (why : Refusal → List Value) (a : List Value) := (f a).map fun | .ok v => v | .error r => .fail :: why r
  [(name, op fun _ => []), (name ++ "-why", op fun r => [.int (Refusal.number r)])]

/-- Both directions of a format. -/
def format {R α : Type} (name : String) (f : Format R α) (R' : Format Value R) (α' : Format (List Value) α) : List Op := [
  (name ++ "-write", fun a => do some [R'.write (f.write (← α'.read a))]),
  (name ++ "-read", fun
    | [r] => do some ((f.read (← R'.read r)).elim [.fail] α'.write)
    | _ => none)]

def bytes : Format Value Bytes := ⟨.bytes, fun | .bytes x => x | _ => none⟩
def nat : Format Value Nat := ⟨fun n => .int n, fun | .int (.ofNat n) => n | _ => none⟩
def str : Format Value String := bytes ≫ utf8
def asc : Format Value Ascii := str ≫ ascii
def val : Format Value J := bytes ≫ ⟨J.write, J.read⟩
def mem : Format Value (Members J) := val ≫ Json.members
def obj : Format Value (Object J) := val ≫ object
def names : Format Value (List String) := val ≫ crit
def one {α : Type} (f : Format Value α) : Format (List Value) α := ⟨fun a => [f.write a], fun | [v] => f.read v | _ => none⟩

/-- An absent value is given as `-1`. -/
def maybe {α : Type} (f : Format Value α) : Format Value (Option α) :=
  ⟨fun a => a.elim (.int (-1)) f.write, fun v => if v == .int (-1) then some none else some <$> f.read v⟩

/-- The first key whose "kid" does not contradict the header. -/
def select (keys : Value) : Option (Object J → Result Rfc8037Second.Key) := do
  let keys ← (val ≫ Json.array ≫ Json.members.each).read keys
  let kid := (optional (V := J) "kid" Json.string).read
  return fun h => require .noKey do
    Rfc8037Second.Key.members.read (← keys.find? fun k => kid k = some none ∨ kid h.val = some none ∨ kid k = kid h.val)

/-- The octets that are drawn, and the number. -/
def coins (X : Bytes) (k : Nat) : Coins where
  octets n := vector? n X
  nonzero n := ⟨(vector? n X).filter (0x00 ∉ ·), by simp [Option.filter_eq_some_iff]⟩
  scalars c _ := ((Format.only _).read k).getD ⟨1, by cases c <;> decide +kernel⟩

def support (strict extensions : Value) : Option (Support J) := do
  let extensions ← names.read extensions
  return ⟨fun _ n => n ∈ extensions, strict == .int 1⟩

/-- No list of acceptable algorithms leaves the defaults. -/
def validator (keys acceptable : Value) : Option (Validator J) := do
  let key ← select keys
  match ← (maybe names).read acceptable with
  | none => return Rfc8037Second.validator .multiplied key
  | some l => return Rfc8037Second.validator .multiplied key ("EdDSA" ∈ l) (Signature.named.write · ∈ l)

def signers : Nat → List Value → Option (List (Headers J × Signer J) × List Value)
  | 0, rest => some ([], rest)
  | n + 1, P :: U :: keys :: .bytes X :: k :: rest => do
    let (others, rest) ← signers n rest
    let signer := Rfc8037Second.signer (coins X (← nat.read k)) ((← select keys) .empty)
    return ((⟨← (maybe str).read P, ← obj.read U⟩, signer) :: others, rest)
  | _, _ => none

def outcome {α : Type} : Result α → Value
  | .ok _ => .int 0
  | .error r => .int (Refusal.number r)

def ops : List Op :=
  format "utf8" utf8 bytes (one str) ++ format "ascii" (ascii ≫ ⟨id, some⟩) str (one ⟨fun s => .bytes (ASCII s), asc.read⟩) ++
  format "base64url" base64url asc (one bytes) ++ format "lenient" base64url.lenient asc (one bytes) ++
  format "base64" base64 asc (one bytes) ++ format "media-type" mediaType str (one str) ++
  format "x5c" x5c val (bytes.each ≫ .only _) ++ format "segments3" (segments 3) str (bytes.each ≫ .length 3) ++
  refusing "jose-header" (fun
    | P :: U :: strict :: extensions :: t => do
      let _ := json (← table t)
      let H : Headers J := ⟨← (maybe str).read P, ← obj.read U⟩
      some ((fun h => [obj.write h]) <$> H.accept (← support strict extensions))
    | _ => none) ++
  refusing "jws-create-compact" (fun
    | .bytes payload :: a => do
      let ([(⟨some P, _⟩, signer)], t) ← signers 1 a | none
      let _ := json (← table t)
      ExceptT.run ((fun s => [str.write s]) <$> createCompact P payload signer)
    | _ => none) ++
  refusing "jws-create-json" (fun
    | .bytes payload :: n :: a => do
      let (signers, t) ← signers (← nat.read n) a
      let _ := json (← table t)
      ExceptT.run ((fun j => val.write (general j) :: j.signatures.map fun s => val.write (flattened payload s)) <$>
        create payload signers)
    | _ => none) ++
  refusing "jws-validate-compact" (fun
    | s :: keys :: acceptable :: strict :: extensions :: t => do
      let _ := json (← table t)
      some ((fun p => [.bytes p]) <$>
        validateCompact (← support strict extensions) (← validator keys acceptable) (← str.read s))
    | _ => none) ++
  refusing "jws-validate-json" (fun
    | s :: keys :: acceptable :: strict :: extensions :: t => do
      let _ := json (← table t)
      some ((fun (p, o) => .bytes p :: o.map outcome) <$>
        validateJSON (← support strict extensions) (← validator keys acceptable) (← str.read s))
    | _ => none) ++ [
  ("signing-input", fun
    | [P, .bytes payload] => do some [.bytes (signingInput (← (maybe str).read P) payload)]
    | _ => none),
  ("string-or-uri", fun
    | [s, uri] => do
      let s ← str.read s
      have : Decidable (StringOrURI (fun _ => uri == .int 1) s) := by unfold StringOrURI; infer_instance
      some [.int (if StringOrURI (fun _ => uri == .int 1) s then 1 else 0)]
    | _ => none),
  ("registered", fun _ => some [names.write registered]),
  ("x5t", fun
    | [.bytes c] => if h : _ then some [asc.write (x5t c h), asc.write (x5t_S256 c h)] else none
    | _ => none),
  ("pad-characters", fun
    | [n] => do some [(padCharacters (← nat.read n)).elim .fail nat.write]
    | _ => none),
  ("detach", fun
    | [s] => do some [asc.write (detach (← asc.read s))]
    | _ => none),
  ("attach", fun
    | [.bytes p, s] => do some [asc.write (attach p (← asc.read s))]
    | _ => none),
  ("detach-json", fun
    | [m] => do some [mem.write (detachJSON (← mem.read m))]
    | _ => none),
  ("attach-json", fun
    | [.bytes p, m] => do some [mem.write (attachJSON p (← mem.read m))]
    | _ => none)]

end Run.Rfc7515Second
