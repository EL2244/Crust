import Run.Sp800108

/-! The auxiliary function or MAC is in the name of the operation. Counters and orders are given as in
Run/Sp800108.lean, and 0 in place of a salt stands for the default. -/
namespace Run.Sp80056c
open Standards Standards.Sp800108 Standards.Sp80056c Run.Modes Run.Sp800108

instance (v salt) : Decidable (KMAC.RecommendedSalt v salt) := by
  cases v <;> unfold KMAC.RecommendedSalt <;> infer_instance
instance {mode} (e : Expansion mode) (o x) : Decidable (e.PermittedFixedInfo o x) := by
  unfold Expansion.PermittedFixedInfo; infer_instance

/-- The options, from `max_H_inputBits` and their other parameters. The inner `none` is a refusal. -/
abbrev Choice := (L max : Nat) → List Value → Option (Option (Auxiliary L))

def some? {P : Prop} [Decidable P] {α : Type} (f : P → α) : Option (Option α) := some (guard fun h => some (f h))

def choices : List (String × Choice) :=
  hashes.map (fun (s, H) => (s, fun _ max => fun | [] => some? (Option1 H max ·) | _ => none)) ++
  hashes.map (fun (s, H) => ("HMAC-" ++ s, fun _ max => fun
    | [.int 0] => some? fun h => Option2 H max (h := h)
    | [.bytes salt] => some? fun h => Option2 H max salt (h := h)
    | [.bytes salt, .bytes default] => some? (Option2 H max salt default ·)
    | _ => none)) ++
  variants.map (fun (s, v) => (s, fun _ max => fun
    | [.int (.ofNat n), .int 0] => some? fun h : _ ∧ _ => Option3 v n max (h := h.1) (allowed := h.2)
    | [.int (.ofNat n), .bytes salt] => some? fun h : _ ∧ _ => Option3 v n max salt (h := h.1) (allowed := h.2)
    | [.int (.ofNat n), .bytes salt, .bytes default] => some? fun h : _ ∧ _ => Option3 v n max salt default h.1 h.2
    | _ => none))

structure Salted where
  E : Extraction
  salt : Bytes → Option E.Salt

def extractions : List (String × Salted) :=
  hashes.map (fun (s, H) => ("HMAC-" ++ s, ⟨.HMAC H, fun x => if h : _ then some ⟨x, h⟩ else none⟩)) ++ [
  ("CMAC-AES128", ⟨AES_128_CMAC (2 ^ 64), vector? _⟩), ("CMAC-AES192", ⟨AES_192_CMAC (2 ^ 64), vector? _⟩),
  ("CMAC-AES256", ⟨AES_256_CMAC (2 ^ 64), vector? _⟩), ("CMAC-AES128-max200", ⟨AES_128_CMAC 200, vector? _⟩)]

def modes : List (String × (Option Counter → Option Mode)) :=
  [("counter", (.counter <$> ·)), ("feedback", (some <| .feedback ·)), ("pipeline", (some <| .doublePipeline ·))]

def iv : (mode : Mode) → Bits → mode.IV
  | .feedback _, IV => IV
  | .counter _, _ | .doublePipeline _, _ => ()

/-- `Label Context L₂ L IV` for each expansion. -/
def expansions (mode : Mode) : List Value → Option (List (Expansion mode))
  | [] => some []
  | Label :: Context :: L₂ :: .int (.ofNat L) :: IV :: rest => do
    if h : _ then some (⟨L, iv mode (← bits IV), ⟨← bits Label, ← bits Context, ← bits L₂⟩, h⟩ :: (← expansions mode rest))
    else none
  | _ => none

def values {mode : Mode} : (es : List (Expansion mode)) → Outputs es → List Value
  | [], _ => []
  | _ :: es, (x, rest) => Fips180.output x :: values es rest

/-- `name-MODE-MAC r order salt Z T` and the expansions. -/
def twoStep (name : String) (f : (E : Extraction) → Order → (mode : Mode) → Bytes → List (Expansion mode) →
    Option E.Salt → Option (List Value)) : List Op :=
  modes.flatMap fun (m, mode) => extractions.map fun (s, X) => (name ++ "-" ++ m ++ "-" ++ s, fun
    | .int r :: o :: salt :: .bytes Z :: .bytes T :: rest => some <| Option.getD (dflt := [.fail]) do
      let mode ← mode (← counter r)
      let salt ← match salt with | .bytes x => some <$> X.salt x | _ => some none
      f X.E (← order o) mode (hybrid Z T) (← expansions mode rest) salt
    | _ => none)

/-- `name-verify n`: whether the operation gives the first `n` arguments on the others. -/
def verify : Op → Op
  | (name, f) => (name ++ "-verify", fun
    | .int (.ofNat n) :: args => do some [.bits [(← f (args.drop n)) == args.take n]]
    | _ => none)

def derivations : List Op :=
  choices.map (fun (s, choice) => ("OneStep-" ++ s, fun
    | .bytes Z :: FixedInfo :: .int (.ofNat L) :: .int (.ofNat max) :: rest => do
      let (A, FixedInfo) := (← choice L max rest, ← bits FixedInfo)
      some [result do OneStep.KDM (← A) Z FixedInfo]
    | _ => none)) ++
  -- The first `L` bits of `H(x)`.
  choices.map (fun (s, choice) => ("H-" ++ s, fun
    | x :: .int (.ofNat L) :: .int (.ofNat max) :: rest => do
      let (A, x) := (← choice L max rest, ← bits x)
      some [(A.bind fun A => guard fun h => some (Fips180.output ((A.H x h).toList.take L))).getD .fail]
    | _ => none)) ++
  twoStep "TwoStep" (fun E o _ Z es salt => match es, salt with
    | [e], some salt => some [result (TwoStep.KDM E o Z e salt)]
    | [e], none => some [result (TwoStep.KDM E o Z e)]
    | _, _ => none) ++
  twoStep "Multiple" (fun E o _ Z es salt => values es <$> match salt with
    | some salt => guard (Multiple.KDM E o Z es salt ·)
    | none => guard fun h => Multiple.KDM E o Z es (_h := h))

def row (name : String) (H : ApprovedHash) : Op :=
  ("row-" ++ name, fun _ => some [.int H.B, .int H.L, H.limit.elim .fail (.int ·)])

def supports (name : String) (f : Nat → Bool) : Op :=
  ("supports-" ++ name, fun | [.int (.ofNat n)] => some [.bits [f n]] | _ => none)

/-- `order w` and an expansion, with `L` encoded in `w` bits. -/
def fixedInfo : Op := ("FixedInfo", fun
  | o :: .int (.ofNat w) :: rest => do
    let [e] ← expansions (.doublePipeline none) rest | none
    some [.bits [e.PermittedFixedInfo (← order o) fun L => bitsMsb (BitVec.ofNat w L)]]
  | _ => none)

def ops : List Op :=
  derivations ++ derivations.map verify ++ hashes.map (fun (s, H) => row s H) ++
  hashes.map (fun (s, H) => supports s H.supports) ++ variants.map (fun (s, v) => supports s (KMAC.supports v)) ++
  variants.map (fun (s, v) => ("salt-" ++ s, fun
    | [.bytes salt] => some [.bits [KMAC.RecommendedSalt v salt]]
    | _ => none)) ++
  variants.map (fun (s, v) => ("regrouped-" ++ s, fun
    | [K, X, .int (.ofNat L), S] => do
      let (K, X, S) := (regroup (← bits K), ← bits X, regroup (← bits S))
      some [result (guard fun h => some (regrouped (v.KMAC K · L S h) X))]
    | _ => none)) ++
  [fixedInfo, supports "CMAC" CMAC.supports, ("regroup", fun | [.bits X] => some [.bits (regroup X)] | _ => none)]

end Run.Sp80056c
