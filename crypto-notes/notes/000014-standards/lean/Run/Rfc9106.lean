import Run.Value
import Standards.Rfc9106.Fast

/-! The inputs are given in the order of 3.1. K and X may be left out together with v. -/
namespace Run.Rfc9106
open Standards Standards.Rfc9106

def fin? (n : Nat) (i : Int) : Option (Fin n) := if h : 0 ≤ i ∧ i.toNat < n then some ⟨i.toNat, h.2⟩ else none

/-- An operation on the inputs and further arguments, which fails if an input is out of range. -/
def onInputs (name : String) (f : [Inputs] → List Value → Option (List Value)) : Op :=
  (name, fun
    | .bytes P :: .bytes S :: .int (.ofNat p) :: .int (.ofNat T) :: .int (.ofNat m) :: .int (.ofNat t) ::
        .bytes [v] :: .bytes K :: .bytes X :: .int y :: rest => do
      let some y := fin? 3 y | some [.fail]
      if range : _ then @f {P, S, p, T, m, t, v, K, X, y, range} rest else some [.fail]
    | .bytes P :: .bytes S :: .int (.ofNat p) :: .int (.ofNat T) :: .int (.ofNat m) :: .int (.ofNat t) ::
        .int y :: rest => do
      let some y := fin? 3 y | some [.fail]
      if range : _ then @f {P, S, p, T, m, t, y, range} rest else some [.fail]
    | _ => none)

/-- An operation on inputs of which only the numbers matter. -/
def onNumbers (name : String) (f : [Inputs] → List Value → Option (List Value)) : Op :=
  (name, fun
    | p :: m :: t :: y :: rest => (onInputs name f).2 (.bytes [] :: .bytes [] :: p :: .int 4 :: m :: t :: y :: rest)
    | _ => none)

def ints (x : List Nat) : List Value := x.map fun n : Nat => .int n

def registers? (n : Nat) (x : Bytes) : Option (Vector Register n) :=
  vector? n ((List.finRange _).map fun i => .ofNat _ (natOfBytesLE (block 16 x i)))

/-- A recommended option: its parameters, or its tag. -/
def recommended (name : String) (option : (P : Bytes) → Vector Byte 16 → (K X : Bytes) →
    P.length < 2 ^ 32 ∧ K.length < 2 ^ 32 ∧ X.length < 2 ^ 32 → Inputs) : Op :=
  (name, fun
    | [.bytes P, .bytes S, .bytes K, .bytes X, .bits [run]] => do
      let S ← vector? _ S
      if h : _ then
        let I := option P S K X h
        some (if run then [.bytes (Argon2 I)] else
          [.bytes I.P, .bytes I.S, .int I.p, .int I.T, .int I.m, .int I.t, .bytes [I.v], .bytes I.K, .bytes I.X, .int I.y])
      else some [.fail]
    | _ => none)

instance (x) : Decidable (PermittedTypes x) := by unfold PermittedTypes; infer_instance
instance (S) : Decidable (RecommendedSalt S) := by unfold RecommendedSalt; infer_instance
instance (m t) : Decidable (PermittedPasses m t) := by unfold PermittedPasses; infer_instance
instance (x) : Decidable (RecommendedSalts x) := by unfold RecommendedSalts; infer_instance
instance (a b n I) : Decidable (RecommendedChoice a b n I) := by unfold RecommendedChoice; infer_instance

def ops : List Op := [
  ("PermittedTypes", fun types => do
    some [.bits [PermittedTypes (← types.mapM fun | .int y => fin? 3 y | _ => none)]]),
  ("suggestedSettings", fun | [] => some (ints (suggestedSettings.flatMap fun (y, p, m) => [y, p, m])) | _ => none),
  ("timeBoundedPasses", fun | [.int y] => do some (ints [timeBoundedPasses (← fin? 3 y)]) | _ => none),
  ("PermittedPasses", fun | [.int (.ofNat m), .int (.ofNat t)] => some [.bits [PermittedPasses m t]] | _ => none),
  ("RecommendedSalt", fun | [.bytes S] => some [.bits [RecommendedSalt S]] | _ => none),
  ("RecommendedSalts", fun salts => do
    some [.bits [RecommendedSalts (← salts.mapM fun | .bytes S => some S | _ => none)]]),
  recommended "first" @firstRecommended, recommended "second" @secondRecommended,
  recommended "default" (@defaultSetting false), recommended "default-constrained" (@defaultSetting true),
  ("trunc", fun | [.int (.ofNat a)] => some [.int (trunc (.ofNat _ a)).toNat] | _ => none),
  ("extract", fun
    | [.bytes a, .int (.ofNat i)] => if h : _ then some [.bytes (extract a i h)] else some [.fail]
    | _ => none),
  ("LE32", fun | [.int (.ofNat a)] => if h : _ then some [.bytes (LE32 a h)] else some [.fail] | _ => none),
  ("LE64", fun | [.int (.ofNat a)] => if h : _ then some [.bytes (LE64 a h)] else some [.fail] | _ => none),
  ("int32", fun | [.bytes s] => do some [.int (int32 (← vector? _ s))] | _ => none),
  ("int64", fun | [.bytes s] => do some [.int (int64 (← vector? _ s))] | _ => none),
  ("ZERO", fun | [.int (.ofNat P)] => some [.bytes (ZERO P)] | _ => none),
  ("types", fun | [] => some (ints ([Argon2d, Argon2i, Argon2id].map (Fin.val (n := 3)))) | _ => none),
  ("H", fun | [.int (.ofNat x), .bytes A] => if h : _ then some [.bytes (H x A h)] else some [.fail] | _ => none),
  ("H'", fun | [.int (.ofNat T), .bytes A] => if h : _ then some [.bytes (H' T A h)] else some [.fail] | _ => none),
  ("GB", fun
    | [.int (.ofNat a), .int (.ofNat b), .int (.ofNat c), .int (.ofNat d)] =>
      let (a, b, c, d) := GB (.ofNat _ a) (.ofNat _ b) (.ofNat _ c) (.ofNat _ d)
      some (ints [a.toNat, b.toNat, c.toNat, d.toNat])
    | _ => none),
  ("P", fun
    | [.bytes S] => do some [.bytes ((P (← registers? 8 S)).toList.flatMap fun x => bytesLE (n := 16) x)]
    | _ => none),
  ("G", fun | [.bytes X, .bytes Y] => do some [.bytes (G (← vector? _ X) (← vector? _ Y))] | _ => none),
  ("zz", fun
    | [.int (.ofNat n), .int (.ofNat J1)] => if h : _ then some [.int (zz n J1 h)] else some [.fail]
    | _ => none),
  onNumbers "sizes" fun | [] => some (ints [m', q, SL]) | _ => none,
  onNumbers "segment" fun | [.int sl] => do some (ints ((segment (← fin? _ sl)).map (·.val))) | _ => none,
  onNumbers "Z" fun
    | [.int r, .int l, .int sl] => do some [.bytes (Argon2i.Z (← fin? _ r) (← fin? _ l) (← fin? _ sl))]
    | _ => none,
  onNumbers "X" fun
    | [.int r, .int l, .int sl, .int k] => do
      let k ← fin? (q / SL) k
      some [.bytes (Argon2i.X (← fin? _ r) (← fin? _ l) (← fin? _ sl))[k]]
    | _ => none,
  onNumbers "W" fun
    | [.int r, .int i, .int sl, .int k, .int l] => do
      some (ints ((W (← fin? _ r) (← fin? _ i) (← fin? _ sl) (← fin? _ k) (← fin? _ l)).map (·.val)))
    | _ => none,
  onNumbers "reference" fun
    | [.int r, .int i, .int sl, .int k, .int (.ofNat J1), .int (.ofNat J2)] => do
      let (r, i, sl, k) := (← fin? _ r, ← fin? _ i, ← fin? _ sl, ← fin? _ k)
      if h : _ then let (l, z) := reference r i sl k (J1, J2) h; some (ints [l, z]) else some [.fail]
    | _ => none,
  onInputs "H0" fun | [] => some [.bytes H0] | _ => none,
  -- After each pass, the first four words of the first block and the last four of the last.
  onInputs "passes" fun
    | [] =>
      let Bs := ((List.finRange t).scanl pass (start H0)).tail
      some (ints (Bs.flatMap fun B =>
        let words (X : Block) := (List.finRange _).map fun k => int64 (block 8 X.toList k)
        (words B[(0 : Fin p)][(0 : Fin q)]).take 4 ++ (words B[(-1 : Fin p)][(-1 : Fin q)]).drop 124))
    | _ => none,
  -- Block B[i][j] after pass r.
  onInputs "block" fun
    | [.int (.ofNat r), .int i, .int j] => do
      let (i, j) := (← fin? p i, ← fin? q j)
      some [.bytes (((List.finRange t).take (r + 1)).foldl pass (start H0))[i][j]]
    | _ => none,
  onInputs "Argon2" fun [I : Inputs] => fun | [] => some [.bytes (Argon2 I)] | _ => none,
  onInputs "RecommendedChoice" fun [I : Inputs] => fun
    | [.bits [sideChannels, constrained], .int (.ofNat needed)] =>
      some [.bits [RecommendedChoice sideChannels constrained needed I]]
    | _ => none,
  -- Whether the inputs are in range.
  onInputs "inputs" fun | [] => some [] | _ => none]

end Run.Rfc9106
