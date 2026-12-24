import Run.Modes
import Standards.Sp80038cSecond

/-! The lengths `t`, `q` and `n` come first. Lengths that A.1 excludes give `fail`, and so does an input that
a precondition excludes. Strings may be given as bits or as bytes, and a result has the form of the nonce. -/
namespace Run.Sp80038cSecond
open Standards Standards.Sp80038cSecond Run.Modes

instance (t q n : Nat) : Decidable (A.Lengths t q n) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _) ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

/-- An operation on the lengths of Appendix A and further arguments. -/
def withLengths (f : (t q n : Nat) → [A.Lengths t q n] → List Value → Option (List Value)) :
    List Value → Option (List Value)
  | .int (.ofNat t) :: .int (.ofNat q) :: .int (.ofNat n) :: rest =>
    if _ : A.Lengths t q n then f t q n rest else some [.fail]
  | _ => none

def blocks (x : List Block) : Option Value := like (.bytes []) (x.flatMap (·.toList))

/-- Functions for strings of any bit length, with one block for each bit of `N`, `A` and `P` after a block of
zeros. A payload that begins with 1 is not valid. -/
def bitwise (Tlen : Nat) (h : 32 ≤ Tlen ∧ Tlen ≤ 128) : Functions Tlen where
  validTlen := h
  validN N := N.length < 4
  validA A := A.length < 4
  validP P := P.head? != some true
  format N A P _ := ⟨(N ++ A ++ P).length, first _ (zeros 128 :: (N ++ A ++ P).map (.replicate 128)) (by simp)⟩
  counters _ m := some (.ofFn fun i : Fin (m + 1) => bitsMsb (.ofNat 128 (i + 1)))
  enough _ _ _ _ := rfl

def encrypt {Tlen : Nat} (F : Functions Tlen) : List Value → Option (List Value)
  | [.bytes k, nonce, P, A] => do
    let (N, P, A) := (← bits nonce, ← bits P, ← bits A)
    let P ← vector? P.length P
    if h : _ then some [← like nonce (generationEncryption (← aes k) F N P A h)] else some [.fail]
  | _ => none

def decrypt {Tlen : Nat} (F : Functions Tlen) : List Value → Option (List Value)
  | [.bytes k, nonce, A, C] => do
    let C ← bits C
    match decryptionVerification (← aes k) F (← bits nonce) (← bits A) (← vector? C.length C) with
    | some P => some [← like nonce P]
    | none => some [.fail]
  | _ => none

def ops : List Op := [
  ("ccm-lengths", withLengths fun _ _ _ _ _ => some []),
  ("ccm-valid", fun
    | [.int (.ofNat q), .int (.ofNat n), X] => do
      let X ← bits X
      some [.bits [A.ValidN n X, A.ValidA X, A.ValidP q X], .int (A.octets X)]
    | _ => none),
  ("ccm-B0", withLengths fun t q n _ => fun
    | [N, .int (.ofNat a), .int (.ofNat p)] => do
      let N ← bits N
      if h : _ then some [.bits (A.flagsB₀ t q n a), ← blocks [A.B₀ t q n N a p h]] else some [.fail]
    | _ => none),
  ("ccm-encode", fun
    | [.int (.ofNat a)] => do if h : _ then some [← like (.bytes []) (A.encode a h)] else some [.fail]
    | _ => none),
  ("ccm-partition", fun | [X] => do some [← blocks (A.partition (← bits X))] | _ => none),
  ("ccm-format", withLengths fun t q n _ => fun
    | [N, A, P] => do
      let (N, A, P) := (← bits N, ← bits A, ← bits P)
      if h : _ then let B := Sp80038cSecond.A.format t q n N A P h; some [.int B.r, ← blocks B.B] else some [.fail]
    | _ => none),
  ("ccm-Ctr", withLengths fun t q n _ => fun
    | [N, .int (.ofNat i)] => do
      let N ← bits N
      if h : _ then some [.bits (A.flagsCtr t q n), ← blocks [A.Ctr t q n N i h]] else some [.fail]
    | _ => none),
  -- The last of the blocks.
  ("ccm-counters", withLengths fun t q n _ => fun
    | [N, .int (.ofNat m)] => do
      match A.counters t q n (← bits N) m with
      | some Ctr => some [← blocks [Ctr[m]]]
      | none => some [.fail]
    | _ => none),
  ("CCM-encrypt", withLengths fun t q n _ => encrypt (A.functions t q n)),
  ("CCM-decrypt", withLengths fun t q n _ => decrypt (A.functions t q n)),
  ("bitwise-encrypt", fun
    | .int (.ofNat Tlen) :: rest => if h : _ then encrypt (bitwise Tlen h) rest else some [.fail]
    | _ => none),
  ("bitwise-decrypt", fun
    | .int (.ofNat Tlen) :: rest => if h : _ then decrypt (bitwise Tlen h) rest else some [.fail]
    | _ => none)]

end Run.Sp80038cSecond
