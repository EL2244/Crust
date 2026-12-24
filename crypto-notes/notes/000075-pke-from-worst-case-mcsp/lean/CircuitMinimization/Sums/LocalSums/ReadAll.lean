import CircuitMinimization.Sums.LocalSums.Planted

/-! # The local sum that reads every bit

There is one hidden bit, the sum. Its selected label is shared additively among the words, one for each of the bits. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace CircuitMinimization.Sums.LocalSum
open Pke Finset
open Pke.Kdm (Str)
open CircuitMinimization.Sums.Garbling

/-- The bounds may be increased. -/
def loosen {C : Cipher} {D : Type} [Fintype D] {cost n b w cost' n' b' w' : ℕ} (S : LocalSum C D cost n b w) (hc : cost ≤ cost')
    (hn : n ≤ n') (hb : b ≤ b') (hw : w ≤ w') : LocalSum C D cost' n' b' w' :=
  { S with
    planted := fun β => (S.planted β).weaken hc, few_tables := S.few_tables.trans hn, short_addresses := S.short_addresses.trans hb,
    short_words := S.short_words.trans hw, short := S.short.trans hc, few_bits := S.few_bits.trans hc,
    address_circuit := S.address_circuit.mono hc, circuit := S.circuit.mono hc }

def readAll (C : Cipher) (D : Type) [Fintype D] : LocalSum C D (Fintype.card D * C.lam + C.lam) (Fintype.card D) 0 C.lam where
  X := Unit
  Q := D
  Pub := .of C.Key
  Address := .of (V 0)
  Word := .of C.Key
  Ω := .of ((Unit → F2 → C.Key) × (D → C.Key))
  pub ω := ω.1 () 0 + ∑ j, ω.2 j
  index _ j _ := j
  word ω j _ b := when b (ω.1 () 0 + ω.1 () 1) + ω.2 j
  labels ω := ω.1
  out := ()
  address _ _ := (0 : V 0)
  dec (p : C.Key × (Unit → F2) × (D → C.Key)) _ := p.1 + ∑ j, p.2.2 j
  planted β := by
    refine IsPlanted.of_simulator (O := C.Key × (D → V 0 → C.Key))
      (real := fun Y (R : D → C.Key) => (Y () 0 + ∑ j, R j, fun j _ => when (β j) (Y () 0 + Y () 1) + R j))
      (fun _ _ => ∑ j, β j) (fun (R : D → C.Key) Λ => (Λ () + ∑ j, R j, fun j _ => R j)) (fun _ => rfl)
      (fun R Λ => funext fun _ => LinearBits.add_add_cancel_right (Λ ()) (∑ j, R j)) fun Y => .of_eq ?_
    refine Garbling.translate (fun j => when (β j) (Y () 0 + Y () 1)) fun R => Prod.ext ?_ rfl
    show Y () 0 + ∑ j, R j = Y () (∑ j, β j) + ∑ j, (when (β j) (Y () 0 + Y () 1) + R j)
    rw [sum_add_distrib, ← when_sum, apply_eq (Y ()) (∑ j, β j), add_assoc, LinearBits.add_add_cancel_left]
  few_tables := le_rfl
  short_addresses := show len (V 0) ≤ 0 by simp
  short_words := show len C.Key ≤ _ by simp
  short := show len C.Key ≤ _ by count_bits; omega
  few_bits := by have := C.long_keys; count_bits; omega
  address_circuit := (IsProj.const _).hasCirc
  circuit := by
    refine (HasCirc.pi_const fun _ : Unit => (wires fun p : C.Key × (Unit → F2) × (D → C.Key) => p.1).add
      (HasCirc.sum univ fun (j : D) _ => wires fun p : C.Key × (Unit → F2) × (D → C.Key) => p.2.2 j)).mono ?_
    count_bits
    exact le_rfl

end CircuitMinimization.Sums.LocalSum
