import ManyRounds.Cipher.Rounds

/-! # Normalizing the S-boxes

Add any constant to the outputs of the S-boxes of each round, and subtract its image under the linear layer from the
inputs of the next. Only the last constant is visible in the ciphertext. Every key arises in this way exactly once from
a key whose S-boxes fix 0. -/

noncomputable section
namespace ManyRounds
open Pke Finset Function Classical

variable {D u R : ℕ} {C : Design D u}

/-- A network can be evaluated by listing its states. -/
theorem network_eq {K Place : Type} [Field K] {linear : ℕ → (Place → Word K) → Place → Word K}
    {key : Fin (R + 1) → Place → Equiv.Perm (Word K)} (x : ℕ → Place → Word K)
    (step : ∀ j : Fin R, x (j + 1) = linear j fun p => key j.castSucc p (x j p)) :
    network (R + 1) linear key (x 0) = fun p => key (Fin.last R) p (x R p) := by
  have run : ∀ n (f : (Place → Word K) → Fin n → Place → Word K), (∀ j : Fin n, f (x j) j = x (j + 1)) →
      Fin.foldl n f (x 0) = x n := by
    intro n
    induction n with
    | zero => exact fun _ _ => Fin.foldl_zero ..
    | succ n ih => exact fun f h => by rw [Fin.foldl_succ_last, ih _ fun j => h j.castSucc]; exact h (Fin.last n)
  rw [network, Fin.foldl_succ_last, run R _ fun j => by simp [step j]]
  simp

namespace Design

/-- The constant at the input of round j, if the constants w are added to the outputs. -/
def offset (C : Design D u) (w : Fin (R + 1) → State D C.K) : ℕ → State D C.K
  | 0 => 0
  | j + 1 => if h : j < R + 1 then C.mix j (w ⟨j, h⟩) else 0

def withConstants (C : Design D u) (ω : C.Key R × (Fin (R + 1) → State D C.K)) (j : Fin (R + 1)) (β : Cell D) :
    Equiv.Perm (Word C.K) :=
  (Equiv.subRight (C.offset ω.2 j β)).trans ((ω.1 j β).1.trans (Equiv.addRight (ω.2 j β)))

theorem withConstants_apply (ω : C.Key R × (Fin (R + 1) → State D C.K)) (j : Fin (R + 1)) (β : Cell D) (σ : Word C.K) :
    C.withConstants ω j β (σ + C.offset ω.2 j β) = (ω.1 j β).1 σ + ω.2 j β := by
  simp [withConstants]

theorem cipher_withConstants (key : C.Key R) (w : Fin (R + 1) → State D C.K) (p : State D C.K) :
    C.cipher (R + 1) (C.withConstants (key, w)) p = key.encrypt p + w (Fin.last R) := by
  have boxes (j : Fin (R + 1)) : (fun β => C.withConstants (key, w) j β ((key.state j p + C.offset w j) β)) =
      substitute (key.layer j) (key.state j p) + w j := by
    funext β
    rw [Key.layer, dite_eq_left j.2]
    exact withConstants_apply (key, w) j β _
  have := network_eq (linear := C.mix) (key := C.withConstants (key, w)) (fun j => key.state j p + C.offset w j) fun j => by
    rw [show (j : ℕ) = j.castSucc from rfl, boxes, mix_add, offset, dite_eq_left j.castSucc.2]
    rfl
  rw [show key.state 0 p + C.offset w 0 = p from add_zero p] at this
  exact this.trans (boxes (Fin.last R))

theorem withConstants_injective : Injective (C.withConstants (R := R)) := by
  rintro ⟨key, w⟩ ⟨key', w'⟩ h
  have at_offset {j : Fin (R + 1)} (same : C.offset w j = C.offset w' j) (β : Cell D) (σ : Word C.K) :
      (key j β).1 σ + w j β = (key' j β).1 σ + w' j β := by
    rw [← withConstants_apply (key, w), ← withConstants_apply (key', w'), h, same]
  have offsets (j : ℕ) : C.offset w j = C.offset w' j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [offset]
      split
      · next lt => exact congrArg _ (funext fun β => by simpa using at_offset (j := ⟨j, lt⟩) ih β 0)
      · rfl
  obtain rfl : w = w' := funext fun j => funext fun β => by simpa using at_offset (offsets j) β 0
  exact Prod.ext (funext fun j => funext fun β => Subtype.ext (Equiv.ext fun σ =>
    add_right_cancel (at_offset (offsets j) β σ))) rfl

theorem withConstants_surjective : Surjective (C.withConstants (R := R)) := by
  intro S
  -- The offsets are the states of the plaintext 0.
  let o (j : ℕ) : State D C.K := j.rec 0 fun j x => if h : j < R + 1 then C.mix j fun β => S ⟨j, h⟩ β (x β) else 0
  let w (j : Fin (R + 1)) : State D C.K := fun β => S j β (o j β)
  have offsets (j : ℕ) : C.offset w j = o j := by cases j <;> rfl
  refine ⟨(fun j β => ⟨(Equiv.addRight (o j β)).trans ((S j β).trans (Equiv.subRight (w j β))), ?_⟩, w),
    funext fun j => funext fun β => Equiv.ext fun σ => ?_⟩
  · show S j β (0 + o j β) - S j β (o j β) = 0
    rw [zero_add, sub_self]
  · show S j β (σ - C.offset w j β + o j β) - w j β + w j β = _
    rw [offsets, sub_add_cancel, sub_add_cancel]

/-- The cipher with a uniform key is distributed like the cipher whose S-boxes fix 0, plus a uniform constant. -/
theorem law_cipher (C : Design D u) (R : ℕ) :
    law (C.cipher (R + 1)) = law fun (ω : C.Key R × State D C.K) p => ω.1.encrypt p + ω.2 := by
  rw [← law_comp (law_bijective ⟨withConstants_injective, withConstants_surjective⟩) (C.cipher (R + 1)),
    ← law_comp_snd (e := fun (_ : C.Key R) (w : Fin (R + 1) → State D C.K) => w (Fin.last R))
      (fun _ => law_apply (K := fun _ => State D C.K) _) fun (ω : C.Key R × State D C.K) p => ω.1.encrypt p + ω.2]
  exact law_congr fun ω => funext (cipher_withConstants ω.1 ω.2)

end Design

end ManyRounds
