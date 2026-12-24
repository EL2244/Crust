import Foundations.Prob.Shared
import LearningDnf.Background.Basic

/-! # Indistinguishability at a level

Every step of the proof costs a factor of the form 2^k in size or in advantage, so it is enough to keep track of one
number. -/

noncomputable section
namespace LearningDnf.ManyKeys
open Pke Finset

variable {α β γ Ω Ω' Ξ : Type} [Bits α] [Bits β] [Bits γ] {L L' k : ℕ} {μ ν π : Law α}

/-- Circuits of size 2^L tell μ from ν with advantage at most 2^-L. -/
abbrev Alike (L : ℕ) (μ ν : Law α) : Prop := μ ≈[2 ^ L, 1 / 2 ^ L] ν

theorem Alike.of_eq (h : μ = ν) : Alike L μ ν := (Indist.of_eq h).mono le_rfl (by positivity)

/-- A hybrid argument of at most 2^k steps costs k levels. -/
theorem Alike.of_hybrid {n : ℕ} (h : μ ≈[2 ^ L', n * (1 / 2 ^ L')] ν) (few : n ≤ 2 ^ k) (le : L + k ≤ L') : Alike L μ ν := by
  refine h.mono (Nat.pow_le_pow_right two_pos (by omega)) ?_
  have : n * 2 ^ L ≤ 2 ^ L' :=
    (Nat.mul_le_mul_right _ few).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega))
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast this

theorem Alike.lower (h : Alike L' μ ν) (le : L ≤ L') : Alike L μ ν :=
  .of_hybrid (L' := L') (n := 1) (k := 0) (Indist.mono h le_rfl (by simp)) le_rfl le

theorem Alike.join (h : Alike (L + 1) μ ν) (h' : Alike (L + 1) ν π) : Alike L μ π :=
  .of_hybrid (n := 2) (k := 1) ((Indist.trans h h').mono le_rfl (le_of_eq (by push_cast; ring))) le_rfl le_rfl

/-- A map may be applied if each of its output bits has a small circuit. The length of the output does not matter. -/
theorem Alike.process (h : Alike L' μ ν) {f : α → β} (hf : LocalCirc f (2 ^ k)) (le : L + k + 2 ≤ L') :
    Alike L (μ.map f) (ν.map f) := by
  refine (Indist.map_local (Alike.lower h le) hf (s' := 2 ^ L) ?_).mono le_rfl ?_
  · rw [pow_add, pow_add]
    nlinarith [Nat.two_pow_pos L, Nat.two_pow_pos k]
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] [Finite Ξ] [Nonempty Ξ] [Finite β] [Nonempty β]

/-- Y is pseudorandom at level L, given X. -/
abbrev RandomGiven (L : ℕ) (X : Ω → α) (Y : Ω → β) : Prop :=
  Alike L (law fun ω => (X ω, Y ω)) (law fun p : Ω × β => (X p.1, p.2))

variable {X : Ω → α} {Y : Ω → β}

/-- The property passes to every indistinguishable pair. -/
theorem RandomGiven.transfer {X' : Ω' → α} {Y' : Ω' → β} (h : RandomGiven (L + 2) X Y)
    (near : Alike (L + 2) (law fun ω => (X ω, Y ω)) (law fun ω => (X' ω, Y' ω))) : RandomGiven L X' Y' := by
  have ideal : Alike (L + 2) (law fun p : Ω × β => (X p.1, p.2)) (law fun p : Ω' × β => (X' p.1, p.2)) :=
    Indist.law_prod' fun v => Indist.map_proj near (f := fun p => (p.1, v)) (by fun_prop)
  exact Alike.join (Alike.join (Indist.symm near) h) (Alike.lower ideal (by omega))

/-- Pseudorandom bits are a one-time pad. -/
theorem RandomGiven.hides [AddCommGroup β] [LinearBits β] (h : RandomGiven (L + 1) X Y) (m : β) :
    Alike L (law fun ω => (X ω, Y ω + m)) (law fun ω => (X ω, Y ω)) := by
  have shifted : Alike (L + 1) (law fun ω => (X ω, Y ω + m)) (law fun p : Ω × β => (X p.1, p.2 + m)) :=
    Indist.map_shift h (f := fun p => (p.1, p.2 + m)) (by fun_prop)
  have same := law_comp_snd (e := fun (_ : Ω) (v : β) => v + m) (fun _ => law_add_right m) fun p => (X p.1, p.2)
  exact Alike.join (same ▸ shifted) (Indist.symm h)

/-- **A key that is independent of the public data can be drawn many times.** -/
theorem RandomGiven.many_keys {Key R : Type} [Finite Key] [Nonempty Key] [Fintype R] {Φ : Key → α → β}
    (h : RandomGiven L' (fun p : Key × Ω => X p.2) fun p => Φ p.1 (X p.2)) (circuit : ∀ σ, LocalCirc (Φ σ) (2 ^ k))
    (few : Fintype.card R ≤ 2 ^ k) (le : L + 2 * k + 2 ≤ L') :
    Pseudorandom (2 ^ L) (1 / 2 ^ L) fun (p : Ω × (R → Key)) r => Φ (p.2 r) (X p.1) := by
  have one : Alike (L + k + k + 2) (law fun p : Ω × Key => (X p.1, Φ p.2 (X p.1))) (law fun p : Ω × β => (X p.1, p.2)) := by
    have := Alike.lower (L := L + k + k + 2) h (by omega)
    rw [← law_equiv (Equiv.prodComm Key Ω), ← law_snd (Ξ := Key) fun p : Ω × β => (X p.1, p.2),
      ← law_equiv (Equiv.prodAssoc Key Ω β)]
    exact this
  have all := Indist.sharedKey (ι := R) (key := X) (X := fun _ x σ => Φ σ x) (Y := fun _ _ v => v) (s' := 2 ^ (L + k))
    (fun _ => one) (fun _ => circuit) (fun _ v => (IsProj.const v).localCirc)
    (by rw [pow_add _ _ 2, pow_add _ (L + k)]; nlinarith [Nat.two_pow_pos (L + k), Nat.two_pow_pos k])
  have outputs := all.map_proj (f := Prod.snd) (by fun_prop)
  rw [law_map, law_map, law_snd (Ξ := Ω) fun v : R → β => v] at outputs
  refine Alike.of_hybrid (L' := L + k) (outputs.mono le_rfl (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))) few le_rfl
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))

end LearningDnf.ManyKeys
