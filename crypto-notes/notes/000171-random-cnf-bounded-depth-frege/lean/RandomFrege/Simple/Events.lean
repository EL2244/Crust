import RandomFrege.Simple.Growth
import RandomFrege.Simple.Circuits
/-!
# Simple events (Definition 9.1)

Simple events are those in the quasipolynomial-size version of AC⁰. The closure properties are stated so that a proof
that an event is simple has the same shape as the definition of the event.
-/
namespace RandomFrege
open Finset
variable {κ : Constants} {ι ι' : Type*}

/-- The events are decided by circuits of constant depth and quasipolynomial size that read a constant number of bits of
each stack. -/
structure Simple (Φ : ι → SparseCNF κ) (E : ∀ i, Point (Φ i).Var → Prop) : Prop where
  decided : ∃ c, ∀ i, Decided c (2 ^ (Φ i).k ^ c) c (E i)

/-- The events are simple, uniformly in a parameter. -/
abbrev SimpleIn (Φ : ι → SparseCNF κ) {A : ι → Type} (E : ∀ i, A i → Point (Φ i).Var → Prop) : Prop :=
  Simple (fun p : Σ i, A i => Φ p.1) fun p x => E p.1 p.2 x

namespace Simple
variable {Φ : ι → SparseCNF κ} {E F : ∀ i, Point (Φ i).Var → Prop}

theorem of_decided {h d : ℕ} {s : ι → ℕ} (size : Quasipoly Φ s) (hE : ∀ i, Decided h (s i) d (E i)) : Simple Φ E :=
  let ⟨c, size⟩ := size
  ⟨c + h + d, fun i => (hE i).mono (by omega)
    ((size i).trans (Nat.pow_le_pow_right two_pos ((Φ i).pow_mono (by omega)))) (by omega)⟩

theorem reindex (h : Simple Φ E) (f : ι' → ι) : Simple (fun j => Φ (f j)) fun j x => E (f j) x :=
  ⟨h.decided.imp fun _ h j => h (f j)⟩

theorem congr (h : Simple Φ E) (same : ∀ i x, F i x ↔ E i x) : Simple Φ F :=
  (show F = E from funext fun i => funext fun x => propext (same i x)) ▸ h

protected theorem measurable (h : Simple Φ E) (i : ι) : Measurable (E i) := by
  obtain ⟨c, decided⟩ := h
  obtain ⟨f, -, spec⟩ := decided i
  rw [show E i = (f · = true) ∘ topBits c from funext fun x => propext (spec x)]
  exact Measurable.of_discrete.comp (by unfold topBits; fun_prop)

/-! ## Logic -/

theorem const {P : ι → Prop} : Simple Φ fun i _ => P i := of_decided (.const 0) fun i => .const (P i)

section
variable {A : ι → Type} {S : ∀ i, Finset (A i)} {P : ∀ i, A i → Point (Φ i).Var → Prop}

theorem none (size : Quasipoly Φ fun i => #(S i)) (h : SimpleIn Φ P) : Simple Φ fun i x => ∀ a ∈ S i, ¬ P i a x :=
  let ⟨c, h⟩ := h.decided
  of_decided ((size.mul ⟨c, fun _ => le_rfl⟩).add (.const 1)) fun i => .none fun a => h ⟨i, a⟩

protected theorem not (h : Simple Φ E) : Simple Φ fun i x => ¬ E i x :=
  (none (S := fun _ => {()}) (P := fun i _ => E i) (.const _) (h.reindex _)).congr (by simp)

theorem exists_mem (size : Quasipoly Φ fun i => #(S i)) (h : SimpleIn Φ P) : Simple Φ fun i x => ∃ a ∈ S i, P i a x :=
  (none size h).not.congr (by simp)

protected theorem ex [∀ i, Fintype (A i)] (size : Quasipoly Φ fun i => Fintype.card (A i)) (h : SimpleIn Φ P) :
    Simple Φ fun i x => ∃ a, P i a x :=
  (exists_mem (S := fun _ => univ) size h).congr (by simp)

protected theorem all [∀ i, Fintype (A i)] (size : Quasipoly Φ fun i => Fintype.card (A i)) (h : SimpleIn Φ P) :
    Simple Φ fun i x => ∀ a, P i a x :=
  (Simple.ex (P := fun i a x => ¬ P i a x) size h.not).not.congr (by simp)

end

protected theorem or (hE : Simple Φ E) (hF : Simple Φ F) : Simple Φ fun i x => E i x ∨ F i x := by
  obtain ⟨c, hE⟩ := hE
  obtain ⟨c', hF⟩ := hF
  refine (Simple.ex (P := fun i (b : Bool) => cond b (F i) (E i)) (.const _) ⟨c + c', ?_⟩).congr (by simp)
  rintro ⟨i, _ | _⟩
  · exact (hE i).mono (by omega) (Nat.pow_le_pow_right two_pos ((Φ i).pow_mono (by omega))) (by omega)
  · exact (hF i).mono (by omega) (Nat.pow_le_pow_right two_pos ((Φ i).pow_mono (by omega))) (by omega)

protected theorem and (hE : Simple Φ E) (hF : Simple Φ F) : Simple Φ fun i x => E i x ∧ F i x :=
  (hE.not.or hF.not).not.congr (by simp)

protected theorem imp (hE : Simple Φ E) (hF : Simple Φ F) : Simple Φ fun i x => E i x → F i x :=
  (hE.not.or hF).congr fun _ _ => imp_iff_not_or

/-! ## Quantifiers over sets of polylogarithmic size -/

section
variable {A : ι → Type} [∀ i, Fintype (A i)] {w : ι → ℕ} {P : ∀ i, Finset (A i) → Point (Φ i).Var → Prop}

theorem exists_set (size : Quasipoly Φ fun i => Fintype.card (A i)) (hw : Polylog Φ w) (h : SimpleIn Φ P) :
    Simple Φ fun i x => ∃ T, #T ≤ w i ∧ P i T x :=
  (exists_mem (size.subsets hw) h).congr (by simp)

theorem forall_set (size : Quasipoly Φ fun i => Fintype.card (A i)) (hw : Polylog Φ w) (h : SimpleIn Φ P) :
    Simple Φ fun i x => ∀ T, #T ≤ w i → P i T x :=
  (exists_set (P := fun i T x => ¬ P i T x) size hw h.not).not.congr (by simp)

/-- One can count up to a polylogarithm. -/
theorem lt_card {W : ∀ i, Point (Φ i).Var → Finset (A i)} (size : Quasipoly Φ fun i => Fintype.card (A i))
    (hw : Polylog Φ w) (h : SimpleIn Φ fun i u x => u ∈ W i x) : Simple Φ fun i x => w i < #(W i x) := by
  have witness : Simple Φ fun i x => ∃ T : Finset (A i), #T ≤ w i + 1 ∧ w i < #T ∧ ∀ u, u ∈ T → u ∈ W i x :=
    .exists_set size (hw.add (.const 1)) (.and .const (.all (size.reindex _) (.imp .const
      (h.reindex fun p : Σ p : Σ i, Finset (A i), A p.1 => ⟨p.1.1, p.2⟩))))
  refine witness.congr fun i x => ⟨fun large => ?_, fun ⟨T, _, large, sub⟩ => large.trans_le (card_le_card sub)⟩
  obtain ⟨T, sub, eq⟩ := exists_subset_card_eq large
  exact ⟨T, eq.le, eq.ge, fun _ h => sub h⟩

end

/-! ## Reading bits and making moves -/

theorem bit {v : ∀ i, (Φ i).Var} {b : ι → Bool} : Simple Φ fun i x => x (v i) 0 = b i := by
  have top : Simple Φ fun i x => x (v i) 0 = true := of_decided (.const 0) fun i => .bit (v i)
  exact ((top.and (const (P := fun i => b i = true))).or (top.not.and (const (P := fun i => b i = false)))).congr
    fun i x => by
    cases b i <;> simp

theorem violated {C : ∀ i, (Φ i).Clause} : Simple Φ fun i x => Violated x (C i) := .all .vars (.imp .const .bit)

theorem allViolated {J : ∀ i, Finset (Φ i).Clause} : Simple Φ fun i x => AllViolated x (J i) :=
  .all .clauses (.imp .const .violated)

theorem pop (h : Simple Φ E) (A : ∀ i, Finset (Φ i).Var) : Simple Φ fun i x => E i (pop (A i) x) :=
  let ⟨c, h⟩ := h.decided
  of_decided ⟨c, fun _ => le_rfl⟩ fun i => (h i).pop (A i)

theorem push (h : Simple Φ E) (A : ∀ i, Finset (Φ i).Var) (b : ι → Bool) :
    Simple Φ fun i x => E i (push (A i) (fun _ => b i) x) :=
  let ⟨c, h⟩ := h.decided
  of_decided ⟨c, fun _ => le_rfl⟩ fun i => (h i).push (A i) _

theorem move (h : Simple Φ E) (μ : ∀ i, Move (Φ i)) : Simple Φ fun i x => E i ((μ i).act x) := by
  have kinds : Simple Φ fun i x => (μ i = .stay ∧ E i x) ∨ (∃ v, μ i = .pop v ∧ E i (RandomFrege.pop {v} x)) ∨
      (∃ v b, μ i = .push v b ∧ E i (RandomFrege.push {v} (fun _ => b) x)) ∨
      ∃ C, μ i = .resample C ∧ (Violated x C → E i x⟪C⟫) ∧ (¬ Violated x C → E i x) :=
    .or (.and .const h) <| .or (.ex .vars (.and .const ((h.reindex _).pop _))) <|
      .or (.ex .vars (.ex (.const _) (.and .const ((h.reindex _).push _ _)))) <|
      .ex .clauses (.and .const (.and (.imp .violated ((h.reindex _).pop _)) (.imp (.not .violated) (h.reindex _))))
  refine kinds.congr fun i x => ?_
  cases μ i with
  | resample C => by_cases hC : Violated x C <;> simp [Move.act, hC]
  | push v b => cases b <;> simp [Move.act]
  | _ => simp [Move.act]

/-- The event that a ball of constant radius meets a simple event. -/
theorem near (h : Simple Φ E) (s : ℕ) : Simple Φ fun i x => ∃ y ∈ ball s x, E i y := by
  induction s with
  | zero => exact h.congr (by simp)
  | succ s ih =>
    have first : Simple Φ fun i x => ∃ μ : Move (Φ i), ∃ y ∈ ball s (μ.act x), E i y :=
      .ex .moves ((ih.reindex fun p : Σ i, Move (Φ i) => p.1).move fun p => p.2)
    refine first.congr fun i x => ?_
    simp only [mem_ball_succ]
    exact ⟨fun ⟨y, ⟨μ, near⟩, hy⟩ => ⟨μ, y, near, hy⟩, fun ⟨μ, y, near, hy⟩ => ⟨y, ⟨μ, near⟩, hy⟩⟩

end Simple

variable {Φ : ι → SparseCNF κ} {A B : ι → Type} {S : ∀ i, Point (Φ i).Var → Finset (A i)}

/-- Give the parameter a value. -/
theorem SimpleIn.at {E : ∀ i, A i → Point (Φ i).Var → Prop} (h : SimpleIn Φ E) {f : ι' → ι} (a : ∀ j, A (f j)) :
    Simple (fun j => Φ (f j)) fun j x => E (f j) (a j) x :=
  Simple.reindex h fun j => ⟨f j, a j⟩

theorem SimpleIn.measurable_list (h : SimpleIn Φ fun i a x => a ∈ S i x) (i : ι) : Measurable (S i) :=
  measurable_finset_iff.2 fun a => Simple.measurable h ⟨i, a⟩

/-- A simple list may choose which simple lists to unite. -/
theorem SimpleIn.biUnion [∀ i, Fintype (A i)] [∀ i, DecidableEq (B i)] (size : Quasipoly Φ fun i => Fintype.card (A i))
    (hS : SimpleIn Φ fun i a x => a ∈ S i x) (Z : ∀ i, A i → Point (Φ i).Var → Finset (B i))
    (hZ : SimpleIn (fun p : Σ i, A i => Φ p.1) fun p u x => u ∈ Z p.1 p.2 x) :
    SimpleIn Φ fun i u x => u ∈ (S i x).biUnion (Z i · x) := by
  have some : SimpleIn Φ fun i u x => ∃ a, a ∈ S i x ∧ u ∈ Z i a x :=
    .ex (size.reindex _) (.and (hS.at _) (Simple.reindex hZ fun p : Σ p : Σ i, B i, A p.1 => ⟨⟨p.1.1, p.2⟩, p.1.2⟩))
  exact Simple.congr some fun _ _ => mem_biUnion

end RandomFrege
