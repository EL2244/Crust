import Mathlib
import QueryDatabase
open Finset QueryDatabase
namespace FeedForward
variable {Y X : Type*} [DecidableEq Y]

/-- Ordered query trace (newest first) of a decision tree run against the true function G. -/
def tr (G : Y → X) : DT Y X → List (Y × X) → List (Y × X)
  | .leaf, l => l
  | .query y k, l => tr G (k (G y)) ((y, G y) :: l)

/-- The database of a trace. -/
def lg : List (Y × X) → Y → Option X
  | [] => fun _ => none
  | p :: l => Function.update (lg l) p.1 (some p.2)

/-- The database of the trace is the query log. -/
theorem lg_tr (G : Y → X) (t : DT Y X) : ∀ l, lg (tr G t l) = t.log G (lg l) := by
  induction t with
  | leaf => intro l; rfl
  | query y k ih => intro l; simp only [tr, DT.log, ih]; rfl

variable [Fintype Y] [Fintype X]

open Classical in
theorem sm_aux (Φ : List (Y × X) → ℝ) (Q : ℕ)
    (hf : ∀ l y, l.length < Q → lg l y = none → ∑ x, Φ ((y, x) :: l) ≤ Fintype.card X * Φ l)
    (hr : ∀ l y x, l.length < Q → lg l y = some x → Φ ((y, x) :: l) ≤ Φ l) (t : DT Y X) :
    ∀ (n : ℕ) l, t.depthLE n → l.length + n ≤ Q →
      ∑ G ∈ Fintype.piFinset fun y => cell (lg l y), Φ (tr G t l)
        ≤ (Fintype.piFinset fun y => cell (lg l y)).card * Φ l := by
  induction t with
  | leaf => intro n l _ _; simp [tr]
  | query y k ih =>
    intro n l hQ hs
    cases n with
    | zero => exact absurd hQ (by simp [DT.depthLE])
    | succ n =>
      obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ∏ z ∈ univ.erase y, (cell (lg l z)).card := ⟨_, rfl⟩
      have hup : ∀ x, (Fintype.piFinset fun z => cell (lg ((y, x) :: l) z)).card = R := by
        intro x
        rw [hR, Fintype.card_piFinset, ← mul_prod_erase _ _ (mem_univ y)]
        simp only [lg]
        rw [Function.update_self, cell, card_singleton, one_mul]
        apply prod_congr rfl
        intro z hz
        rw [Function.update_of_ne (ne_of_mem_erase hz)]
      have htot : (Fintype.piFinset fun y => cell (lg l y)).card = (cell (lg l y)).card * R := by
        rw [hR, Fintype.card_piFinset, ← mul_prod_erase _ _ (mem_univ y)]
      have hA : ∑ x ∈ cell (lg l y), Φ ((y, x) :: l) ≤ (cell (lg l y)).card * Φ l := by
        cases h : lg l y with
        | none => exact hf l y (by omega) h
        | some x0 => simpa [cell] using hr l y x0 (by omega) h
      have hfib : ∀ x ∈ cell (lg l y), ((Fintype.piFinset fun y => cell (lg l y)).filter fun G => G y = x)
          = Fintype.piFinset fun z => cell (lg ((y, x) :: l) z) := by
        intro x hx
        ext G
        simp only [mem_filter, Fintype.mem_piFinset, lg]
        constructor
        · rintro ⟨h1, h2⟩ z
          by_cases hz : z = y
          · subst hz; simp [cell, h2]
          · rw [Function.update_of_ne hz]; exact h1 z
        · intro h
          have hy : G y = x := by simpa [cell] using h y
          refine ⟨fun z => ?_, hy⟩
          by_cases hz : z = y
          · subst hz; rw [hy]; exact hx
          · have := h z; rwa [Function.update_of_ne hz] at this
      rw [← sum_fiberwise_of_maps_to (t := cell (lg l y)) (g := fun G => G y)
        (fun G hG => Fintype.mem_piFinset.mp hG y)]
      calc _ ≤ ∑ x ∈ cell (lg l y), (R : ℝ) * Φ ((y, x) :: l) := by
            apply sum_le_sum
            intro x hx
            have := ih x n ((y, x) :: l) (hQ x) (by simp; omega)
            rw [hup, ← hfib x hx] at this
            refine le_trans (le_of_eq (sum_congr rfl fun G hG => ?_)) this
            simp only [tr, (mem_filter.mp hG).2]
        _ ≤ R * ((cell (lg l y)).card * Φ l) := by
            rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _)
        _ = _ := by rw [htot]; push_cast; ring

open Classical in
/-- Supermartingale lemma: a potential that does not grow on average under one fresh answer (and not at all under a
repeated query) bounds the probability of any event it dominates. -/
theorem sm_lemma (Φ : List (Y × X) → ℝ) (Q : ℕ) (P : List (Y × X) → Prop)
    (h0 : ∀ l, 0 ≤ Φ l) (h1 : ∀ l, P l → 1 ≤ Φ l)
    (hf : ∀ l y, l.length < Q → lg l y = none → ∑ x, Φ ((y, x) :: l) ≤ Fintype.card X * Φ l)
    (hr : ∀ l y x, l.length < Q → lg l y = some x → Φ ((y, x) :: l) ≤ Φ l) (t : DT Y X) (hQ : t.depthLE Q) :
    ((univ.filter fun G : Y → X => P (tr G t [])).card : ℝ) ≤ Φ [] * Fintype.card (Y → X) := by
  have := sm_aux Φ Q hf hr t Q [] hQ (by simp)
  simp only [lg, cell, Fintype.piFinset_univ, card_univ] at this
  rw [mul_comm, card_filter]
  push_cast
  refine le_trans (sum_le_sum fun G _ => ?_) (by convert this)
  split_ifs with h
  exacts [h1 _ h, h0 _]

open Classical in
/-- Fraction of answers with property R is at most e. -/
def Dens (R : X → Prop) (e : ℝ) : Prop := ((univ.filter R).card : ℝ) ≤ e * Fintype.card X

open Classical in
/-- Probability over a uniform function G that the trace of t has property P is at most e. -/
def PrLe (t : DT Y X) (P : List (Y × X) → Prop) (e : ℝ) : Prop :=
  ((univ.filter fun G : Y → X => P (tr G t [])).card : ℝ) ≤ e * Fintype.card (Y → X)

theorem Dens.mono {R R' : X → Prop} {e e' : ℝ} (h : Dens R' e') (hR : ∀ x, R x → R' x) (he : e' ≤ e) :
    Dens R e := by
  classical
  unfold Dens at *
  refine le_trans (Nat.cast_le.mpr (card_le_card fun x hx => ?_))
    (h.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)))
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  exact hR x hx

theorem Dens.none {R : X → Prop} {e : ℝ} (h : ∀ x, ¬ R x) (he : 0 ≤ e) : Dens R e := by
  classical
  unfold Dens
  rw [filter_eq_empty_iff.mpr fun x _ => h x]
  simpa using mul_nonneg he (Nat.cast_nonneg _)

theorem Dens.or {R R' : X → Prop} {e e' : ℝ} (h : Dens R e) (h' : Dens R' e') :
    Dens (fun x => R x ∨ R' x) (e + e') := by
  classical
  unfold Dens at *
  have := (Nat.cast_le (α := ℝ)).mpr (card_union_le (univ.filter R) (univ.filter R'))
  rw [← filter_or] at this
  push_cast at this
  rw [add_mul]
  convert this.trans (add_le_add h h')

theorem Dens.union {Z : Type*} (S : Finset Z) (R : Z → X → Prop) {e : ℝ} (h : ∀ z ∈ S, Dens (R z) e) :
    Dens (fun x => ∃ z ∈ S, R z x) (S.card * e) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact Dens.none (by simp) (by simp)
  | insert a S ha ih =>
    refine ((h a (mem_insert_self _ _)).or (ih fun z hz => h z (mem_insert_of_mem hz))).mono (by simp) ?_
    rw [card_insert_of_notMem ha]; push_cast; linarith

theorem prLe_iff (t : DT Y X) (P : List (Y × X) → Prop) (e : ℝ) :
    PrLe t P e ↔ Dens (fun G : Y → X => P (tr G t [])) e := Iff.rfl

theorem sum_ite_le {R : X → Prop} [DecidablePred R] {e a b : ℝ} (h : Dens R e) (ha : 0 ≤ a) :
    ∑ x, ((if R x then a else 0) + b) ≤ Fintype.card X * (e * a + b) := by
  rw [sum_add_distrib, ← sum_filter]
  have h2 : ((univ.filter R).card : ℝ) ≤ e * Fintype.card X := by unfold Dens at h; convert h
  have := mul_le_mul_of_nonneg_right h2 ha
  simp only [sum_const, nsmul_eq_mul, card_univ]
  nlinarith

/-- Ordered database lemma with a step-dependent capacity. -/
theorem tr_lemma (P : List (Y × X) → Prop) (d : ℕ → ℝ) (hd : ∀ k, 0 ≤ d k) (Q : ℕ) (h0 : ¬ P [])
    (hf : ∀ l y, ¬ P l → lg l y = none → Dens (fun x => P ((y, x) :: l)) (d l.length))
    (hr : ∀ l y x, ¬ P l → lg l y = some x → ¬ P ((y, x) :: l)) (t : DT Y X) (hQ : t.depthLE Q) :
    PrLe t P (∑ k ∈ range Q, d k) := by
  classical
  have hs : ∀ a, 0 ≤ ∑ k ∈ Ico a Q, d k := fun a => sum_nonneg fun k _ => hd k
  have hm : ∀ l p, l.length < Q → (P (p :: l) → P l) → (if P (p :: l) then (1 : ℝ) else 0) +
      ∑ k ∈ Ico (p :: l).length Q, d k ≤ (if P l then 1 else 0) + ∑ k ∈ Ico l.length Q, d k := by
    intro l p hl hp
    rw [sum_eq_sum_Ico_succ_bot hl, List.length_cons]
    have := hd l.length
    split_ifs with a b
    · linarith
    · exact absurd (hp a) b
    · linarith
    · linarith
  have := sm_lemma (fun l => (if P l then 1 else 0) + ∑ k ∈ Ico l.length Q, d k) Q P
    (fun l => add_nonneg (by split_ifs <;> norm_num) (hs _))
    (fun l h => by simpa [h] using hs _) ?_
    (fun l y x hl h => hm l _ hl fun a => by_contra fun b => hr l y x b h a) t hQ
  · simpa [PrLe, h0] using this
  · intro l y hl hy
    by_cases hP : P l
    · refine le_trans (sum_le_sum fun x _ => hm l _ hl fun _ => hP) (by simp [hP, mul_add])
    · simp only [List.length_cons]
      refine le_trans (sum_ite_le (hf l y hP hy) zero_le_one) ?_
      rw [sum_eq_sum_Ico_succ_bot hl]; simp [hP]

theorem dens_id [Nonempty X] (c : X) : Dens (fun x => x = c) (1 / Fintype.card X) := by
  classical
  unfold Dens
  rw [one_div_mul_cancel (by simp), Nat.cast_le_one]
  exact card_le_one.mpr fun a ha b hb => (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm

/-- The model is not empty: a tree of depth 1 makes its query, and a certain event has no bound below 1. -/
theorem one_query [Nonempty X] (y : Y) (e : ℝ) (he : e < 1) : (DT.query y fun _ : X => .leaf).depthLE 1 ∧
    ¬ PrLe (DT.query y fun _ : X => .leaf) (fun l => (lg l y).isSome) e := by
  refine ⟨fun _ => trivial, ?_⟩
  have : (0 : ℝ) < Fintype.card (Y → X) := by exact_mod_cast Fintype.card_pos
  simp only [PrLe, tr, lg, Function.update_self, Option.isSome_some, filter_true, card_univ, not_le]
  nlinarith
end FeedForward
#print axioms FeedForward.lg_tr
#print axioms FeedForward.sm_lemma
#print axioms FeedForward.tr_lemma
