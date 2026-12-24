import CollisionMemory.Permutations.Bags
import Shared.LinearAlgebra.Sums
import Shared.LinearAlgebra.Logb

/-! # Functions of a bag that depend only on its multiplicities -/

noncomputable section
namespace CollisionMemory
open Finset Function
variable {Y : Type} {a : Multiset Y → ℝ}

/-- `a` does not change when the values are permuted. -/
def IgnoresLabels (a : Multiset Y → ℝ) : Prop := ∀ (σ : Equiv.Perm Y) (m : Multiset Y), a (m.map σ) = a m

theorem IgnoresLabels.withFree [Fintype Y] [Nonempty Y] (h : IgnoresLabels a) (r : ℕ) :
    IgnoresLabels (withFree (unif Y) r a) := fun σ m => by
  have := withFree_map a (unif Y) σ r (m.map σ)
  rw [unif_map, law_bijective σ.bijective] at this
  exact this.trans (Law.ex_congr _ fun u => by rw [← Multiset.map_add, h])

open Classical in
/-- The value of `a` on a bag with `q` different values, of which `p` are taken twice and the others once. -/
def profile (a : Multiset Y → ℝ) (p q : ℕ) : ℝ :=
  if h : ∃ s : Finset Y × Finset Y, s.1 ⊆ s.2 ∧ #s.1 = p ∧ #s.2 = q then a (h.choose.1.val + h.choose.2.val) else 0

theorem exists_nested {s : Finset Y} {p q : ℕ} (hp : p ≤ q) (hq : q ≤ #s) : ∃ P Q, P ⊆ Q ∧ Q ⊆ s ∧ #P = p ∧ #Q = q := by
  obtain ⟨Q, sub, rfl⟩ := exists_subset_card_eq hq
  obtain ⟨P, sub', rfl⟩ := exists_subset_card_eq hp
  exact ⟨P, Q, sub', sub, rfl, rfl⟩

variable [DecidableEq Y]

/-- A permutation can move two disjoint sets to any two disjoint sets of the same sizes. -/
theorem exists_perm_of_disjoint {s t s' t' : Finset Y} (h : Disjoint s t) (h' : Disjoint s' t') (e : s ≃ s') (e' : t ≃ t') :
    ∃ σ : Equiv.Perm Y, s.val.map σ = s'.val ∧ t.val.map σ = t'.val ∧ ∀ x : t, σ x = e' x := by
  obtain ⟨σ, agrees⟩ := Equiv.Perm.exists_extending_pair _ _ (Subtype.val_injective.comp (Equiv.Finset.union s t h).injective)
    (Subtype.val_injective.comp ((e.sumCongr e').trans (Equiv.Finset.union s' t' h')).injective)
  have maps {s s' : Finset Y} (e : s ≃ s') (eq : ∀ x : s, σ x = e x) : s.val.map σ = s'.val :=
    calc s.val.map σ = univ.val.map fun x : s => σ x := (Multiset.attach_map_val' s.val σ).symm
      _ = (univ.val.map e).map Subtype.val := by simp only [eq, Multiset.map_map, comp_def]
      _ = s'.val := by rw [Multiset.map_univ_val_equiv]; exact Multiset.attach_map_val _
  exact ⟨σ, maps e fun x => agrees (.inl x), maps e' fun x => agrees (.inr x), fun x => agrees (.inr x)⟩

namespace IgnoresLabels

/-- Values that are taken once can be exchanged for unused ones. -/
theorem exchange (h : IgnoresLabels a) {s t : Finset Y} (card : #t = #s) {m : Multiset Y}
    (unused : ∀ x ∈ m, x ∉ s ∧ x ∉ t) : a (t.val + m) = a (s.val + m) := by
  obtain ⟨σ, maps, -, fixes⟩ := exists_perm_of_disjoint (disjoint_right.2 fun x hx => (unused x (Multiset.mem_toFinset.1 hx)).1)
    (disjoint_right.2 fun x hx => (unused x (Multiset.mem_toFinset.1 hx)).2) (equivOfCardEq card.symm) (.refl _)
  rw [← h σ (s.val + m), Multiset.map_add, maps,
    Multiset.map_congr (f := σ) (g := id) rfl fun x hx => fixes ⟨x, Multiset.mem_toFinset.2 hx⟩, Multiset.map_id]

theorem eq_profile (h : IgnoresLabels a) {P Q : Finset Y} (sub : P ⊆ Q) : a (P.val + Q.val) = profile a #P #Q := by
  have same {P' Q' : Finset Y} (sub' : P' ⊆ Q') (hP : #P' = #P) (hQ : #Q' = #Q) : a (P.val + Q.val) = a (P'.val + Q'.val) := by
    obtain ⟨σ, pairs, singles, -⟩ := exists_perm_of_disjoint (t := Q \ P) (t' := Q' \ P') disjoint_sdiff disjoint_sdiff
      (equivOfCardEq hP.symm) (equivOfCardEq (by rw [card_sdiff_of_subset sub, card_sdiff_of_subset sub', hP, hQ]))
    rw [← h σ, ← add_tsub_cancel_of_le (val_le_iff.2 sub), ← add_tsub_cancel_of_le (val_le_iff.2 sub')]
    simp only [Multiset.map_add, ← sdiff_val, pairs, singles]
  have exists_sets : ∃ s : Finset Y × Finset Y, s.1 ⊆ s.2 ∧ #s.1 = #P ∧ #s.2 = #Q := ⟨(P, Q), sub, rfl, rfl⟩
  rw [profile, dite_eq_left exists_sets]
  exact same exists_sets.choose_spec.1 exists_sets.choose_spec.2.1 exists_sets.choose_spec.2.2

theorem cons_new (h : IgnoresLabels a) {P Q : Finset Y} (sub : P ⊆ Q) {y : Y} (new : y ∉ Q) :
    a (y ::ₘ (P.val + Q.val)) = profile a #P (#Q + 1) := by
  rw [← card_cons new, ← h.eq_profile (sub.trans (subset_cons new)), cons_val, Multiset.add_cons]

theorem cons_single (h : IgnoresLabels a) {P Q : Finset Y} (sub : P ⊆ Q) {y : Y} (old : y ∈ Q) (once : y ∉ P) :
    a (y ::ₘ (P.val + Q.val)) = profile a (#P + 1) #Q := by
  rw [← card_cons once, ← h.eq_profile (cons_subset.2 ⟨old, sub⟩), cons_val, Multiset.cons_add]

/-- If the two new values come from a set `C` of values with equal multiplicities, all that matters is whether they agree. -/
theorem pairEffect_eq (h : IgnoresLabels a) {C : Finset Y} (hC : C.Nonempty) {m : Multiset Y} {k : ℕ}
    (count : ∀ v ∈ C, m.count v = k) {y y' : Y} (hy : y ∈ C) (hy' : y' ∈ C) (ne : y ≠ y') :
    pairEffect (unifOn C hC) a m = (1 - 1 / #C) * (a (y ::ₘ y ::ₘ m) - a (y ::ₘ y' ::ₘ m)) := by
  have swap {v w : Y} (hv : v ∈ C) (hw : w ∈ C) (x x' : Y) :
      a (x ::ₘ x' ::ₘ m) = a (Equiv.swap v w x ::ₘ Equiv.swap v w x' ::ₘ m) := by
    have : m.map (Equiv.swap v w) = m := Multiset.ext.2 fun z => by
      obtain ⟨z, rfl⟩ := (Equiv.swap v w).surjective z
      rw [Multiset.count_map_eq_count' _ _ (Equiv.injective _), Equiv.swap_apply_def]
      split_ifs with e e'
      exacts [by rw [e, count v hv, count w hw], by rw [e', count v hv, count w hw], rfl]
    rw [← h (Equiv.swap v w), Multiset.map_cons, Multiset.map_cons, this]
  have value {v w : Y} (hv : v ∈ C) (hw : w ∈ C) :
      a (v ::ₘ w ::ₘ m) = if w = v then a (y ::ₘ y ::ₘ m) else a (y ::ₘ y' ::ₘ m) := by
    rw [swap hv hy v w, Equiv.swap_apply_left]
    split_ifs with e
    · rw [e, Equiv.swap_apply_left]
    have mem : Equiv.swap v y w ∈ C := by rw [Equiv.swap_apply_def]; split_ifs <;> assumption
    have other : y ≠ Equiv.swap v y w := fun eq => e ((Equiv.swap v y).injective (by rw [← eq, Equiv.swap_apply_left]))
    rw [swap mem hy' y (Equiv.swap v y w), Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne other ne]
  have on_C {φ ψ : Y → ℝ} (eq : ∀ v ∈ C, φ v = ψ v) : (unifOn C hC).ex φ = (unifOn C hC).ex ψ :=
    Law.ex_congr_support _ (by rwa [support_unifOn])
  have common : (unifOn C hC).ex (fun v => a (v ::ₘ v ::ₘ m)) = a (y ::ₘ y ::ₘ m) :=
    (on_C fun v hv => (value hv hv).trans (ite_eq_left rfl)).trans (Law.ex_const _ _)
  have independent (v : Y) (hv : v ∈ C) : (unifOn C hC).ex (fun w => a (v ::ₘ w ::ₘ m)) =
      1 / #C * a (y ::ₘ y ::ₘ m) + (1 - 1 / #C) * a (y ::ₘ y' ::ₘ m) := by
    rw [on_C fun w hw => value hv hw, Law.ex_ite, ← Law.mass_def, mass_unifOn, ite_eq_left hv]
  rw [pairEffect, common, on_C independent, Law.ex_const]
  ring

/-- With unused values, the collision turns two single values into a pair. -/
theorem pairEffect_unused (h : IgnoresLabels a) {C P Q : Finset Y} (hC : C.Nonempty) (two : 2 ≤ #C) (sub : P ⊆ Q)
    (unused : ∀ v ∈ C, v ∉ Q) :
    pairEffect (unifOn C hC) a (P.val + Q.val) = (1 - 1 / #C) * (profile a (#P + 1) (#Q + 1) - profile a #P (#Q + 2)) := by
  obtain ⟨y, hy, y', hy', ne⟩ := one_lt_card.1 two
  have pair := h.cons_single (sub.trans (subset_cons (unused y hy))) (mem_cons_self _ _) fun h => unused y hy (sub h)
  have singles := h.cons_new (y := y) (sub.trans (subset_cons (unused y' hy'))) (by simp [ne, unused y hy])
  rw [cons_val, Multiset.add_cons, card_cons] at pair singles
  rw [h.pairEffect_eq hC (k := 0) (fun v hv => Multiset.count_eq_zero.2 fun mem =>
    unused v hv ((Multiset.mem_add.1 mem).elim (fun h => sub h) id)) hy hy' ne, pair, singles]

end IgnoresLabels

theorem abs_le_two_mul_abs {n : ℕ} (two : 2 ≤ n) (x : ℝ) : |x| ≤ 2 * |(1 - 1 / n) * x| := by
  have : (1 / n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast two)
  rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1 - 1 / n by linarith)]
  linarith [mul_le_mul_of_nonneg_right this (abs_nonneg x)]

theorem four_le_logb {M : ℕ} (large : 16 ≤ M) : 4 ≤ Real.logb 2 M :=
  (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).2 (by norm_num [large])

/-- Steps of size `c / (r + 1)` add up to `c` times a logarithm. -/
theorem abs_sub_le_logb {x : ℕ → ℝ} {c : ℝ} {n M : ℕ} (c0 : 0 ≤ c) (large : 16 ≤ M) (hn : n ≤ M)
    (step : ∀ r < n, (r + 1) * |x (r + 1) - x r| ≤ c) : |x n - x 0| ≤ c * Real.logb 2 M := by
  have harmonic := dist_le_range_sum_of_dist_le (f := x) (d := fun r => c * (r + 1 : ℝ)⁻¹) n fun {r} hr =>
    (abs_sub_comm _ _).trans_le ((le_div_iff₀' (by positivity)).2 (step r hr))
  rw [dist_comm, ← mul_sum] at harmonic
  refine harmonic.trans (mul_le_mul_of_nonneg_left ?_ c0)
  refine (sum_le_sum_of_subset_of_nonneg (range_mono hn) fun _ _ _ => by positivity).trans ?_
  have four := four_le_logb large
  have change_base : Real.logb 2 M * Real.log 2 = Real.log M := div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne'
  have := mul_le_mul_of_nonneg_left (Real.log_two_lt_d9.le.trans (by norm_num : _ ≤ (3 / 4 : ℝ))) (zero_le_four.trans four)
  linarith [Real.sum_range_inv_le_one_add_log M]

end CollisionMemory
