import LossyFunctions.Meter.Histogram

/-!
# Close distributions have the same reading

Two close distributions are sorted into close histograms. The difference between these is explicit, so a small circuit
samples it, and it can be drowned out in a single step.
-/

noncomputable section
namespace LossyFunctions.Meter
open Complexity Cryptography Filter Function Regime

variable [Regime] {u w ℓ n m : Scale} {γ : Index → ℝ} {Ω V : Index → Type} [∀ i, Bits (Ω i)] [∀ i, Coins (Ω i)]
  [∀ i, Fintype (Ω i)] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {e k : Index → ℕ} {C C' : ∀ i, Ω i → V i}

/-- **Step 1: the histograms are close,** if the classes for both circuits are drawn together. -/
theorem exists_close_classes (room : ∀* i, len (Ω i) + 1 < 2 ^ e i) (φ : ∀ i, Equiv.Perm (V i))
    (close : (fun i => statDist ((law (C i)).map (φ i)) (law (C' i))) ~[w] fun _ => 0) :
    ∃ π : ∀ i, V i → Law (Class (e i) × Class (e i)),
      (∀* i, ∀ y, IsClassLaw (m i) (preimages (C i) ((φ i).symm y)) ((π i y).map Prod.fst)) ∧
      (∀* i, ∀ y, IsClassLaw (m i) (preimages (C' i) y) ((π i y).map Prod.snd)) ∧
      (fun i => (Law.pi (π i)).pr fun σ => 2 ^ len (Ω i) < (∑ y, discord (σ y)) * (2 ^ w i) ^ 2) ~[w] fun _ => 0 := by
  have le (i) (C : Ω i → V i) (y) : preimages C y ≤ 2 ^ len (Ω i) := by simpa using sum_preimages_le C {y}
  have nonempty (i) : Nonempty (Law (Class (e i) × Class (e i))) := ⟨.pure 0⟩
  obtain ⟨π, hπ⟩ := Filter.skolem.1 (room.mono fun i room => Classical.skolem.1 fun y =>
    exists_class_coupling (m i) room (le i (C i) ((φ i).symm y)) (le i (C' i) y))
  refine ⟨π, hπ.mono fun _ h y => (h y).1, hπ.mono fun _ h y => (h y).2.1,
    close.of_le_mul (m := fun i => (2 ^ w i) ^ 2 * (2 * m i + 3) * 2) (by small) (hπ.mono fun i hπ => ?_)⟩
  have mass (y) : ((law (C i)).map (φ i)).mass y = (law (C i)).mass ((φ i).symm y) := by
    rw [← Law.mass_map_of_injective (law (C i)) (φ i).injective, Equiv.apply_symm_apply]
  rw [sub_zero, sub_zero, abs_of_nonneg (Law.pr_nonneg _ _), abs_of_nonneg (statDist_nonneg _ _), statDist_eq_half_sum]
  calc _ ≤ (Law.pi (π i)).ex fun σ => (∑ y, (discord (σ y) : ℝ)) * ((2 ^ w i) ^ 2 / 2 ^ len (Ω i)) := by
        refine Law.pr_le_ex _ (fun _ => mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity))
          fun σ h => ?_
        rw [← mul_div_assoc, one_le_div (by positivity)]
        exact_mod_cast h.le
    _ ≤ _ := by
        rw [Law.ex_mul_const, Law.ex_pi_sum (π i) _ fun _ c => (discord c : ℝ), Finset.sum_mul, Finset.sum_div,
          Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => (mul_le_mul_of_nonneg_right (hπ y).2.2 (by positivity)).trans (le_of_eq ?_)
        rw [mass, mass_eq_preimages, mass_eq_preimages, ← sub_div, abs_div,
          abs_of_pos (a := (2 : ℝ) ^ _) (by positivity)]
        push_cast
        ring

namespace IsWeighting
variable [Attackers] [HasGenerator] [∀ i, Bits (V i)] [∀ i, Data (V i)]
  {G : ∀ i, (Output (V i) (e i) (len (Ω i)) → ℝ) → ℝ}
  {f : ∀ i, Str (k i) → Output (V i) (e i) (len (Ω i)) → Fin (m i) → Str (m i)}
  (W : IsWeighting u ℓ n m γ G (fun i => busesOf (m i)) f) (he : FewClasses n m e) (uw : u ≪ w) (wn : w ≤ n)
include W he uw wn

/-- **Step 2: close histograms have close readings.** A few labels can be removed from every class at once. -/
theorem trim (hΩ : Short m Ω) (hV : Short m V) (ν ν' : ∀ i, Class (e i) → ℕ)
    (hν : ∀* i, ∀ c, ν i c ≤ Fintype.card (V i) ∧ ν i c * roundSize c.1 ≤ 2 ^ len (Ω i))
    (close : ∀* i, ∀ c, (ν i c - ν' i c) * roundSize c.1 * (2 ^ w i) ^ 2 ≤ 2 ^ len (Ω i)) :
    (fun i => reading (G i) (f i) (fun _ => 0) (ν i)) ~[u]
      fun i => reading (G i) (f i) (fun _ => 0) fun c => min (ν i c) (ν' i c) := by
  have nm := W.nm
  have few := he.few
  have kept := samples_profile few (fun i (_ : Unit) (_ : Ω i) => Classical.arbitrary (V i)) (by small) (fun _ => .univ)
    (Small.congr (f := fun _ _ => True) (by small) (by simp)) (fun i c => min (ν i c) (ν' i c))
    (hν.mono fun i h c => ⟨(min_le_left _ _).trans (h c).1, (Nat.mul_le_mul_right _ (min_le_left _ _)).trans (h c).2⟩)
  have removed := samples_labels hV few hΩ.poly (fun i c => min (ν i c) (ν' i c)) ν
    (fun i c => roundSize c.1 * (2 ^ w i) ^ 2) (B := fun i => Fintype.card (V i) + 2 ^ 2 ^ e i * (2 ^ w i) ^ 2)
    (by small) (hν.mono fun i h c => by
      have := (h c).1
      have := Nat.mul_le_mul_right ((2 ^ w i) ^ 2) (roundSize_le c.1)
      omega)
    (close.mono fun i h c => by
      rw [← mul_assoc, show ν i c - min (ν i c) (ν' i c) = ν i c - ν' i c by omega]
      exact h c)
  simp only [unmoved_univ] at kept
  replace removed := Samples.half removed (Samples.zero kept.short)
  refine (W.mixture uw wn kept (removed.fix fun _ => ())).congr
    (fun i => congrArg (weighted (G i) _ (f i)) (funext fun o => ?_)) fun _ => rfl
  rcases o with y | ⟨c, t⟩
  · simp [profile]
  simp only [profile, Sum.elim_inr]
  split_ifs <;> first | omega | (push_cast; field_simp; ring)

/-- **Theorem 9.7.** The reading does not change under any renaming of the values, or under a small change of the
distribution. -/
theorem close (φ : ∀ i, Equiv.Perm (V i)) (hC : Small n C) (hC' : Small n C')
    (close : (fun i => statDist ((law (C i)).map (φ i)) (law (C' i))) ~[w] fun _ => 0) :
    (fun i => reading (G i) (f i) (preimages (C i)) fun _ => 0) ~[u]
      fun i => reading (G i) (f i) (preimages (C' i)) fun _ => 0 := by
  have nm := W.nm
  obtain ⟨π, suits, suits', rare⟩ := exists_close_classes (m := m) (e := e)
    ((((hC.dom.poly.add (.const 1)).le nm).and he.enough).mono fun _ h => h.1.trans_lt h.2) φ close
  -- Sort both circuits.
  have sorted := (W.sort he hC π (fun _ => Prod.fst) φ (suits.mono fun i h y => by simpa using h (φ i y))).mono
    (uw.le.trans wn)
  have sorted' := (W.sort he hC' π (fun _ => Prod.snd) (fun _ => 1) suits').mono (uw.le.trans wn)
  obtain ⟨B, hB, bound⟩ := W.test.bounded
  refine sorted.trans (.trans (.ex_unless _ _ (rare.mono uw.le) (m := fun i => B i + B i) (by small)
    (bound.mono fun i bound σ => ?bounded) fun σ hσ good => ?good) sorted'.symm)
  case bounded =>
    push_cast
    exact (abs_sub _ _).trans
      (add_le_add (Law.abs_ex_le_const _ fun _ => bound _) (Law.abs_ex_le_const _ fun _ => bound _))
  -- Trim both histograms to their minimum.
  have trimmed (side other : ∀ i, Class (e i) × Class (e i) → Class (e i)) (N : ∀ i, V i → ℕ)
      (total : ∀ i, ∑ y, N i y ≤ 2 ^ len (Ω i)) (suits : ∀* i, ∀ y, IsClassLaw (m i) (N i y) ((π i y).map (side i)))
      (counted : ∀ i c, side i c ≠ other i c → roundSize (side i c).1 ≤ discord c) :=
    W.trim he uw wn (by small) (by small) (fun i => histogram .univ fun y => side i (σ i y))
      (fun i => histogram .univ fun y => other i (σ i y))
      (suits.mono fun i h c => ⟨histogram_le_card .., (histogram_mul_le _ (fun y =>
        (h y).roundSize_le (Law.mem_support_map.2 ⟨_, Law.mem_support_pi.1 (hσ i) y, rfl⟩)) c).trans (total i)⟩)
      (good.mono fun i h c =>
        (Nat.mul_le_mul_right _ (histogram_sub_le _ (fun y => counted i (σ i y)) c)).trans (not_lt.1 h))
  have left := trimmed (fun _ => Prod.fst) (fun _ => Prod.snd) _
    (fun i => (Equiv.sum_comp (φ i).symm _).le.trans (sum_preimages_le (C i) _)) suits
    fun i c ne => by simp [discord, ne]
  have right := trimmed (fun _ => Prod.snd) (fun _ => Prod.fst) _ (fun i => sum_preimages_le (C' i) _) suits'
    fun i c ne => by simp [discord, ne.symm]
  exact left.trans (.trans (.of_eq fun i => by simp only [min_comm]) right.symm)

end IsWeighting

end LossyFunctions.Meter
