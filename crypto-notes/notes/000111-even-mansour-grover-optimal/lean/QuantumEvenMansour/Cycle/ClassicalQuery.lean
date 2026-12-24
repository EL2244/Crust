import QuantumEvenMansour.Cycle.Coupling
import QuantumEvenMansour.Basic.Computable

/-! # The error of a classical query (Lemma 13.3)

A classical query adds a pair of paths. The real world leaves the permutations alone, while the corrected ideal world
applies the majority of the new pair. The error is the amount by which that majority moves the state. -/

noncomputable section
namespace QuantumEvenMansour.Cycle
open Finset Equiv Majority Ties
open Fintype (card)
open scoped BigOperators
variable {X : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] {r : ℕ} {R : Finset (Fin r)} {μ : Finset (X × X)}
  {k : ℕ → X} {x : Bool × X} {y : X}

/-- The amplitude `v` after the question `x` has got the answer `y`. -/
def answered (x : Bool × X) (y : X) (v : Table X → ℝ) (τ : Table X) : ℝ :=
  if IsMatching τ ∧ entry x y ∈ τ then v (τ.erase (entry x y)) / √(card X) else 0

/-- The same in terms of pairs. The amplitude `Φ μ e` may depend on the old pairs `μ` and on the new pair `e`. -/
def addPair (k : ℕ → X) (x : Bool × X) (y : X) (Φ : Finset (X × X) → X × X → Layers r X → ℝ) (μ : Finset (X × X))
    (H : Layers r X) : ℝ :=
  (∑ e ∈ μ, ind (ends k H (e.1, e.1) = entry x y) * Φ (μ.erase e) e H) / √(card X)

omit [Fintype X] in
theorem eq_of_ends_eq (h : DisjointPairs μ) {H : Layers r X} {d : X × X} :
    ∀ e ∈ μ, ∀ e' ∈ μ, ends k H (e.1, e.1) = d → ends k H (e'.1, e'.1) = d → e = e' :=
  fun e he e' he' one two => h.eq e he e' he' e.1 (mem_members.2 (.inl rfl))
    (mem_members.2 (.inl ((H 0).injective (congrArg Prod.snd (one.trans two.symm)))))

theorem answered_realTranscript (h : DisjointPairs μ) (v : Table X → ℝ) (H : Layers r X) :
    answered x y v (realTranscript k μ H) = addPair k x y (fun μ _ _ => v (realTranscript k μ H)) μ H := by
  have matching : IsMatching (realTranscript k μ H) := by
    intro d hd d' hd'
    obtain ⟨e, -, rfl⟩ := mem_image.1 hd
    obtain ⟨e', -, rfl⟩ := mem_image.1 hd'
    simp [ends]
  by_cases mem : ∃ e ∈ μ, ends k H (e.1, e.1) = entry x y
  · have ⟨e, he, same⟩ := mem
    have unique (e') (he' : e' ∈ μ) (same' : ends k H (e'.1, e'.1) = entry x y) := eq_of_ends_eq h e' he' e he same' same
    rw [answered, ite_eq_left ⟨matching, mem_image.2 mem⟩, addPair, sum_ind_mul_single he same unique]
    congr 2
    ext d
    simp only [realTranscript, mem_erase, mem_image]
    exact ⟨fun ⟨ne, e', he', hd⟩ => ⟨e', ⟨fun eq => ne (by rw [← hd, eq, same]), he'⟩, hd⟩,
      fun ⟨e', ⟨ne, he'⟩, hd⟩ => ⟨fun eq => ne (unique e' he' (hd.trans eq)), e', he', hd⟩⟩
  · rw [answered, ite_eq_right fun h => mem (mem_image.1 h.2), addPair, sum_ind_mul_none mem, zero_div]

/-- The amount by which the majority of the new pair moves the state. -/
def classicalError (k : ℕ → X) (R : Finset (Fin r)) (x : Bool × X) (y : X) (G : Table X → Layers r X → ℝ) :
    Finset (X × X) → Layers r X → ℝ :=
  addPair k x y fun μ e => corrected k R (fun τ H => G τ H - majority R e (G τ) H) μ

/-- After a classical query, the two worlds differ by their old difference plus the error. -/
theorem answered_sub_corrected (h : DisjointPairs μ) (Ψ G : Table X → Layers r X → ℝ) (H : Layers r X) :
    answered x y (Ψ · H) (realTranscript k μ H) - corrected k R (fun τ H => answered x y (G · H) τ) μ H =
      addPair k x y (fun μ _ H => Ψ (realTranscript k μ H) H - corrected k R G μ H) μ H + classicalError k R x y G μ H := by
  have linear (τ : Table X) :
      majorities R μ (fun H => answered x y (G · H) τ) H = answered x y (fun τ => majorities R μ (G τ) H) τ := by
    unfold answered
    split_ifs
    · simp only [div_eq_inv_mul]; exact congrFun (map_smul (majorities R μ) _ (G _)) H
    · exact congrFun (map_zero (majorities R μ)) H
  rw [corrected_eq h, linear, answered_realTranscript h, answered_realTranscript h]
  simp only [classicalError, addPair, ← sub_div, ← add_div, ← sum_sub_distrib, ← sum_add_distrib]
  refine congrArg (· / _) (sum_congr rfl fun e he => ?_)
  have peel := majorities_insert' (R := R) (e := e) (μ := μ.erase e) (by rwa [insert_erase he]) (notMem_erase e μ)
  rw [insert_erase he] at peel
  rw [corrected_sub, corrected_eq (h.mono (erase_subset e μ)) fun τ H => majority R e (G τ) H, peel]
  ring

/-- Different answers and different new pairs give orthogonal states. -/
theorem sum_total_addPair (Φ : Finset (X × X) → X × X → Layers r X → ℝ) :
    ∑ y, total (addPair k x y Φ) = (∑ μ ∈ pairings X, ∑ e ∈ μ,
      𝔼 H : Layers r X, ind (side x.1 (ends k H (e.1, e.1)) = x.2) * Φ (μ.erase e) e H ^ 2) / card X := by
  have answers (d : X × X) : ∑ y, ind (d = entry x y) = ind (side x.1 d = x.2) := by
    rw [sum_ind_eq]
    · obtain ⟨_ | _, x⟩ := x <;> simp [entry, side, Prod.ext_iff]
    · rintro y - y' - rfl
      obtain ⟨_ | _, x⟩ := x <;> simp [entry]
  unfold total
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun μ hμ => ?_
  rw [← expect_sum_comm, ← expect_sum_comm, expect_div]
  refine expect_congr rfl fun H _ => ?_
  simp only [addPair, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← sum_div,
    sum_ind_mul_sq (eq_of_ends_eq (mem_pairings.1 hμ))]
  rw [sum_comm]
  simp only [← sum_mul, answers]

/-- A classical query in the real world is a contraction. -/
theorem sum_total_addPair_le (Φ : Finset (X × X) → Layers r X → ℝ) :
    ∑ y, total (addPair k x y fun μ _ => Φ μ) ≤ total Φ := by
  have one_path (H : Layers r X) : ∑ e : X × X, ind (side x.1 (ends k H (e.1, e.1)) = x.2) ≤ card X := by
    simp only [Fintype.sum_prod_type, sum_const, nsmul_eq_mul, card_univ, ← mul_sum]
    rw [sum_ind_eq]
    · exact mul_le_of_le_one_right (Nat.cast_nonneg _) (ind_le_one _)
    · intro a _ b _ ha hb
      obtain ⟨_ | _, x⟩ := x <;> simpa [side, ends] using ha.trans hb.symm
  rw [sum_total_addPair, sum_pairings_comm, div_le_iff₀' (Nat.cast_pos.2 Fintype.card_pos)]
  refine (sum_le_sum fun e _ => sum_erase_le e
    (fun μ => 𝔼 H : Layers r X, ind (side x.1 (ends k H (e.1, e.1)) = x.2) * Φ μ H ^ 2)
    fun _ => expect_nonneg fun _ _ => mul_nonneg (ind_nonneg _) (sq_nonneg _)).trans ?_
  rw [sum_comm, total, mul_sum]
  refine sum_le_sum fun μ _ => ?_
  rw [← expect_sum_comm, mul_expect]
  refine expect_le_expect fun H _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (one_path H) (sq_nonneg _)

/-- The error is small if no single pair that starts or ends at `x` is moved much. -/
theorem total_classicalError_le (odd : #R % 2 = 1) {G : Table X → Layers r X → ℝ} {B : ℝ} (nonneg : 0 ≤ B)
    (small : ∀ e : X × X, e.1 ≠ e.2 →
      ∑ τ, 𝔼 H : Layers r X, (ind (side x.1 (ends k H (e.1, e.1)) = x.2) * (G τ H - majority R e (G τ) H)) ^ 2 ≤ B) :
    ∑ y, total (classicalError k R x y G) ≤ card X * B := by
  unfold classicalError
  rw [sum_total_addPair, div_le_iff₀' (Nat.cast_pos.2 Fintype.card_pos), ← mul_assoc, ← sq]
  refine sum_pairings_le nonneg fun e ne => le_trans ?_ ((total_corrected_le (k := k) odd _).trans (small e ne))
  refine le_trans (le_of_eq (sum_congr rfl fun μ hμ => ?_)) (sum_erase_le e _ fun _ => expect_nonneg fun _ _ => sq_nonneg _)
  have h := mem_pairings.1 (mem_filter.1 hμ).1
  -- The other pairs do not touch the path `e.1`.
  have fixed (e') (he' : e' ∈ μ.erase e) : swap e'.1 e'.2 e.1 = e.1 := swap_of_notMem fun mem =>
    ne_of_mem_erase he' (h.eq e' (mem_of_mem_erase he') e (mem_filter.1 hμ).2 _ mem (mem_members.2 (.inl rfl)))
  simp only [corrected]
  rw [majorities_mul (u := fun H => ind (side x.1 (ends k H (e.1, e.1)) = x.2)) (h.mono (erase_subset e μ))
    fun e' he' c H => by simp only [ends, twist_first, twist_last, Perm.mul_apply, fixed e' he']]
  simp only [ind_mul_sq]

end QuantumEvenMansour.Cycle
