import SearchToDecision.Cancellation.OneColumn
import SearchToDecision.Uniformity.Gowers

/-!
# The moments with an unrepeated column save a small power

The entries of the form are invariants. So unless there is a weak solver, they are Gowers-uniform at most codes, and the bound
on the form applies. It saves a small power of `N` in the moments of all the lists with an unrepeated column. This completes
part (c) of the proof of Lemma 11.12.
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter Matrix MonomialMap Cancellation
open Fintype (card)

section
variable {F E ρ ι : Type} [Field F] [Fintype E] [DecidableEq ι] {B : Finset ι} {n : ℕ}

/-- A list of valid indices in which some column occurs only once. -/
def IsUnrepeated (B : Finset ι) (π : Fin n → Index F E ι) : Prop := (∀ j, (π j).Valid B) ∧ HasUnrepeated π

variable [Fintype F] [Bits F] [Fintype ρ] [DecidableEq ρ] [Fintype ι] {M : Machine F} {s : ℝ}

/-- The entries of the form are invariants with two more marked columns. -/
theorem Machine.Invariant.formEntry [M.Fits ρ] [M.Fits ι] {u : Matrix ρ ι F → ℝ} (hu : M.Invariant u B s) {ν : Law (Matrix ρ ι F)}
    (isotropic : Isotropic ν) (α l : Fˣ) (c c' : ι) : M.Invariant (entry α ν u l c c') (insert c (insert c' B)) (2 * s + 7) where
  estimates := .ex _ fun ω => by
    have value (c l) : M.Estimates (fun Y => u (Y + ω.1 + rankOne (ω.2 - columnStep Y c l))) (s + 1 + 1) := by
      let v := ω.2.2 - Pi.single c (l : F)⁻¹
      refine ((hu.estimates.translate (ω.1 + vecMulVec ω.2.1 v)).mul_right
        (1 - vecMulVec (Pi.single c (l : F)) v)).congr fun Y => ?_
      have column : Y *ᵥ Pi.single c (l : F) = (columnStep Y c l).1 := funext fun r => dotProduct_single ..
      rw [Matrix.mul_sub, Matrix.mul_one, mul_vecMulVec, column, rankOne, Prod.fst_sub, sub_vecMulVec]
      exact congrArg u (by rw [sub_add_eq_add_sub, ← add_sub_assoc, add_assoc]; rfl)
    have diff (c) := (value c l).half_sub (value c (α * l))
    exact ((diff c).mul (diff c')).mono (by linarith)
  rows S Y hS := by
    simpa [entry] using
      ex_columnDiff_equivalent α isotropic hS (u := u) (g := 1) (by simp [hu.rows S _ hS]) Y fun x => x c l * x c' l
  marked g hg Y := by
    have fixes := hu.marked g fun j hj => hg j (by simp [hj])
    simpa [entry, hg c (by simp), hg c' (by simp)] using
      ex_columnDiff_equivalent α isotropic isUnit_one (u := u) (g := g) (by simp [fixes]) Y fun x => x c l * x c' l

/-- The chance that some unrepeated list has a large moment exceeds only slightly the chance that some entry is not uniform. -/
theorem pr_unrepeated_le [DecidableEq E] [Nonempty ι] (hq : 4 ≤ card F) (α : Fˣ) {u : Matrix ρ ι F → ℝ} {t : ℝ}
    (hu : M.Invariant u B s) (family : M.Family (signedTerm α (T 1 u) : Index F E ι → _) B t)
    (room : 2 * (B.card + 4 * card E) ≤ card ι) {J : ℕ} {W : ℝ} (hW : W = (card F : ℝ) ^ J) (large : 2 * card F ≤ W)
    (hN : (W ^ 5) ^ 11 ≤ card ι) :
    ℙ[Y, ∃ π : Fin 4 → Index F E ι, IsUnrepeated B π ∧ 1 / W < sym B (fun Z => jointMoment (signedTerm α (T 1 u)) π Z ^ 2) Y] ≤
      ℙ[Y, ¬∀ (i : E) l c c', UniformAt (1 / card ι) 1 (entry α (otherSteps F ρ ι i) u l c c') Y] +
        Nat.card (E × Fˣ) * (3 / W) := by
  classical
  have q4 : (4 : ℝ) ≤ card F := by exact_mod_cast hq
  have W0 : 0 < W := by linarith
  have N0 : (0 : ℝ) < card ι := Nat.cast_pos.2 Fintype.card_pos
  have J0 : J ≠ 0 := by rintro rfl; linarith
  let G (Y) := ∀ (i : E) l c c', UniformAt (1 / card ι) 1 (entry α (otherSteps F ρ ι i) u l c c') Y
  let size (p : E × Fˣ) (Y) := if G Y then formNorm α (otherSteps F ρ ι p.1) (T 1 u) p.2 Bᶜ Y / (card ι : ℝ) ^ 2 else 0
  have small_mean (p) : 𝔼 Y, size p Y ≤ 3 / W ^ 5 :=
    mean_formNorm_le α p.2 Bᶜ hq (isotropic_otherSteps p.1) hu.abs_le hu.marked (fun _ => Finset.mem_compl.1) (J := J * 5)
      (by omega) (by rw [hW, pow_mul]) hN G fun Y h => h p.1 p.2
  have markov (p) : ℙ[Y, 1 / W ^ 4 ≤ size p Y] ≤ 3 / W := calc
    _ ≤ (𝔼 Y, size p Y) / (1 / W ^ 4) := Law.pr_ge_le _ (fun Y => by unfold size formNorm; positivity) (by positivity)
    _ ≤ 3 / W ^ 5 / (1 / W ^ 4) := by grw [small_mean]
    _ = _ := by field
  grw [Nat.card_eq_fintype_card, ← Law.pr_exists_le_card_mul_const _ markov]
  refine Law.pr_le_add _ fun Y ⟨π, unrepeated, large⟩ => ?_
  by_contra! ⟨uniform, small⟩
  have bound := sym_sq_jointMoment_le α Y family (K := card ι / W ^ 2) (by positivity) (fun i l => by
    have := (small (i, l)).le
    rw [show size (i, l) Y = _ from ite_eq_left uniform, div_le_iff₀ (by positivity)] at this
    exact this.trans_eq (by field)) unrepeated.1 unrepeated.2
  have half : (card ι : ℝ) ≤ 2 * (B ∪ listColumns π)ᶜ.card := by
    have := Finset.card_union_le B (listColumns π)
    have := card_listColumns_le π
    exact_mod_cast show card ι ≤ 2 * (B ∪ listColumns π)ᶜ.card by rw [Finset.card_compl]; omega
  refine bound.not_gt ?_
  calc card F * (card ι / W ^ 2) ≤ W / 2 * (card ι / W ^ 2) := by gcongr; linarith
    _ = card ι / 2 * (1 / W) := by field
    _ < _ := mul_lt_mul' (by linarith) large (by positivity) (by linarith)

end

/-- The largest power of `q` that is at most the `b`-th root of `N` is large, and is at least the square root of that root. -/
theorem exists_power_near_root {q b : ℕ} (hq : 1 < q) (hb : b ≠ 0) (V₀ : ℕ) :
    ∀ᶠ N in atTop, ∃ J, V₀ ≤ q ^ J ∧ (q ^ J) ^ b ≤ N ∧ N ≤ (q ^ J) ^ (2 * b) := by
  filter_upwards [eventually_gt_atTop ((q ^ b) ^ (V₀ + 1))] with N long
  have base : 1 < q ^ b := Nat.one_lt_pow hb hq
  have many := Nat.le_log_of_pow_le base long.le
  refine ⟨Nat.log (q ^ b) N, le_trans (by omega) (Nat.lt_pow_self hq).le, ?_, (Nat.lt_pow_succ_log_self base N).le.trans ?_⟩
  · rw [pow_right_comm]
    exact Nat.pow_log_le_self _ (by omega)
  · rw [pow_right_comm, pow_mul _ 2, ← pow_mul q _ 2]
    gcongr <;> omega

variable (F : Type) [Field F] [Fintype F] [Bits F] (A : ℕ) (E : Type) [Fintype E]

/-- Unless there is a weak solver, all the entries are uniform at most codes. -/
theorem entries_uniform [DecidableEq E] (hq : 4 ≤ card F) (α : Fˣ) (h : ℕ) {γ : ℝ} (hγ : 0 < γ) : ∀ᶠ X in hard F A,
    ∀ (u : X.Mat → ℝ) (B : Finset X.Col), X.Invariant u B (X.s + 1) → B.card ≤ h →
      ℙ[Y, ¬∀ (i : E) l c c', UniformAt (1 / X.N) 1 (entry α (otherSteps F X.Row X.Col i) u l c c') Y] ≤ γ := by
  classical
  filter_upwards [hard_resize (gowers_uniformity F A hq (h + 2) 3 hγ) 1, of_large (large_one_le_s F A),
    of_large (large_le_length F A 11), of_large (large_length F A (eventually_ge_atTop (card (E × Fˣ))))]
    with X uniform s1 N11 long u B hu few
  let f (p : (E × Fˣ) × X.Col × X.Col) := entry α (otherSteps F X.Row X.Col p.1.1) u p.1.2 p.2.1 p.2.2
  have invariant (p) : ∃ C, X.Invariant (f p) C (11 * X.s) ∧ C.card ≤ h + 2 :=
    ⟨_, (hu.formEntry (isotropic_otherSteps p.1.1) α p.1.2 p.2.1 p.2.2).mono (by linarith),
      by grw [Finset.card_insert_le, Finset.card_insert_le, few]⟩
  have number : card ((E × Fˣ) × X.Col × X.Col) ≤ X.N ^ 3 := by grw [Fintype.card_prod, long, Fintype.card_prod, pow_three]
  have finer : 1 / (X.N : ℝ) ^ 3 ≤ 1 / X.N := one_div_le_one_div_of_le (by linarith) (le_self_pow₀ (by linarith) (by omega))
  refine le_trans (Law.pr_mono _ fun Y fails => ?_) (uniform (11 * X.s) (by linarith) (by grw [N11, pow_one]) _ f (fun _ => 1)
    number invariant)
  simp only [not_forall] at fails
  obtain ⟨i, l, c, c', fails⟩ := fails
  refine ⟨((i, l), c, c'), 1, fun holds => fails ?_⟩
  rw [matrix_one, Matrix.mul_one] at holds
  exact le_trans holds (by grw [← finer])

/-- **Lemma 11.12(c).** On most equivalence classes, the moments of all these lists are below an inverse power of `V`, where `V`
is a fixed small power of `N`. -/
theorem unrepeated_small (hq : 4 ≤ card F) (α : Fˣ) {a : ℕ} (ha : a ≠ 0) : ∃ b : ℕ, ∀ (h V₀ : ℕ) (γ : ℝ), 0 < γ →
    ∀ᶠ X in hard F A, ∃ V : ℕ, V₀ ≤ V ∧ V ^ 2 ≤ X.N ∧ X.N ≤ V ^ b ∧
      ∀ (u : X.Mat → ℝ) (B : Finset X.Col), X.Invariant u B (X.s + 1) → B.card ≤ h → ℙ[Y, ∃ π : Fin 4 → Index F E X.Col,
        IsUnrepeated B π ∧ 1 / V ^ a < sym B (fun Z => jointMoment (signedTerm α (T 1 u)) π Z ^ 2) Y] ≤ γ := by
  classical
  refine ⟨2 * (a * (5 * 11)), fun h V₀ γ hγ => ?_⟩
  obtain ⟨V₁, hV₁⟩ := exists_nat_ge (Nat.card (E × Fˣ) * 6 / γ)
  have root := exists_power_near_root (q := card F) (b := a * (5 * 11)) (by omega) (by omega) (V₀ + V₁ + 2 * card F)
  filter_upwards [entries_uniform F A E hq α h (half_pos hγ), of_large (large_fits F A (card E)),
    of_large (large_length F A (eventually_ge_atTop (2 * (h + 4 * card E)))), of_large (large_length F A root)]
    with X uniform fits room ⟨J, large, lower, upper⟩
  have := fits E (by omega)
  have more : card F ^ J ≤ (card F ^ J) ^ a := Nat.le_self_pow ha _
  refine ⟨card F ^ J, by omega, (Nat.pow_le_pow_right (by omega) (by omega)).trans lower, upper, fun u B hu few => ?_⟩
  have bound := pr_unrepeated_le (E := E) hq α hu ((hu.T 1).family α) (show _ ≤ X.N by omega) (J := J * a)
    (W := ((card F ^ J : ℕ) : ℝ) ^ a) (by rw [Nat.cast_pow, pow_mul])
    (by exact_mod_cast (by omega : 2 * card F ≤ (card F ^ J) ^ a)) (by rw [← pow_mul, ← pow_mul]; exact_mod_cast lower)
  refine bound.trans ((add_le_add (uniform u B hu few) ?_).trans_eq (add_halves γ))
  have : (V₁ : ℝ) ≤ ((card F ^ J : ℕ) : ℝ) ^ a := by exact_mod_cast (by omega : V₁ ≤ (card F ^ J) ^ a)
  rw [← mul_div_assoc, div_le_iff₀ (pow_pos (Nat.cast_pos.2 (by omega)) a)]
  linarith [(div_le_iff₀ hγ).1 (hV₁.trans this)]

end SearchToDecision
