import Vrf.Vole.Statement.Sharp
import Vrf.Vole.Sound.Proof.Short
import Vrf.Vole.Sound.Proof.CallsNodes
/-! # Theorems 1 and 2 against classical queries -/
noncomputable section
namespace Vrf.Vole
open Classical Common Sound Fintype

theorem LeanForm.plain (F : LeanForm) : Plain F.ops.T := fun σ c op => ⟨F.noDraw_regrow σ c op, fun _ h => F.regrow_nodes σ c op h⟩
theorem Whole.plain (F : Whole) : Plain F.ops.T := fun σ c op => ⟨F.noDraw_regrow σ c op, fun _ h => F.regrow_nodes σ c op h⟩
theorem wholeSharpAt (F : Whole) (μ : Ending F.X) (St W K : Type) (U : Outer (S := F.S) F.R St W K) (ε M : ℝ) (D : F.R.Doom ε) (ok : μ.Ok (S := F.S) F.R)
    (inj : Function.Injective F.G.lift) (gr : F.R.Graded (F.dm + 1)) (bo : F.R.Boolean) (rd : U.Reads D) (ca : U.Carries)
    (hM : 0 < M) (nm : F.z.binds ∨ F.sa.Room M) (hD : M ≤ card F.z.D) (hC : M ≤ card F.Com) :
    (F.systemAt μ U).Extracts Pt.law fun q n m =>
      nc F.R q n m * roundErr F.S F.z (card F.G.Chal) ε + 7 * (q + (n + m) * nv F.S F.R) ^ 2 / M := by
  intro G α RG E Y q n m fit
  have ch : (∀ s u, Law.Calls isChal ((F.systemAt μ U).simulate s u) (2 * F.R.more + 4)) ∧
      ∀ s π, Law.Calls isChal ((F.systemAt μ U).verify s π) (2 * F.R.more + 6) := by
    unfold Whole.systemAt Whole.fakerAt wholeFaker; exact chal_at (κ := binding F.sa M 0 μ) F.plain
  refine (extracts_at (D := D) (n := rfl) (sh := fun _ => True) (op := fun _ => .pure []) (pa := fun _ _ _ _ => []) ok
    (fun N => by unfold Whole.systemAt Whole.fakerAt wholeFaker; exact spec_at ca) (endLawful.2 F μ _ _ _ U) ch.1 ch.2
    (fun _ _ _ => rfl) F.plain inj gr bo rd hM nm hD hC G α RG E Y q n m fit).trans (le_of_eq ?_)
  simp only [nc, add_mul (n : ℝ), add_assoc]; push_cast; rfl
theorem leanSharpAt (F : LeanForm) (μ : Ending F.X) (St W K : Type) (U : Outer (S := F.S) F.R St W K) (ε M : ℝ) (D : F.R.Doom ε) (ok : μ.Ok (S := F.S) F.R)
    (inj : Function.Injective F.G.lift) (gr : F.R.Graded (F.dm + 1)) (bo : F.R.Boolean) (rd : U.Reads D) (ca : U.Carries)
    (hM : 0 < M) (nm : F.z.binds ∨ F.sa.Room M) (hD : M ≤ card F.z.D) (hC : M ≤ card F.Com) :
    (F.systemAt μ U).Extracts Pt.law fun q n m =>
      nc F.R q n m * roundErr F.S F.z (card F.G.Chal) ε + 7 * (q + (n + m) * nv F.S F.R) ^ 2 / M := by
  intro G α RG E Y q n m fit
  have ch : (∀ s u, Law.Calls isChal ((F.systemAt μ U).simulate s u) (2 * F.R.more + 4)) ∧
      ∀ s π, Law.Calls isChal ((F.systemAt μ U).verify s π) (2 * F.R.more + 6) :=
    chal_at (κ := binding F.sa M 0 μ) F.plain
  refine (extracts_at (D := D) (n := rfl) (sh := fun _ => True) (op := fun _ => .pure fun _ => 0) (pa := fun _ _ _ _ => []) ok
    (fun _ => spec_at ca) (endLawful.1 F μ _ _ _ U) ch.1 ch.2 (fun _ _ _ => rfl) F.plain inj gr bo rd hM nm hD hC
    G α RG E Y q n m fit).trans (le_of_eq ?_)
  simp only [nc, add_mul (n : ℝ), add_assoc]; push_cast; rfl
theorem soundSharpAt (F : LeanForm) (μ : Ending F.X) (St W K : Type) (U : Outer (S := F.S) F.R St W K) (ε M : ℝ) (D : F.R.Doom ε) (x : Fin F.G.τ → ℕ)
    (ok : μ.Ok (S := F.S) F.R) (inj : Function.Injective F.G.lift) (gr : F.R.Graded (F.dm + 1)) (dm : U.Dooms D) (ca : U.Carries)
    (hH : card F.Head = 128) (hC : 2 ^ 136 ≤ card F.Com) (hτ : F.G.τ ≤ 32) (hn : ∀ i, F.G.n i < 64)
    (hx : ∀ i, Margin (2 ^ (F.G.n i + 1)) (card F.Com) (x i)) (hM : 0 < M) (nm : F.z.binds ∨ F.sa.Room M) (hD : M ≤ card F.z.D) :
    (F.systemAt μ U).SimSound Pt.law fun q n m => let N : ℝ := q + (n + m) * nv F.S F.R
      nc F.R q n m * roundErr F.S F.z (∏ i, (2 ^ (F.G.n i + 1) + 2 * x i)) ε + N / 2 ^ 134 + 6 * N ^ 2 / M := by
  intro G α RG E Y q n m fit
  have ch : (∀ s u, Law.Calls isChal ((F.systemAt μ U).simulate s u) (2 * F.R.more + 4)) ∧
      ∀ s π, Law.Calls isChal ((F.systemAt μ U).verify s π) (2 * F.R.more + 6) :=
    chal_at (κ := binding F.sa M 0 μ) F.plain
  refine (sound_at (x := fun i => x i) (D := D) F.plain ok (spec_at ca) ((F.smallAt μ).lawfulAt μ _
    (fun σ π => ((F.smallAt μ).labels σ π).2) U _ _ _ _ (le_nv_sub F.S F.R (k := 1) (by omega)) (le_np F.S F.R F.z)) ch.1 ch.2 inj gr dm hH hC hτ
    (fun i => ⟨hn i, (hx i).1, (hx i).2.trans_eq (by rw [← Real.rpow_intCast]; norm_num)⟩) hM nm hD G α RG E Y q n m fit).trans ?_
  have he := roundErr_nonneg F.S F.z (∏ i, (2 ^ (F.G.n i + 1) + 2 * x i)) ε
  simp only [nc]
  split
  · positivity
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ‹_›
  have h16 := sixteen_le_nv F.S F.R
  rw [Nat.cast_sub (by omega)]
  have hv : (16 : ℝ) ≤ nv F.S F.R := by exact_mod_cast h16
  generalize (nv F.S F.R : ℝ) = v at hv ⊢
  have hn : (0 : ℝ) ≤ n := by positivity
  have hq : (0 : ℝ) ≤ q := by positivity
  push_cast
  have a : (0 : ℝ) ≤ q + n * (v - 1) + m * (v - 1) := by nlinarith
  have b : (q : ℝ) + n * (v - 1) + m * (v - 1) + 1 ≤ q + (n + m) * v := by nlinarith
  generalize (q : ℝ) + n * (v - 1) + m * (v - 1) = A at a b ⊢
  generalize (q : ℝ) + (n + m) * v = N at b ⊢
  have d : 6 * A ^ 2 / M ≤ 6 * N ^ 2 / M := by gcongr; linarith
  have f : (A + 1) / 2 ^ 134 ≤ N / 2 ^ 134 := by gcongr
  linarith
theorem wholeExtractsSharp : WholeExtractsSharp := fun F St W K U ε M D => wholeSharpAt F .plain St W K U ε M D trivial
theorem leanExtractsSharp : LeanExtractsSharp := fun F St W K U ε M D => leanSharpAt F .plain St W K U ε M D trivial
theorem leanSoundSharp : LeanSoundSharp := fun F St W K U ε M D x => soundSharpAt F .plain St W K U ε M D x trivial
theorem nc_le (S : Shape) (R : Rel S.K S.Wit S.Pad) (q n m : ℕ) : nc R q n m ≤ q + (n + m) * nv S R := by
  have : q + n * (2 * R.more + 4) + m * (2 * R.more + 6) ≤ q + (n + m) * nv S R := by
    rw [add_mul, add_assoc]; gcongr <;> (unfold nv; omega)
  unfold nc; exact_mod_cast this
theorem wholeEndExtracts : WholeEndExtracts := fun F μ St W K U ε M D ok inj gr bo rd ca hM nm hD hC G α RG E Y q n m fit =>
  (wholeSharpAt F μ St W K U ε M D ok inj gr bo rd ca hM nm hD hC G α RG E Y q n m fit).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right (nc_le F.S F.R q n m) (roundErr_nonneg ..)) _)
theorem leanEndExtracts : LeanEndExtracts := fun F μ St W K U ε M D ok inj gr bo rd ca hM nm hD hC G α RG E Y q n m fit =>
  (leanSharpAt F μ St W K U ε M D ok inj gr bo rd ca hM nm hD hC G α RG E Y q n m fit).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right (nc_le F.S F.R q n m) (roundErr_nonneg ..)) _)
theorem leanEndSound : LeanEndSound := by
  intro F μ St W K U ε M D x ok inj gr dm ca hH hC hτ hn hx hM nm hD G α RG E Y q n m fit
  refine (soundSharpAt F μ St W K U ε M D x ok inj gr dm ca hH hC hτ hn hx hM nm hD G α RG E Y q n m fit).trans ?_
  have a := mul_le_mul_of_nonneg_right (nc_le F.S F.R q n m) (roundErr_nonneg F.S F.z (∏ i, (2 ^ (F.G.n i + 1) + 2 * x i)) ε)
  simp only
  have h0 : (0 : ℝ) ≤ q + (n + m) * nv F.S F.R := by positivity
  generalize (q : ℝ) + (n + m) * nv F.S F.R = N at a h0 ⊢
  have d : 6 * N ^ 2 / M ≤ 7 * N ^ 2 / M := by gcongr; norm_num
  have f : N / 2 ^ 134 ≤ N * (1.02 / 2 ^ 134) := by rw [← mul_div_assoc]; gcongr; linarith
  linarith
theorem wholeExtracts : WholeExtracts := fun F St W K U ε M D => wholeEndExtracts F .plain St W K U ε M D trivial
theorem leanExtracts : LeanExtracts := fun F St W K U ε M D => leanEndExtracts F .plain St W K U ε M D trivial
theorem leanSound : LeanSound := fun F St W K U ε M D x a b c d e f g h i j k l _ =>
  leanEndSound F .plain St W K U ε M D x trivial a b c d e f g h i j k l
theorem endPlain : EndPlain := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
end Vrf.Vole
