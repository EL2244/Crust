import Nechiporuk.Models
import Nechiporuk.Determinant
import Nechiporuk.PathsAndTriangles
import Nechiporuk.Connectivity.FourLayers
import Nechiporuk.Connectivity.Parameters
import Shared.LinearAlgebra.GrowthTactic

/-!
# Connectivity, matching and singularity (Theorem 8.2 and Corollary 8.3(b))

Each of the three problems has a subfunction that *detects paths*: it lies between nonsingularity and connectivity
(`CycleCovers`). We bound the size of every such function. For part (a), the block strings the arcs of an induced matching
into a single path (`Routing`, `SinglePath`), and the matchings come from a set without progressions (`Behrend`). Parts
(b) and (c) are inherited from the graph with four layers (`FourLayers`).

The paper routes the path through a Beneš network and places the block at random. Here a simpler network does the routing,
and its translates are disjoint blocks. The factor 2^O(√(log k)) absorbs the difference.
-/

noncomputable section

namespace Nechiporuk

open Filter Real

namespace Connectivity

/-! ## The three problems -/

section Problems

variable {L : Type} [Field L] {k : ℕ} (s t : Fin k)

theorem exists_source_and_sink (hk : 2 ≤ k) : ∃ s t : Fin k, s ≠ t ∧ connectivity k = Reaches s t := by
  refine ⟨⟨0, by omega⟩, ⟨k - 1, by omega⟩, Fin.ne_of_val_ne (by dsimp only; omega), funext fun x => propext ?_⟩
  exact ⟨by rintro ⟨⟨s, _⟩, ⟨t, _⟩, ⟨⟩, ⟨⟩, path⟩; exact path, fun path => ⟨_, _, rfl, rfl, path⟩⟩

theorem isSubfunction_matching :
    IsSubfunction (fun x => ∃ σ : Equiv.Perm (Fin k), ∀ u, closeUp s t x (u, σ u)) (perfectMatching k) :=
  ⟨_, isSubstitution_closeUp s t, fun _ => Iff.rfl⟩

theorem isSubfunction_nonsingular : IsSubfunction (Nonsingular L s t) (singular L k)ᶜ :=
  ⟨_, isSubstitution_closeUp s t, fun _ => nonsingular_iff⟩

/-- With cycles, the graph of all possible arcs is itself a network for connectivity. -/
theorem RS_reaches_le : RS (Reaches s t) ≤ Fintype.card (Fin k × Fin k) := by
  let G : Network (Fin k × Fin k) :=
    { Node := Fin k, Edge := Fin k × Fin k, tail := Prod.fst, head := Prod.snd, source := s, sink := t
      label := fun arc => some (arc, true) }
  refine (RS_le (G := G) fun x => ?_).trans_eq (G.size_eq_sum.trans (Fintype.card_eq_sum_ones (α := Fin k × Fin k)).symm)
  refine G.accepts_iff_reachable.trans (congrArg (Relation.ReflTransGen · s t) ?_).to_iff
  ext u w
  exact ⟨by rintro ⟨_, arc, rfl, rfl⟩; exact arc, fun arc => ⟨(u, w), arc, rfl, rfl⟩⟩

end Problems

/-! ## What is inherited from Theorems 7.1 and 8.1 -/

/-- Theorem 8.1, for layers whose width is a constant fraction of `k`. -/
theorem four_layers_are_hard (K : Type) [Field K] {k w : ℕ} (large : 100 ≤ w) (hk : k ≤ 9 * w) :
    1 / 5000 * (k : ℝ) ^ (5 / 2 : ℝ) ≤ AP K (somePath w)ᶜ ∧ 1 / 5000 * (k : ℝ) ^ (5 / 2 : ℝ) ≤ NBP (oddPaths w) := by
  obtain ⟨no_path, odd_paths⟩ := systems_paths_and_triangles K w (by omega)
  have hw : (100 : ℝ) ≤ w := by exact_mod_cast large
  have w0 : (0 : ℝ) < w := by linarith
  refine ⟨le_trans ?_ (no_path _ (.tail _ (.head _))),
    le_trans (five_halves_le large hk (by nlinarith only [hw]) w0 (by linarith)) odd_paths⟩
  refine (five_halves_le large hk (half_le_self (sq_nonneg _)) w0 (by linarith)).trans_eq ?_
  rw [edgesNeeded, mul_div_assoc, sqrt_eq_rpow, ← rpow_natCast, ← rpow_sub w0]
  norm_num

/-- Over F₂, a program that tests for nonsingularity has the determinant as its value, so Theorem 7.1 applies. -/
theorem le_ParityBP_singular {k : ℕ} (hk : 200 ≤ k) : 1 / 5000 * (k : ℝ) ^ (5 / 2 : ℝ) ≤ ParityBP (singular (ZMod 2) k) := by
  have same : ∀ a b : ZMod 2, (a ≠ 0 ↔ b ≠ 0) → a = b := by decide
  rw [← ParityBP_compl, ← AP_two_eq_ParityBP]
  refine le_AP fun P computes => le_trans ?_ (determinant_exactly _ k P (by omega) (.inl fun x => same _ _ (computes x)))
  have half : (1 : ℝ) ≤ (k / 2 : ℕ) := Nat.one_le_cast.2 (by omega)
  have bound := five_halves_le (k := k) (w := k / 2) (r := 2 * (k / 2 : ℕ) - 1) (by omega) (by omega)
    (half_le_self (sq_nonneg _)) (by linarith) (by linarith)
  exact bound.trans <| mul_le_mul_of_nonneg_right (Nat.cast_le.2 (k.div_le_self 2)) <|
    nonneg_of_mul_nonneg_right (le_trans (by positivity) bound) (by linarith)

end Connectivity

open Connectivity

/-! ## The theorems -/

/-- **Theorem 8.2(a).** -/
theorem connectivity_is_hard : ConnectivityIsHard := by
  refine ⟨17, ?_⟩
  filter_upwards [eventually_ge_atTop 2, show ∀ᶠ k : ℕ in atTop, 6 ≤ √(logb 2 k) by growth] with k hk large K L _ _
  obtain ⟨s, t, ne, reaches⟩ := exists_source_and_sink hk
  have bound {g} (h : DetectsPaths L s t g) : (k : ℝ) ^ (5 / 2 : ℝ) / 2 ^ (17 * √(logb 2 k)) ≤ AP K g := by
    simpa only [Fintype.card_fin] using h.le_AP (K := K) ne (by rwa [Fintype.card_fin])
  simp only [List.forall_mem_cons, reaches]
  exact ⟨bound detectsPaths_reaches,
    (bound detectsPaths_matching).trans (Nat.cast_le.2 ((isSubfunction_matching s t).AP_le K)),
    (bound detectsPaths_nonsingular).trans (Nat.cast_le.2 ((isSubfunction_nonsingular s t).AP_le K)), by simp⟩

/-- **Theorem 8.2(b) and (c).** -/
theorem non_connectivity_is_hard : NonConnectivityIsHard := by
  refine ⟨1 / 5000, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 500] with k hk K _
  obtain ⟨s, t, ne, reaches⟩ := exists_source_and_sink (k := k) (by omega)
  have room : 2 + 4 * (k / 5) ≤ Fintype.card (Fin k) := by rw [Fintype.card_fin]; omega
  have four_layers (K : Type) [Field K] := four_layers_are_hard K (k := k) (w := k / 5) (by omega) (by omega)
  -- The existence of a path through four layers is a subfunction of each of the three problems,
  have in_connectivity := reaches ▸ detectsPaths_reaches.somePath ne room
  have in_matching := (detectsPaths_matching.somePath ne room).trans (isSubfunction_matching s t)
  have in_nonsingular := (detectsPaths_nonsingular.somePath ne room).trans (isSubfunction_nonsingular s t)
  -- so their complements are as hard as the absence of such a path.
  have hard (K : Type) [Field K] {f : BooleanFunction (Fin k × Fin k)} (h : IsSubfunction (somePath (k / 5)) f) :
      1 / 5000 * (k : ℝ) ^ (5 / 2 : ℝ) ≤ AP K fᶜ :=
    (four_layers K).1.trans (Nat.cast_le.2 (h.compl.AP_le K))
  simp only [List.forall_mem_cons]
  refine ⟨hard K in_connectivity, hard K in_matching, by simpa only [compl_compl] using hard K in_nonsingular, ?_, ?_, ?_,
    le_ParityBP_singular (by omega), by simp⟩
  · exact (four_layers K).2.trans
      (Nat.cast_le.2 ((oddPaths_isSubfunction ne room).trans (isSubfunction_nonsingular s t)).NBP_le)
  · simpa only [AP_two_eq_ParityBP, ParityBP_compl] using hard (ZMod 2) in_connectivity
  · simpa only [AP_two_eq_ParityBP, ParityBP_compl] using hard (ZMod 2) in_matching

/-- **Corollary 8.3(b).** -/
theorem cycles_help_connectivity : CyclesHelpConnectivity := by
  intro ε hε
  obtain ⟨C, hard⟩ := connectivity_is_hard
  have loss : ∀ᶠ k : ℕ in atTop, (2 : ℝ) ^ (C * √(logb 2 k)) ≤ (k : ℝ) ^ (2 * ε) := by growth
  filter_upwards [hard, loss, eventually_ge_atTop 2] with k hard loss hk K _
  have k0 : (0 : ℝ) < k := by positivity
  have lower (K : Type) [Field K] : (numVariables (connectivity k) : ℝ) ^ (5 / 4 - ε) ≤ AP K (connectivity k) :=
    calc _ = (k : ℝ) ^ (5 / 2 : ℝ) / (k : ℝ) ^ (2 * ε) := by
          rw [numVariables, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_rpow k0.le k0.le, ← rpow_add k0,
            ← rpow_sub k0]
          congr 1
          ring
      _ ≤ (k : ℝ) ^ (5 / 2 : ℝ) / 2 ^ (C * √(logb 2 k)) := by gcongr
      _ ≤ _ := hard K K _ (.head _)
  obtain ⟨s, t, -, reaches⟩ := exists_source_and_sink hk
  exact ⟨Nat.cast_le.2 (reaches ▸ RS_reaches_le s t), (lower ℚ).trans (Nat.cast_le.2 (AP_rat_le_NBP _)), lower K⟩

end Nechiporuk
