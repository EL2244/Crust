import Vrf.Lattice.Proof.Walk.Ends
/-! # Lemma 6: the walk as specified against the exact walk -/
noncomputable section
namespace Vrf.Lattice.Walk
open Classical Common Vrf.Core Vrf.Streams Streams Finset
variable {P : Params}

/-- The coefficient of the move that a step makes. -/
def sign (I : ℤ) : Step → SignType
  | .away => if 0 ≤ I then 1 else -1
  | .back => if 0 ≤ I then -1 else 1
  | .drop => 0
theorem walk_eq {C : Type} (f : C → ℕ) (rule : Rule) (S : Secrets P) (ch : Fin P.T → ℤ) (u : Fin P.T → C) (y : State P) :
    walk rule S ch (fun j => f (u j)) y = Math.Edges.walkOn (move S)
      (fun j y k => sign (inner y (move S j)) (rule S.norm (inner y (move S j)) (f k))) (ch · ≠ 0) y u := by
  unfold walk Math.Edges.walkOn
  congr 1
  funext y j
  by_cases h : ch j = 0
  · simp [h]
  · rw [if_neg h, if_pos (by simpa using h)]
    dsimp only
    have : ∀ x : Step, x = .away ∨ x = .back ∨ x = .drop := fun x => by cases x <;> simp
    obtain e | e | e := this (rule S.norm (inner y (move S j)) (f (u j))) <;> by_cases i : 0 ≤ inner y (move S j) <;>
      simp [e, sign, i, sub_eq_add_neg]
theorem g_eq (N I n : ℤ) : g P N I n = Math.Edges.g P.S N I n := by simp [g, Math.Edges.g, Math.Edges.wt]
theorem away_eq (N I : ℤ) : away P N I = Math.Edges.awayCut P.S N I := by simp only [away, Math.Edges.awayCut, g_eq]
theorem back_eq (N I : ℤ) : back P N I = Math.Edges.backCut P.S N I := by
  simp only [back, Math.Edges.backCut, g_eq, away_eq]
  congr 1; norm_cast
theorem precise {rule : Rule} (h : Precise P rule) (N I : ℤ) : Math.Edges.Precise P.S N P.μ I (2⁻¹ ^ (8 * P.coin - 14))
    (256 ^ P.coin) fun k => sign I (rule N I k) := fun k => by
  obtain ⟨u, a, b, h1, h2, h3, e⟩ := h N I k
  refine ⟨u, a, b, by simpa using h1, away_eq N I ▸ h2, back_eq N I ▸ h3, ?_⟩
  simp only [e, Step.of, Math.Edges.decision]
  split_ifs <;> simp_all [sign]

theorem coins_eq : (each P.T fun _ => anyWord P.coin) = (unif (Fin P.T → Fin (256 ^ P.coin))).map fun u j => (u j).val := by
  rw [anyWord, each_map, ← Subgaussian.pi_eq_each, ← TableGauss.indep_eq_pi, TableGauss.indep_unif]
theorem walk_close (h : Fits P) {rule : Rule} (pre : Precise P rule) {S : Secrets P} (s : S.Short P.a)
    (w : S.s0.inner S.s0 = P.weight) (wide : 2 * P.var ≤ 5 * (P.κ + P.weight)) (ch y) :
    statDist ((each P.T fun _ => anyWord P.coin).map fun u => walk rule S ch u y) (exactWalk S ch y) ≤
      P.T * (5 * 2⁻¹ ^ (8 * P.coin - 14) + 2 / 256 ^ P.coin + 3 / 2 ^ 165) := by
  have m := moves h s
  have n : ((P.κ + P.weight) * (P.L1.Λ * P.L2.Λ) : ℝ) ≤ S.norm := by have := le_norm S; rw [w] at this; exact_mod_cast this
  have v : (2 * P.var : ℝ) ≤ 5 * (P.κ + P.weight) := by exact_mod_cast wide
  have c := (Math.Edges.cut P.S S.norm 0 (space h).pos m.pos).2.2.2 (by
    have := mul_le_mul_of_nonneg_right v (by positivity : (0 : ℝ) ≤ P.L1.Λ * P.L2.Λ)
    rw [Params.S]; push_cast; linarith)
  rw [coins_eq, PMF.map_comp]
  have := Math.Edges.walkOn_close (space h) m (fun j y => precise pre S.norm (inner y (move S j))) (ch · ≠ 0) y
  refine (le_of_eq ?_).trans (this.trans ?_)
  · congr 2; funext u; exact walk_eq Fin.val ..
  · have : (#{j | decide (ch j ≠ 0) = true} : ℝ) ≤ P.T := by exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin _)
    push_cast
    gcongr
    exact (mul_le_mul_of_nonneg_left c (by norm_num)).trans_eq (by ring)

theorem precision_of (h : Fits P) (wide : 2 * P.var ≤ 5 * (P.κ + P.weight)) {η e : ℝ} (c : Draw.Close P η)
    (n : η + P.T * (5 * 2⁻¹ ^ (8 * P.coin - 14) + 2 / 256 ^ P.coin + 3 / 2 ^ 165) ≤ 2⁻¹ ^ e) : Precision P e :=
  ⟨_, _, n, c, fun _ pre _ s w => walk_close h pre s w wide⟩
theorem le_tenth {x e : ℝ} {k : ℕ} (he : e = k / 10) (h : x ^ 10 ≤ 2⁻¹ ^ k) : x ≤ 2⁻¹ ^ e := by
  refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) (h.trans_eq ?_)
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), he]; congr 1; push_cast; ring
set_option exponentiation.threshold 2000 in
theorem precision_sets : Precision cat1 103.1 ∧ Precision cat3 102.3 ∧ Precision cat5 102 ∧ Precision tight 135 :=
  ⟨precision_of fits_sets.1 (by decide) Draw.Main.sets.1 (le_tenth (k := 1031) (by norm_num) (by norm_num [cat1])),
    precision_of fits_sets.2.1 (by decide) Draw.Main.sets.2.1 (le_tenth (k := 1023) (by norm_num) (by norm_num [cat3])),
    precision_of fits_sets.2.2.1 (by decide) Draw.Main.sets.2.2.1 (le_tenth (k := 1020) (by norm_num) (by norm_num [cat5])),
    precision_of fits_sets.2.2.2 (by decide) Draw.Main.sets.2.2.2 (le_tenth (k := 1350) (by norm_num) (by norm_num [tight, cat1]))⟩
end Vrf.Lattice.Walk
