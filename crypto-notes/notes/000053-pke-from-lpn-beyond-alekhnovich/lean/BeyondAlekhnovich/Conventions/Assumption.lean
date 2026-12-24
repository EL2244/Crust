import BeyondAlekhnovich.Conventions.Sums

/-!
# The assumption, in the form in which it is used (Lemma 9.2)

All that the proof asks of LPN is that errors are polynomially rarer for a polynomially longer secret. Since no noise
has to be sampled, there is no need to raise the rate to a power of `1 / 2`.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

/-- LPN(δ) holds for some `δ > 0`. -/
def Assumption : Prop := ∃ δ > 0, LPN δ

/-- Samples may be dropped, and the matrix of an instance may be read as a list of its columns. -/
theorem noisy_indist_of_decisionHard {ι : Type} [Fintype ι] {k m S : ℕ} {η ε : ℝ} (e : ι ↪ Fin m)
    (h : (lpn k m η).DecisionHard S ε) :
    noisy (unif (Fin k → ι → F2)) (bernoulliBits ι η) ≈[S, ε] (unif (Fin k → ι → F2)).prod (unif (ι → F2)) := by
  have samples : (law fun (y : Fin m → F2) i => y (e i)) = unif (ι → F2) :=
    law_of_surjective (.mk' (fun (y : Fin m → F2) i => y (e i)) fun _ _ => rfl) e.injective.surjective_comp_right
  have columns : (law fun (A : Fin m → Fin k → F2) j i => A (e i) j) = unif (Fin k → ι → F2) :=
    law_of_surjective (.mk' (fun (A : Fin m → Fin k → F2) j i => A (e i) j) fun _ _ => rfl) fun T =>
      ⟨Function.extend e (fun i j => T j i) 0, funext₂ fun j i => congrFun (e.injective.extend_apply (fun i j => T j i) 0 i) j⟩
  have errors : ((bernoulliBits (Fin m) η).map fun x i => x (e i)) = bernoulliBits ι η :=
    Law.pi_map_comp (fun _ => bernoulliBit η) e.injective
  let select (p : (Fin m → Fin k → F2) × (Fin m → F2)) := (fun j i => p.1 (e i) j, fun i => p.2 (e i))
  have free : IsProj select := by fun_prop
  have real : noisy (unif (Fin k → ι → F2)) (bernoulliBits ι η) = (unif (Fin m → Fin k → F2)).bind fun A =>
      (unif (Fin k → F2)).bind fun s => (bernoulliBits (Fin m) η).map fun x => select (A, fun i => ∑ j, A i j * s j + x i) := by
    rw [← columns, ← errors, noisy, law_bind]
    refine Law.bind_congr _ fun A => Law.bind_congr _ fun s => (Law.map_map ..).trans (Law.map_congr _ fun x => ?_)
    exact Prod.ext rfl (funext fun i => by simp [select, combine, mul_comm])
  rw [real, ← columns, ← samples]
  exact Indist.map_proj (α := (Fin m → Fin k → F2) × (Fin m → F2)) h free

/-- **Lemma 9.2.** For some constant `σ`, and every `q = n ^ Ω(1)`, polynomially many LPN samples of dimension `q ^ σ`
are pseudorandom at a noise rate of at most `1 / q`. -/
theorem Assumption.lpn (hard : Assumption) :
    ∃ σ ≥ 1, ∀ (q : ℕ → ℕ) (c : ℕ), (∀ᶠ n in atTop, n ≤ q n ^ c) → ∃ η : ℕ → ℝ, (∀ n, 0 ≤ η n ∧ η n ≤ 1 / q n) ∧
      ∀ (ι : ℕ → Type) [∀ n, Fintype (ι n)] [PolyCard ι],
        Hides (fun n => unif (Fin (q n ^ σ) → ι n → F2)) fun n => bernoulliBits (ι n) (η n) := by
  obtain ⟨δ, hδ, hard⟩ := hard
  obtain ⟨σ, hσ⟩ := exists_nat_gt (1 / δ)
  have pos : 0 < σ := Nat.cast_pos.1 (lt_trans (by positivity) hσ)
  rw [div_lt_iff₀ hδ] at hσ
  refine ⟨σ, pos, fun q c large => ⟨fun n => ((q n ^ σ : ℕ) : ℝ) ^ (-δ),
    fun n => ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _, ?_⟩, fun ι _ _ => ?_⟩⟩
  · show ((q n ^ σ : ℕ) : ℝ) ^ (-δ) ≤ 1 / q n
    rcases Nat.eq_zero_or_pos (q n) with zero | hq
    · rw [zero, Nat.zero_pow pos, Nat.cast_zero, Real.zero_rpow (neg_ne_zero.2 (ne_of_gt hδ)), div_zero]
    · rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg _), one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) (by linarith)
  · obtain ⟨b, few⟩ := polyBounded_iff_eventually.1 (PolyCard.card ι)
    have long : ∀ᶠ n in atTop, n ≤ (q n ^ σ) ^ c :=
      large.mono fun n h => h.trans (Nat.pow_le_pow_left (Nat.le_self_pow pos.ne' _) c)
    have atDimension := Level.comp (L := Polynomially) hard
      (fun _ _ _ _ _ h hS hε m hm => Indist.mono (h m (hm.trans hS)) hS hε) long
    refine LooksUniformGiven.of_indist (ρ := fun _ => unif _) fun e => ?_
    filter_upwards [atDimension (b + e), few, eventually_gt_atTop 0] with n h few hn
    have le : n ^ e ≤ n ^ (b + e) := Nat.pow_le_pow_right hn (by omega)
    exact (noisy_indist_of_decisionHard (Fintype.equivFin (ι n)).toEmbedding
      (h _ (few.trans (Nat.pow_le_pow_right hn (by omega))))).mono le (one_div_natCast_le (Nat.pow_pos hn) le)

end BeyondAlekhnovich
