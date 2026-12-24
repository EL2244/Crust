import Shared.Probability.Basic
import Shared.Probability.Birthday
import Shared.Probability.Coupling
import Shared.LinearAlgebra.Estimates
import Shared.LinearAlgebra.Numerical

/-!
# Planting the marked names (Lemma 7.4)

A shuffled table may be replaced by one in which each row has two candidate names, an unmarked one and a marked one, and chooses
the marked one independently with a small probability. The replacement costs a factor of 3 for each marked name. The spare names
are there to make it possible.
-/

noncomputable section
namespace SmallMemory
open Finset
variable {Vertex Index Name : Type} [Fintype Index] [Fintype Name] [Nonempty (Index ↪ Name)]

open Real in
theorem one_le_three_pow_mul {m I : ℕ} (few : 20 * m ≤ I) (I0 : 0 < I) : (1 : ℝ) ≤ 3 ^ m * (1 - m / I) ^ I := by
  have I0 : (0 : ℝ) < I := by exact_mod_cast I0
  have p0 : (0 : ℝ) ≤ m / I := by positivity
  have p1 : (m / I : ℝ) ≤ 1 / 20 := by rw [div_le_iff₀ I0]; linarith [show (20 * m : ℝ) ≤ I by exact_mod_cast few]
  have three : exp (21 / 20) ≤ 3 := by numerical
  have one : exp (-(21 / 20) * (m / I)) ≤ 1 - m / I := (exp_le_exp.2 (by nlinarith)).trans (exp_neg_sub_sq_le_one_sub (by linarith))
  calc (1 : ℝ) = exp (21 / 20) ^ m * exp (-(21 / 20) * (m / I)) ^ I := by
        rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_zero]
        congr 1
        field_simp
        ring
    _ ≤ _ := by gcongr

/-- Placing `ℓ` marked names freely and the others injectively gives fewer tables than there are injections. -/
theorem pow_mul_descFactorial_le {ℓ m I K : ℕ} (hℓ : ℓ ≤ m) (hI : ℓ ≤ I) (spare : I + m ≤ K) :
    (K - m).descFactorial (I - ℓ) * I ^ ℓ ≤ K.descFactorial I := by
  rw [← Nat.descFactorial_mul_descFactorial hI]
  exact Nat.mul_le_mul (Nat.descFactorial_le _ (by omega))
    ((Nat.pow_le_pow_left (by omega) ℓ).trans (Nat.pow_sub_le_descFactorial K ℓ))

/-- **Lemma 7.4**, for one table. Row `i` has the candidates `g i false`, from a uniform injection into the unmarked names, and
`g i true`, a uniform marked name. -/
theorem exists_planting [Nonempty Index] (marked : Finset Name) (spare : Fintype.card Index + #marked ≤ Fintype.card Name)
    (few : 20 * #marked ≤ Fintype.card Index) :
    ∃ candidates : Law (Index → Bool → Name), (∀ g ∈ candidates.support, ∀ i, g i false ∉ marked) ∧
      ∀ π, (law fun π : Index ↪ Name => ⇑π).mass π ≤ 3 ^ #marked *
        (candidates.bind fun g => ((coin (#marked / Fintype.card Index)).iid Index).map fun β i => g i (β i)).mass π := by
  classical
  have card_unmarked : Fintype.card {a // a ∉ marked} = Fintype.card Name - #marked := by simp [Fintype.card_subtype_compl]
  obtain ⟨x⟩ : Nonempty (Index ↪ {a // a ∉ marked}) := Function.Embedding.nonempty_of_card_le (by omega)
  obtain ⟨κ, hκ⟩ : ∃ κ : Law Name, ∀ a ∈ marked, κ.mass a = 1 / #marked := by
    rcases marked.eq_empty_or_nonempty with rfl | h
    · exact ⟨.pure (x (Classical.arbitrary _)), by simp⟩
    · exact ⟨unifOn marked h, fun a ha => by simp [mass_unifOn, ha]⟩
  let both := (unif (Equiv.Perm {a // a ∉ marked})).prod (κ.iid Index)
  refine ⟨both.map fun c i b => if b then c.2 i else c.1 (x i), ?_, fun π => ?_⟩
  · intro g hg i
    obtain ⟨c, -, rfl⟩ := Law.mem_support_map.1 hg
    exact (c.1 (x i)).2
  by_cases hπ : π ∈ (law fun π : Index ↪ Name => ⇑π).support
  case neg => exact (Law.mass_eq_zero hπ).trans_le (mul_nonneg (pow_nonneg (by norm_num) _) (Law.mass_nonneg _ _))
  obtain ⟨π, rfl⟩ := mem_support_law.1 hπ
  let S : Finset Index := {i | π i ∈ marked}
  have hℓ : #S ≤ #marked := card_le_card_of_injOn π (fun i hi => by simpa [S] using hi) π.injective.injOn
  have hI : #S ≤ Fintype.card Index := card_le_univ S
  have I0 : (0 : ℝ) < Fintype.card Index := by exact_mod_cast Fintype.card_pos
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = #marked / Fintype.card Index := ⟨_, rfl⟩
  have p0 : 0 ≤ p := hp ▸ div_nonneg (Nat.cast_nonneg _) I0.le
  have p1 : p ≤ 1 := hp ▸ (div_le_one I0).2 (by exact_mod_cast (by omega))
  -- The planted table is `π` if the bits pick the rows `S`, and both kinds of candidates agree with `π`.
  have unmarked := pr_perm_forall_eq (x := fun i : {i // i ∉ S} => x i)
    (y := fun i => (⟨π i, by simpa [S] using i.2⟩ : {a // a ∉ marked})) (x.injective.comp Subtype.val_injective)
    fun i j h => Subtype.ext (π.injective (congrArg Subtype.val h))
  rw [card_unmarked, show Fintype.card {i // i ∉ S} = Fintype.card Index - #S by simp [Fintype.card_subtype_compl]] at unmarked
  have planted : ((κ.iid Index).pr fun c => ∀ i ∈ S, c i = π i) * p ^ #S = (1 / Fintype.card Index) ^ #S := by
    rw [Law.pr_pi_forall_mem _ S fun i a => a = π i, ← prod_const, ← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    have mem : π i ∈ marked := by simpa [S] using hi
    have : (#marked : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 ⟨_, mem⟩).ne'
    rw [← Law.mass_def, hκ _ mem, hp]
    field_simp
  have bits : p ^ #S * (1 - p) ^ Fintype.card Index ≤ ((coin p).iid Index).mass fun i => i ∈ S := by
    simp only [Law.mass_pi, mass_coin p0 p1, decide_eq_true_eq, prod_ite, prod_const, filter_mem_eq_inter, univ_inter]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by linarith) (by linarith) (card_le_univ _)) (pow_nonneg p0 _)
  have count := pow_mul_descFactorial_le hℓ hI spare
  have pos : 0 < (Fintype.card Name - #marked).descFactorial (Fintype.card Index - #S) := Nat.descFactorial_pos.2 (by omega)
  generalize (Fintype.card Name - #marked).descFactorial (Fintype.card Index - #S) = d at unmarked count pos
  have d0 : (0 : ℝ) < d := by exact_mod_cast pos
  calc (law fun π : Index ↪ Name => ⇑π).mass π = 1 / (Fintype.card Name).descFactorial (Fintype.card Index) := by
        rw [law, Law.mass_map_of_injective _ DFunLike.coe_injective, mass_unif, Fintype.card_embedding_eq]
    _ ≤ 1 / d * (1 / Fintype.card Index) ^ #S := by
        rw [one_div_pow, one_div_mul_one_div]
        exact one_div_le_one_div_of_le (mul_pos d0 (pow_pos I0 _)) (by exact_mod_cast count)
    _ ≤ 3 ^ #marked * (1 - p) ^ Fintype.card Index * (1 / d * (1 / Fintype.card Index) ^ #S) :=
        le_mul_of_one_le_left (mul_pos (one_div_pos.2 d0) (pow_pos (one_div_pos.2 I0) _)).le
          (hp ▸ one_le_three_pow_mul few Fintype.card_pos)
    _ = 3 ^ #marked * (1 / d * ((κ.iid Index).pr fun c => ∀ i ∈ S, c i = π i) * (p ^ #S * (1 - p) ^ Fintype.card Index)) := by
        rw [← planted]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left bits
          (mul_nonneg (one_div_pos.2 d0).le (Law.pr_nonneg _ _))).trans ?_) (pow_nonneg (by norm_num) _)
        rw [← unmarked, Law.mass_def, ← Law.pr_prod_and, ← Law.pr_prod_and, ← hp]
        refine (both.prod ((coin p).iid Index)).pr_mono
          (E' := fun c => (fun i => if c.2 i then c.1.2 i else c.1.1 (x i)) = ⇑π) fun c h => funext fun i => ?_
        by_cases hi : i ∈ S
        · simp [h.2, hi, h.1.2 i hi]
        · simp [h.2, hi, h.1.1 ⟨i, hi⟩]

/-- **Planting in all the tables of a level.** -/
theorem exists_planting_all [Fintype Vertex] [Nonempty Index] (marked : Vertex → Finset Name)
    (spare : ∀ u, Fintype.card Index + #(marked u) ≤ Fintype.card Name) (few : ∀ u, 20 * #(marked u) ≤ Fintype.card Index) :
    ∃ candidates : Law (Vertex → Index → Bool → Name), (∀ g ∈ candidates.support, ∀ u i, g u i false ∉ marked u) ∧
      ∀ F : (Vertex → Index → Name) → ℝ, (∀ π, 0 ≤ F π) →
        ((unif (Vertex → (Index ↪ Name))).ex fun π => F fun u => π u) ≤ 3 ^ (∑ u, #(marked u)) *
          candidates.ex fun g => (Law.pi fun ρ : Vertex × Index => coin (#(marked ρ.1) / Fintype.card Index)).ex fun β =>
            F fun u i => g u i (β (u, i)) := by
  choose candidates avoids dominates using fun u => exists_planting (marked u) (spare u) (few u)
  refine ⟨Law.pi candidates, fun g hg u => avoids u _ (Law.mem_support_pi.1 hg u), fun F F0 => ?_⟩
  have := Law.ex_le_mul_ex_of_mass_le (c := 3 ^ ∑ u, #(marked u)) (μ := Law.pi fun _ : Vertex => law fun π : Index ↪ Name => ⇑π)
    (ν := Law.pi fun u => (candidates u).bind fun g =>
      ((coin (#(marked u) / Fintype.card Index)).iid Index).map fun β i => g i (β i)) (fun π => by
      rw [Law.mass_pi, Law.mass_pi, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
      exact prod_le_prod₀ (fun _ _ => Law.mass_nonneg _ _) fun u _ => dominates u _) F0
  rw [← law_pi_eq_pi, Law.pi_bind] at this
  simpa only [Law.pi_map, Law.pi_uncurry (ι := Vertex), Law.ex_bind, Law.ex_map, ex_law] using this

end SmallMemory
