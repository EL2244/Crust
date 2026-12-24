import Mathlib
import Foundations.Prob.Hits
import Foundations.Prob.Part
import Foundations.Extra

/-! # Random assignments of columns

The two uses of the covering lemma (Lemma 12.14) in Section 18.4. The first gives each product its own partition of the
columns, so that products can be merged (`exists_parts`). The second gives the rule of Theorem 18.17, whose windows are
disjoint at one point and overlap at distinct copies (`exists_systems`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys.Node

open Finset

/-- Given at most `2 ^ a` patterns, each of which prescribes values at distinct points, there exist `K` maps
such that each pattern is matched by at least `t` of the maps. -/
theorem exists_universal {Θ D R Z : Type} [Fintype Θ] [Finite D] [Fintype R] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (d : Θ → R → D) (hd : ∀ θ, Function.Injective (d θ)) (z : Θ → R → Z) {a t K : ℕ}
    (hΘ : Fintype.card Θ ≤ 2 ^ a) (hK : 2 * Fintype.card Z ^ Fintype.card R * (a + t + 1) ≤ K) :
    ∃ e : Fin K → D → Z, ∀ θ, ∃ T : Finset (Fin K), #T = t ∧ ∀ k ∈ T, ∀ ρ, e k (d θ ρ) = z θ ρ := by
  classical
  have shown (θ : Θ) : 1 / ((Fintype.card Z ^ Fintype.card R : ℕ) : ℝ) ≤
      (unif (D → Z)).pr fun f => (fun ρ => f (d θ ρ)) = z θ := by
    rw [pr_eq_of_unif (law_restrict (hd θ)), Fintype.card_fun]
  have few (θ : Θ) : Rare (1 + a) fun e : Fin K → D → Z => #{k | (fun ρ => e k (d θ ρ)) = z θ} ≤ t :=
    rare_card_le (E := fun f : D → Z => (fun ρ => f (d θ ρ)) = z θ) (pow_pos Fintype.card_pos _) (shown θ)
      (by rwa [Fintype.card_fin, add_comm 1, add_right_comm])
  obtain ⟨e, he⟩ := exists_not_of_rare (Rare.exists_mem univ hΘ fun θ _ => few θ)
  refine ⟨e, fun θ => ?_⟩
  obtain ⟨T, sub, card⟩ := exists_subset_card_eq (not_le.1 fun h => he ⟨θ, mem_univ θ, h⟩).le
  exact ⟨T, card, fun k hk => congrFun (mem_filter.1 (sub hk)).2⟩

/-- One can assign to each index a partition of `K` columns into `g` parts so that any two parts taken from
the partitions of two different indices share `t` columns. -/
theorem exists_parts {I : Type} [Fintype I] {g a t K : ℕ} [NeZero g] (hI : Fintype.card I ≤ 2 ^ a)
    (hK : 4 * g ^ 2 * (a + g + t + 1) ≤ K) :
    ∃ C : I → Fin K → Fin g, ∀ io io', io ≠ io' → ∀ u v,
      ∃ T : Finset (Fin K), #T = t ∧ ∀ k ∈ T, C io k = u ∧ C io' k = v := by
  classical
  -- A demand names two different indices and a part for each.
  have parts : g ≤ 2 ^ g := Nat.lt_two_pow_self.le
  have count : Fintype.card ({p : I × I // p.1 ≠ p.2} × Fin g × Fin g) ≤ 2 ^ (2 * (a + g)) :=
    calc Fintype.card ({p : I × I // p.1 ≠ p.2} × Fin g × Fin g) ≤ Fintype.card (I × I) * (g * g) := by
          simp only [Fintype.card_prod {p : I × I // p.1 ≠ p.2}, Fintype.card_prod (Fin g), Fintype.card_fin]
          exact Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)
      _ ≤ 2 ^ a * 2 ^ a * (2 ^ g * 2 ^ g) := by
          rw [Fintype.card_prod]
          gcongr
      _ = 2 ^ (2 * (a + g)) := by ring
  -- Each column is a map from the indices to the parts, and t of these maps satisfy each demand.
  obtain ⟨e, he⟩ := exists_universal (R := Bool) (t := t) (K := K)
    (fun θ : {p : I × I // p.1 ≠ p.2} × Fin g × Fin g => fun ρ => cond ρ θ.1.1.1 θ.1.1.2)
    (fun θ => Bool.injective_iff.2 θ.1.2.symm) (fun θ ρ => cond ρ θ.2.1 θ.2.2) count <| by
      rw [Fintype.card_fin, Fintype.card_bool]
      calc 2 * g ^ 2 * (2 * (a + g) + t + 1) ≤ 2 * g ^ 2 * (2 * (a + g + t + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * g ^ 2 * (a + g + t + 1) := by ring
        _ ≤ K := hK
  refine ⟨fun io k => e k io, fun io io' ne u v => ?_⟩
  obtain ⟨T, card, hT⟩ := he (⟨(io, io'), ne⟩, u, v)
  exact ⟨T, card, fun k hk => ⟨hT k hk true, hT k hk false⟩⟩

/-- The rule of Theorem 18.17, on the level of columns. Each tuple of strings, one from each `N i`, gets disjoint sets
of columns indexed by `l`. Yet given `g` distinct copies `b i` at each level, there are `t` columns that lie, for every
`l`, in the set `l` of the tuple `b i (l i)`. -/
theorem exists_systems {g h a t K : ℕ} [NeZero g] {N : Fin h → Type} [∀ i, Fintype (N i)]
    (hN : ∏ i, Fintype.card (N i) ^ g ≤ 2 ^ a) (hK : 2 * g ^ ((g + 1) * h) * (a + t + 1) ≤ K) :
    ∃ cols : (∀ i, N i) → (Fin h → Fin g) → Finset (Fin K),
      (∀ b, Pairwise fun l l' => Disjoint (cols b l) (cols b l')) ∧
      ∀ b : ∀ i, Fin g → N i, (∀ i, Function.Injective (b i)) →
        ∃ T : Finset (Fin K), #T = t ∧ ∀ l, T ⊆ cols (fun i => b i (l i)) l := by
  classical
  -- Choose shifts e p of the strings, such that the copy b i u has the shift -u for t values of p.
  set m := 2 * g ^ (h * g) * (a + t + 1) with hm
  obtain ⟨e, he⟩ := exists_universal (R := Fin h × Fin g) (a := a) (t := t) (K := m)
    (fun (b : {b : ∀ i, Fin g → N i // ∀ i, Function.Injective (b i)}) ρ => (⟨ρ.1, b.1 ρ.1 ρ.2⟩ : Σ i, N i))
    (fun b ⟨i, u⟩ ⟨i', u'⟩ same => by
      obtain rfl : i = i' := congrArg Sigma.fst same
      exact congrArg _ (b.2 i (sigma_mk_injective same)))
    (fun _ ρ => -ρ.2) ((Fintype.card_subtype_le _).trans (by simpa using hN)) (by simp [hm])
  -- A column is a shift together with a tuple of parts. The set l has, for each shift, the shifted tuple l.
  obtain ⟨col⟩ : Nonempty (Fin m × (Fin h → Fin g) ↪ Fin K) := by
    refine Function.Embedding.nonempty_of_card_le (le_trans (le_of_eq ?_) (hK.trans_eq (Fintype.card_fin K).symm))
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hm]
    ring
  refine ⟨fun b l => univ.image fun p => col (p, fun i => l i + e p ⟨i, b i⟩), fun b l l' ne => ?_, fun b hb => ?_⟩
  · simp only [disjoint_left, mem_image, mem_univ, true_and]
    rintro _ ⟨p, rfl⟩ ⟨p', same⟩
    obtain ⟨rfl, shifted⟩ := Prod.mk.inj (col.injective same)
    exact ne (funext fun i => (add_right_cancel (congrFun shifted i)).symm)
  · obtain ⟨T, card, hT⟩ := he ⟨b, hb⟩
    refine ⟨T.image fun p => col (p, 0), ?_, fun l => image_subset_iff.2 fun p hp => ?_⟩
    · rw [card_image_of_injective _ fun p p' same => (Prod.mk.inj (col.injective same)).1, card]
    · refine mem_image.2 ⟨p, mem_univ p, congrArg (fun x => col (p, x)) (funext fun i => ?_)⟩
      exact (congrArg (l i + ·) (hT p hp (i, l i))).trans (add_neg_cancel _)

end Pke.Keys.Node
