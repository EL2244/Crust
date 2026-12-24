import LubyRackoffSix.Statements
import LubyRackoffSix.Limits.Matchings

/-!
# Impossible collision patterns (Proposition A.1)

Whatever the first round function is, exactly `m = q²/4N` disjoint pairs of the plaintexts agree in `x₂`. The words `x₃` of
each pair differ by `a + a'`, so the pairs lie in one matching of the bins. That is a property of the collision pattern, and
independent balls rarely have it.
-/

noncomputable section
namespace LubyRackoffSix
open Cryptography Function

variable {n : ℕ}

/-- The pairs in `V × V'` with the difference `c`. -/
private abbrev TiedPair (V V' : Submodule (ZMod 2) (Fin n → ZMod 2)) (c : Fin n → ZMod 2) :=
  {p : V × V' // p.1.1 - p.2.1 = c}

section
variable {V V' : Submodule (ZMod 2) (Fin n → ZMod 2)} (c : Fin n → ZMod 2)

/-- If the two subspaces span everything, then every difference occurs equally often. -/
private theorem card_tiedPair (span : V ⊔ V' = ⊤) : (Nat.card (TiedPair V V' c) : ℝ) = Nat.card V * Nat.card V' / 2 ^ n := by
  let difference : V × V' →+ (Fin n → ZMod 2) := .mk' (fun p => p.1.1 - p.2.1) fun _ _ => add_sub_add_comm _ _ _ _
  have onto : Surjective difference := fun x => by
    obtain ⟨v, v', e⟩ := Submodule.mem_sup'.1 (span ▸ Submodule.mem_top : x ∈ V ⊔ V')
    exact ⟨(v, -v'), (sub_neg_eq_add _ _).trans e⟩
  have share : (Nat.card (TiedPair V V' c) : ℝ) / Nat.card (V × V') = 1 / Fintype.card (Fin n → ZMod 2) :=
    (pr_unif' _).symm.trans (pr_eq_of_unif (law_of_surjective difference onto) c)
  rw [div_eq_iff (Nat.cast_ne_zero.2 Nat.card_pos.ne')] at share
  rw [share, one_div_mul_eq_div, Nat.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  push_cast
  rfl

/-- The pairs are disjoint, so independent balls give them independent uniform pairs of bins. -/
private theorem law_tiedPair {W : Type} [Finite W] [Nonempty W] :
    (law fun (balls : V ⊕ V' → W) (k : TiedPair V V' c) => (balls (.inl k.1.1), balls (.inr k.1.2))) =
      unif (TiedPair V V' c → W × W) := by
  have left : Injective fun k : TiedPair V V' c => k.1.1 := by
    rintro ⟨⟨v, w⟩, h⟩ ⟨⟨v', w'⟩, h'⟩ (rfl : v = v')
    obtain rfl : w = w' := Subtype.ext (sub_right_inj.1 (h.trans h'.symm))
    rfl
  have right : Injective fun k : TiedPair V V' c => k.1.2 := by
    rintro ⟨⟨v, w⟩, h⟩ ⟨⟨v', w'⟩, h'⟩ (rfl : w = w')
    obtain rfl : v = v' := Subtype.ext (sub_left_inj.1 (h.trans h'.symm))
    rfl
  let regroup := (Equiv.sumArrowEquivProdArrow _ _ W).trans
    (Equiv.arrowProdEquivProdArrow (TiedPair V V' c) (fun _ => W) fun _ => W).symm
  exact (law_comp (law_restrict (left.sumMap right)) regroup).trans (law_bijective regroup.bijective)

end

/-- Balls that collide as the words `x` do inherit the matching that joins the words with a given difference. -/
private theorem exists_matching {ι W : Type} {balls : ι → W} {x : ι → Fin n → ZMod 2} (h : pattern balls = pattern x)
    {δ : Fin n → ZMod 2} (nonzero : δ ≠ 0) :
    ∃ M : (SimpleGraph.completeGraph W).Subgraph, M.IsMatching ∧ ∀ i j, x i + x j = δ → M.Adj (balls i) (balls j) := by
  have same : ∀ i j, balls i = balls j ↔ x i = x j := Setoid.ext_iff.1 h
  let joined u v := ∃ i j, balls i = u ∧ balls j = v ∧ x i + x j = δ
  let M : (SimpleGraph.completeGraph W).Subgraph :=
    { verts := {u | ∃ v, joined u v}
      Adj := joined
      adj_sub := fun ⟨i, j, hi, hj, e⟩ loop => nonzero (by rw [← e, (same i j).1 (by rw [hi, hj, loop]), ZModModule.add_self])
      edge_vert := fun h => ⟨_, h⟩
      symm := ⟨fun _ _ ⟨i, j, hi, hj, e⟩ => ⟨j, i, hj, hi, (add_comm _ _).trans e⟩⟩ }
  refine ⟨M, fun u partner => existsUnique_of_exists_of_unique partner ?_, fun i j e => ⟨i, j, rfl, rfl, e⟩⟩
  rintro _ _ ⟨i, j, rfl, rfl, e⟩ ⟨i', j', hi, rfl, e'⟩
  rw [(same i' i).1 hi] at e'
  exact (same j j').2 (add_left_cancel (e.trans e'.symm))

/-- **Proposition A.1.** -/
theorem impossible_patterns : ImpossiblePatterns := by
  intro n Word V V' q hV hV' span N m room a a' f₁ ne plaintext x₃
  have := Fintype.ofFinite (TiedPair V V' (f₁ a' - f₁ a))
  have count : (Fintype.card (TiedPair V V' (f₁ a' - f₁ a)) : ℝ) = m := by
    have size : (Nat.card V : ℝ) = q / 2 := by rw [← hV]; push_cast; ring
    have size' : (Nat.card V' : ℝ) = q / 2 := by rw [← hV']; push_cast; ring
    rw [← Nat.card_eq_fintype_card, card_tiedPair _ span, size, size']
    simp only [m, N]
    ring
  have tied (f₂ : Word → Word) (k : TiedPair V V' (f₁ a' - f₁ a)) : x₃ f₂ (.inl k.1.1) + x₃ f₂ (.inr k.1.2) = a + a' := by
    change a + f₂ (k.1.1.1 + f₁ a) + (a' + f₂ (k.1.2.1 + f₁ a')) = a + a'
    rw [sub_eq_sub_iff_add_eq_add.1 k.2, add_comm (f₁ a'), add_add_add_comm, ZModModule.add_self, add_zero]
  have nonzero : a + a' ≠ 0 := fun e => ne (add_right_cancel (e.trans (ZModModule.add_self a').symm))
  refine le_trans ?_ (pr_inOneMatching_le (W := Word) (by simp [Word, N]) count (by linarith))
  rw [← pr_unif_comp (law_tiedPair _)]
  refine Law.pr_mono _ fun balls ⟨f₂, same⟩ => ?_
  obtain ⟨M, matching, joins⟩ := exists_matching same nonzero
  exact ⟨M, matching, by simp, fun k => joins _ _ (tied f₂ k)⟩

/-! ## The hypotheses can be met -/

/-- For every codimension `c ≤ n/2` there are two subspaces of that codimension that together span all words. -/
theorem exists_spanning_subspaces {c : ℕ} (h : 2 * c ≤ n) : ∃ V V' : Submodule (ZMod 2) (Fin n → ZMod 2),
    Nat.card V = 2 ^ (n - c) ∧ Nat.card V' = 2 ^ (n - c) ∧ V ⊔ V' = ⊤ := by
  obtain ⟨s, -, hs⟩ := Set.exists_subset_card_eq (s := (Set.univ : Set (Fin n))) (n := n - c) (by simp)
  obtain ⟨s', rest, -, hs'⟩ := Set.exists_subsuperset_card_eq (n := n - c) (Set.subset_univ sᶜ)
    (by rw [Set.ncard_compl, hs, Nat.card_fin]; omega) (by simp)
  have size (s : Set (Fin n)) : Nat.card (Pi.spanSubset (ZMod 2) s) = 2 ^ s.ncard := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Pi.dim_spanSubset, Nat.card_zmod]
  refine ⟨Pi.spanSubset _ s, Pi.spanSubset _ s', hs ▸ size s, hs' ▸ size s', ?_⟩
  rw [Pi.spanSubset, Pi.spanSubset, ← Submodule.span_union, ← Set.image_union, Set.compl_subset_iff_union.1 rest,
    Set.image_univ, Module.Basis.span_eq]

/-- The example in Appendix A. For `n = 64` and `q = 2⁴⁸` the hypotheses of the proposition hold, and its bound is below 0.89. -/
theorem impossible_patterns_example :
    (∃ V V' : Submodule (ZMod 2) (Fin 64 → ZMod 2), 2 * Nat.card V = 2 ^ 48 ∧ 2 * Nat.card V' = 2 ^ 48 ∧ V ⊔ V' = ⊤) ∧
      let N : ℝ := 2 ^ 64
      let m : ℝ := (2 ^ 48) ^ 2 / (4 * N)
      m < N / 2 ∧ Real.exp (-(m * (2 * m - 1) / N) + m ^ 2 / (N - 2 * m) ^ 2) < 89 / 100 := by
  obtain ⟨V, V', hV, hV', span⟩ := exists_spanning_subspaces (n := 64) (c := 17) (by norm_num)
  refine ⟨⟨V, V', by omega, by omega, span⟩, by norm_num, ?_⟩
  calc _ ≤ Real.exp (-(124 / 1000)) := Real.exp_le_exp.2 (by norm_num)
    _ ≤ (124 / 1000 + 1)⁻¹ := by rw [Real.exp_neg]; exact inv_anti₀ (by norm_num) (Real.add_one_le_exp _)
    _ < 89 / 100 := by norm_num

/-- For `q = 2⁵¹` the bound is below `e⁻⁵¹¹`. -/
theorem impossible_patterns_larger_example :
    (∃ V V' : Submodule (ZMod 2) (Fin 64 → ZMod 2), 2 * Nat.card V = 2 ^ 51 ∧ 2 * Nat.card V' = 2 ^ 51 ∧ V ⊔ V' = ⊤) ∧
      let N : ℝ := 2 ^ 64
      let m : ℝ := (2 ^ 51) ^ 2 / (4 * N)
      m < N / 2 ∧ Real.exp (-(m * (2 * m - 1) / N) + m ^ 2 / (N - 2 * m) ^ 2) < Real.exp (-511) := by
  obtain ⟨V, V', hV, hV', span⟩ := exists_spanning_subspaces (n := 64) (c := 14) (by norm_num)
  exact ⟨⟨V, V', by omega, by omega, span⟩, by norm_num, Real.exp_lt_exp.2 (by norm_num)⟩

end LubyRackoffSix
