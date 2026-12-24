import NoisyXor.Pads.Splitting.Splits
import Foundations.Prob.Sample

/-! # Tables with few ones split (Lemma 8.5)

The indicator of a point factors under any division of the coordinates in two. So give a name to each nonzero value
of the array, and to each name its own division of the set `G`. Let `P` be the sum of the left factors and `Q` the sum of
the right factors. In `P * Q`, the terms with equal names give back the array. A term with two different names is blind to
the coordinates that the first sends right and the second sends left. If the divisions are random, these fill many
columns. -/

noncomputable section
namespace NoisyXor.Pads.Splitting
open Finset Pke Pke.Keys

/-- Random divisions of `K` columns, one for each name, separate any two names in `t` columns. -/
theorem exists_divisions {I : Type} [Fintype I] {c t K : ℕ} (few : Fintype.card I ≤ 2 ^ c)
    (wide : 128 * (c + c + t + 2) ≤ K) :
    ∃ side : Fin K → I → F2, ∀ ξ ξ', ξ ≠ ξ' → ∃ T : Finset (Fin K), #T = t ∧ ∀ γ ∈ T, side γ ξ = 1 ∧ side γ ξ' = 0 := by
  classical
  have quarter (p : I × I) (ne : p.1 ≠ p.2) : (1 / 2 : ℝ) ^ 2 ≤ (Pke.unif (I → F2)).pr fun s => s p.1 = 1 ∧ s p.2 = 0 := by
    refine (Pke.pow_le_pr_forall_mem (Ω := fun _ : I => F2) (E := fun ξ b => b = if ξ = p.1 then 1 else 0)
      (W := {p.1, p.2}) card_le_two (by norm_num) (by norm_num) fun ξ _ => ?_).trans (Pke.Law.pr_mono _ fun s h => ?_)
    · rw [Pke.pr_unif_eq, ZMod.card]; norm_num
    · exact ⟨(h p.1 (by simp)).trans (ite_eq_left rfl), (h p.2 (by simp)).trans (ite_eq_right ne.symm)⟩
  obtain ⟨side, many⟩ := exists_forall_le_card (X := Fin K) (Ω := I → F2) (s := {p : I × I | p.1 ≠ p.2})
    (T := c + c) (w := t)
    ((card_le_univ _).trans (by rw [Fintype.card_prod, pow_add]; exact Nat.mul_le_mul few few)) (fun _ => univ)
    (fun p s => s p.1 = 1 ∧ s p.2 = 0) (p := fun _ => (1 / 2) ^ 2) (fun _ _ => by norm_num)
    (fun p hp => quarter p (mem_filter.1 hp).2) fun _ _ => by
      have : (128 * (c + c + t + 2) : ℝ) ≤ K := by exact_mod_cast wide
      rw [card_univ, Fintype.card_fin, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num]
      push_cast
      linarith
  refine ⟨side, fun ξ ξ' ne => ?_⟩
  obtain ⟨T, sub, card⟩ := exists_subset_card_eq (many (ξ, ξ') (mem_filter.2 ⟨mem_univ _, ne⟩))
  exact ⟨T, card, fun γ hγ => by simpa using sub hγ⟩

variable {X : Type} [DecidableEq X]

/-- The bit that says whether two points agree on `W`. -/
def agree (W : Finset X) (x y : X → F2) : F2 := if ∀ c ∈ W, x c = y c then 1 else 0

theorem agree_mul_agree (W S : Finset X) (x y : X → F2) : agree (W ∩ S) x y * agree (W \ S) x y = agree W x y := by
  have both : (∀ c ∈ W, x c = y c) ↔ (∀ c ∈ W ∩ S, x c = y c) ∧ ∀ c ∈ W \ S, x c = y c := by
    simp only [mem_inter, mem_sdiff]; grind
  unfold agree
  split_ifs <;> first | rfl | (exfalso; tauto)

omit [DecidableEq X] in
theorem agree_congr {W : Finset X} {x x' : X → F2} (h : ∀ c ∈ W, x c = x' c) (y : X → F2) : agree W x y = agree W x' y := by
  have same : (∀ c ∈ W, x c = y c) ↔ ∀ c ∈ W, x' c = y c := by grind
  unfold agree
  split_ifs <;> first | rfl | (exfalso; tauto)

/-- On one subcube, a table with few ones is a combination of `J` indicators of points. -/
theorem exists_points [Fintype X] {G : Finset X} {J : ℕ} {f : Table X} (h : FewOnes G J f) (o : X → F2) :
    ∃ (used : Fin J → F2) (point : Fin J → X → F2), ∀ x, (∀ c, c ∉ G → x c = o c) →
      ∑ ι, used ι * agree G x (point ι) = f x := by
  let ones : Finset (X → F2) := {x | (∀ c ∉ G, x c = o c) ∧ f x = 1}
  obtain ⟨e⟩ : Nonempty (ones ↪ Fin J) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe, Fintype.card_fin]; exact h o)
  refine ⟨Function.extend e (fun y => f y) 0, Function.extend e Subtype.val 0, fun x hx => ?_⟩
  have indicator (y) (hy : y ∈ ones) : f y * agree G x y = if x = y then f y else 0 := by
    have same : (∀ c ∈ G, x c = y c) ↔ x = y := ⟨fun h => funext fun c =>
      if inside : c ∈ G then h c inside else (hx c inside).trans ((mem_filter.1 hy).2.1 c inside).symm, fun h _ _ => h ▸ rfl⟩
    by_cases eq : x = y
    · rw [agree, ite_eq_left (same.2 eq), ite_eq_left eq, mul_one]
    · rw [agree, ite_eq_right (mt same.1 eq), ite_eq_right eq, mul_zero]
  rw [← Fintype.sum_of_injective e e.injective (fun y : ones => f y * agree G x y) _
    (fun ι hι => by rw [Function.extend_apply' _ _ _ hι]; exact zero_mul _)
    fun y => by rw [e.injective.extend_apply, e.injective.extend_apply],
    sum_coe_sort ones fun y => f y * agree G x y, sum_congr rfl indicator, sum_ite_eq]
  rcases F2.eq_zero_or_one (f x) with zero | one
  · rw [zero, ite_self]
  · exact ite_eq_left (mem_filter.2 ⟨mem_univ x, hx, one⟩)

omit [DecidableEq X] in
theorem diagonal_add_product_mem {I : Type} [Fintype I] {Θ : Submodule F2 (Table X)} {P Q : I → Table X}
    (cross : ∀ ξ ξ', ξ ≠ ξ' → P ξ * Q ξ' ∈ Θ) : ∑ ξ, P ξ * Q ξ + (∑ ξ, P ξ) * ∑ ξ, Q ξ ∈ Θ := by
  classical
  have cancel (a b : Table X) : a + (a + b) = b := funext fun x => CharTwo.add_cancel_left (a x) (b x)
  rw [Fintype.sum_mul_sum, ← sum_add_distrib]
  refine sum_mem fun ξ _ => ?_
  rw [← add_sum_erase univ (fun ξ' => P ξ * Q ξ') (mem_univ ξ), cancel]
  exact sum_mem fun ξ' h => cross ξ ξ' (mem_erase.1 h).1.symm

variable [Fintype X] {A B : Type} [Fintype A] [Fintype B]

/-- **Lemma 8.5.** One product is enough for an array whose entries have few ones on every `G`-subcube. -/
theorem splits_of_fewOnes {Y G : Finset X} {Λ a t K : ℕ} (col : X → Fin K) (S : Unit → Finset X) (apart : Disjoint Y G)
    (few : Fintype.card A * Fintype.card B ≤ 2 ^ a) (wide : 128 * (2 * (a + #Y + Λ) + t + 2) ≤ K) {f : A → B → Table X}
    (sparse : ∀ α β, FewOnes G (2 ^ Λ) (f α β)) :
    Splits Y (Keys.Node.thin ∅ (fun _ : Unit => G) (fun _ => col) t) S f := by
  classical
  choose used point sum_eq using fun α β => exists_points (sparse α β)
  -- A name gives the entry of the array, the values of the coordinates in `Y`, and the number of the one in its subcube.
  let Name := ((A × B) × (Y → F2)) × Fin (2 ^ Λ)
  obtain ⟨side, separates⟩ := exists_divisions (I := Name) (c := a + #Y + Λ) (t := t) (K := K) (by
    simp only [Name, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, Fintype.card_coe, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ few)) (by omega)
  let right (ξ : Name) : Finset X := {c | side (col c) ξ = 1}
  let corner (η : Y → F2) (x : X → F2) (c : X) : F2 := if h : c ∈ Y then η ⟨c, h⟩ else if c ∈ G then 0 else x c
  -- The test for the one with the name `ξ`, carried out only on parts of `Y` and `G`.
  let test (ξ : Name) (Y' G' : Finset X) : Table X := fun x => agree Y' x (corner ξ.1.2 x) *
    (used ξ.1.1.1 ξ.1.1.2 (corner ξ.1.2 x) ξ.2 * agree G' x (point ξ.1.1.1 ξ.1.1.2 (corner ξ.1.2 x) ξ.2))
  have blind {ξ Y' G' W} (h : ∀ c ∈ W, (c ∈ Y ∨ c ∈ G) ∧ c ∉ Y' ∧ c ∉ G') (p : Prop) [Decidable p] :
      (if p then test ξ Y' G' else 0) ∈ Bl W := by
    split_ifs
    · intro x x' same
      have corners : corner ξ.1.2 x = corner ξ.1.2 x' := funext fun c => by
        simp only [corner]
        split_ifs with hY hG
        exacts [rfl, rfl, same c fun hc => (h c hc).1.elim hY hG]
      simp only [test]
      rw [corners, agree_congr (W := Y') fun c hc => same c fun hW => (h c hW).2.1 hc,
        agree_congr (W := G') (x := x) fun c hc => same c fun hW => (h c hW).2.2 hc]
    · exact zero_mem _
  let P (α : A) (ξ : Name) := if ξ.1.1.1 = α then test ξ (Y ∩ S ()) (G \ right ξ) else 0
  let Q (β : B) (ξ : Name) := if ξ.1.1.2 = β then test ξ (Y \ S ()) (G ∩ right ξ) else 0
  have outside := fun c => @disjoint_left.1 apart c
  have hP (α ξ) : P α ξ ∈ Bl (Y \ S () ∪ G ∩ right ξ) := blind (by simp only [mem_union, mem_inter, mem_sdiff]; grind) _
  have hQ (β ξ) : Q β ξ ∈ Bl (Y ∩ S () ∪ G \ right ξ) := blind (by simp only [mem_union, mem_inter, mem_sdiff]; grind) _
  have diagonal (α β) : ∑ ξ, P α ξ * Q β ξ = f α β := funext fun x => by
    have term (ξ : Name) : (P α ξ * Q β ξ) x = if ξ.1.1 = (α, β) then test ξ Y G x else 0 := by
      by_cases hα : ξ.1.1.1 = α <;> by_cases hβ : ξ.1.1.2 = β <;>
        simp only [P, Q, Prod.ext_iff, hα, hβ, and_self, and_false, false_and, ite_true, ite_false, zero_mul, mul_zero,
          Pi.zero_apply, Pi.mul_apply, test]
      rw [← agree_mul_agree Y (S ()), ← agree_mul_agree G (right ξ)]
      exact (by decide : ∀ a b u c d : F2, a * (u * d) * (b * (u * c)) = a * b * (u * (c * d))) _ _ _ _ _
    have own : agree Y x (corner (fun c => x c) x) = 1 := ite_eq_left fun c hc => by simp only [corner, dite_eq_left hc]
    rw [Finset.sum_apply, sum_congr rfl fun ξ _ => term ξ, Fintype.sum_prod_type,
      Fintype.sum_eq_single ((α, β), fun c : Y => x c) fun p ne => sum_eq_zero fun ι _ => ?_]
    · simp only [ite_true, test, own, one_mul]
      exact sum_eq α β _ x fun c hc => by simp only [corner, ite_eq_right hc]; split_ifs <;> rfl
    · split_ifs with entry
      · have other : agree Y x (corner p.2 x) = 0 := ite_eq_right fun h =>
          ne (Prod.ext entry (funext fun c => ((h c c.2).trans (dite_eq_left c.2)).symm))
        simp only [test, other, zero_mul]
      · rfl
  refine ⟨fun _ α => ∑ ξ, P α ξ, fun _ β => ∑ ξ, Q β ξ, fun _ α => sum_mem fun ξ _ => Bl.mono (hP α ξ) subset_union_left,
    fun _ β => sum_mem fun ξ _ => Bl.mono (hQ β ξ) subset_union_left, fun α β => ?_⟩
  rw [Fintype.sum_eq_single () fun _ ne => (ne rfl).elim, ← diagonal]
  refine diagonal_add_product_mem fun ξ ξ' ne => ?_
  obtain ⟨T, card, differ⟩ := separates ξ ξ' ne
  refine Keys.Node.mem_thin () card (Bl.mul (Bl.mono (hP α ξ) fun c hc => ?_) (Bl.mono (hQ β ξ') fun c hc => ?_)) <;>
    obtain ⟨inG, inT⟩ := mem_filter.1 hc
  · exact mem_union_right _ (mem_inter.2 ⟨inG, mem_filter.2 ⟨mem_univ _, (differ _ inT).1⟩⟩)
  · exact mem_union_right _ (mem_sdiff.2 ⟨inG, fun h => absurd ((differ _ inT).2.symm.trans (mem_filter.1 h).2) (by decide)⟩)

end NoisyXor.Pads.Splitting
