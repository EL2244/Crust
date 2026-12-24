import OneHardCode.MoreChecks.Problems

/-!
# From monomials to tensors

Cut the variables into short intervals. The monomials with bounded degrees in the intervals form a tensor product, and few such
products cover all monomials. Grouping the intervals gives `d` factors of nearly equal length.

The paper takes exact degrees, and makes each factor uniform among the nonzero vectors by a change of basis. Here each factor
contains the constant monomial, so a public translation makes its other entries exactly uniform, and no rejection sampling is
needed later.
-/

noncomputable section
namespace OneHardCode
open Complexity Matrix Fintype Function

variable {R Γ B Q ι κ : Type} [Fintype R] [Fintype Γ] [Fintype B] [Fintype Q] [Fintype ι] [Fintype κ] {ε : ℝ} {d k q l a : ℕ}

namespace Tensors

/-- Put each factor into a group whose product is still below `a`. -/
theorem exists_grouping (n : ι → ℕ) {L : ℕ} (pos : 0 < d) (bounds : ∀ i, 0 < n i ∧ n i ≤ L) (room : 0 < a * L) (S : Finset ι)
    (total : ∏ i ∈ S, n i < a ^ d) : ∃ group : ι → Fin d, ∀ j, ∏ i ∈ S with group i = j, n i ≤ a * L := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0, pos⟩, fun _ => room⟩
  | insert x S new ih =>
    rw [Finset.prod_insert new] at total
    have before := (Nat.le_mul_of_pos_left _ (bounds x).1).trans_lt total
    obtain ⟨group, fits⟩ := ih before
    obtain ⟨j₀, light⟩ : ∃ j, ∏ i ∈ S with group i = j, n i < a := by
      by_contra! heavy
      rw [← Finset.prod_fiberwise S group] at before
      exact before.not_ge (le_trans (by simp) (Finset.prod_le_prod fun j _ => heavy j))
    refine ⟨update group x j₀, fun j => ?_⟩
    rw [Finset.prod_filter, Finset.prod_insert new, update_self, Finset.prod_congr rfl
      (g := fun i => if group i = j then n i else 1) fun i hi => by rw [update_of_ne (ne_of_mem_of_not_mem hi new)],
      ← Finset.prod_filter]
    split_ifs with e
    exacts [(mul_comm _ _).trans_le (Nat.mul_le_mul (e ▸ light.le) (bounds x).2), (one_mul _).trans_le (fits j)]

/-- All ways to choose one monomial for each interval of a group fit into one list. -/
theorem exists_list (piece : Fin q → Finset (Finset ι)) (empty : ∀ i, ∅ ∈ piece i) (InGroup : Fin q → Prop) [DecidablePred InGroup]
    (fits : ∏ i with InGroup i, (piece i).card ≤ card κ) : ∃ list : κ → Fin q → Finset ι, (∀ y i, list y i ∈ piece i) ∧
      ∀ F : Fin q → Finset ι, (∀ i, F i ∈ piece i) → ∃ y, ∀ i, InGroup i → list y i = F i := by
  let family := piFinset fun i => if InGroup i then piece i else {∅}
  have member (F : Fin q → Finset ι) (h : ∀ i, F i ∈ piece i) : (fun i => if InGroup i then F i else ∅) ∈ family :=
    mem_piFinset.2 fun i => by split_ifs <;> simp [h]
  have : Nonempty family := ⟨⟨_, member _ empty⟩⟩
  have size : card family = ∏ i with InGroup i, (piece i).card := by
    rw [card_coe, card_piFinset, Finset.prod_filter]
    simp only [apply_ite Finset.card, Finset.card_singleton]
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le (size.trans_le fits)
  obtain ⟨list, inverse⟩ := e.injective.hasLeftInverse
  refine ⟨fun y => list y, fun y i => ?_, fun F h => ⟨e ⟨_, member F h⟩, fun i hi => by simp only [inverse _, ite_eq_left hi]⟩⟩
  have := mem_piFinset.1 (list y).2 i
  split_ifs at this
  exacts [this, by simpa only [Finset.mem_singleton.1 this] using empty i]

section Intervals
variable [DecidableEq ι] (part : ι → Fin q) (χ : Fin q → ℕ)

/-- The monomials of degree at most `χ i` in the variables of interval `i`. -/
def piece (i : Fin q) : Finset (Finset ι) := (Finset.univ.filter (part · = i)).powerset.filter (·.card ≤ χ i)

variable {part χ} (degree : ∑ i, χ i ≤ k)

theorem empty_mem_piece (i) : ∅ ∈ piece part χ i := by simp [piece]

/-- The product of one monomial from each interval. -/
def glue (F : Fin q → Finset ι) (h : ∀ i, F i ∈ piece part χ i) : Small ι k :=
  ⟨Finset.univ.biUnion F, Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun i _ => (Finset.mem_filter.1 (h i)).2).trans degree)⟩

theorem cut_glue {F : Fin q → Finset ι} (h : ∀ i, F i ∈ piece part χ i) (i) : (glue degree F h).1.filter (part · = i) = F i := by
  have inside {i x} (hx : x ∈ F i) : part x = i :=
    (Finset.mem_filter.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 (h i)).1 hx)).2
  ext x
  simp only [glue, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨⟨j, hx⟩, e⟩ => (inside hx).symm.trans e ▸ hx, fun hx => ⟨⟨i, hx⟩, inside hx⟩⟩

include degree

theorem prod_card_piece_le : ∏ i, (piece part χ i).card ≤ card (Small ι k) := by
  rw [← card_piFinset, ← card_coe]
  exact card_le_of_injective (fun F => glue degree F.1 (mem_piFinset.1 F.2)) fun F F' e =>
    Subtype.ext (funext fun i => by simpa only [cut_glue] using congrArg (·.1.filter (part · = i)) e)

/-- The monomials of degree at most `χ i` in each interval `i` are the entries of one tensor. -/
theorem exists_tensor (short : ∀ i, (Finset.univ.filter (part · = i)).card ≤ l) (total : card (Small ι k) < a ^ d)
    (long : a * 2 ^ l ≤ card κ) : ∃ (name : (Fin d → Option κ) → Small ι k) (point : (ι → F2) → Fin d → κ → F2),
      (∀ v x, monomialsOf ι k v (name x) = tensorOf d κ (point v) x) ∧
      ∀ S : Small ι k, (∀ i, (S.1.filter (part · = i)).card ≤ χ i) → ∃ x, name x = S := by
  have large : 1 < a ^ d := lt_of_le_of_lt (card_pos_iff.2 ⟨⟨∅, k.zero_le⟩⟩) total
  have pos : 0 < d := Nat.pos_of_ne_zero fun e => by simp [e] at large
  have bounds (i) : 0 < (piece part χ i).card ∧ (piece part χ i).card ≤ 2 ^ l := ⟨Finset.card_pos.2 ⟨_, empty_mem_piece i⟩,
    (Finset.card_filter_le _ _).trans ((Finset.card_powerset _).trans_le (Nat.pow_le_pow_right two_pos (short i)))⟩
  obtain ⟨group, fits⟩ := exists_grouping _ pos bounds
    (Nat.mul_pos (Nat.pos_of_ne_zero (n := a) fun e => by simp [e, pos.ne'] at large) (by positivity)) _
    ((prod_card_piece_le degree).trans_lt total)
  choose list valid complete using fun j => exists_list (piece part χ) empty_mem_piece (group · = j) ((fits j).trans long)
  have chosen (x : Fin d → Option κ) (i) : (x (group i)).elim ∅ (list (group i) · i) ∈ piece part χ i := by
    cases x (group i)
    exacts [empty_mem_piece i, valid _ _ i]
  refine ⟨fun x => glue degree _ (chosen x), fun v j y => ∏ i with group i = j, ∏ x ∈ list j y i, v x, fun v x => ?_,
    fun S small => ?_⟩
  · rw [monomialsOf, ← Finset.prod_fiberwise _ part, ← Finset.prod_fiberwise _ group]
    refine Finset.prod_congr rfl fun j _ =>
      (Finset.prod_congr rfl fun i hi => by rw [cut_glue degree (chosen x), (Finset.mem_filter.1 hi).2]).trans
      (?_ : ∏ i with group i = j, ∏ y ∈ (x j).elim ∅ (list j · i), v y = _)
    cases x j <;> simp
  · choose y hy using fun j => complete j (fun i => S.1.filter (part · = i)) fun i =>
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset_filter _ S.1.subset_univ), small i⟩
    exact ⟨fun j => some (y j), Subtype.ext (by ext x; simp [glue, hy _ _ rfl])⟩

end Intervals
end Tensors

open Tensors

/-- **Monomials become tensors.** Each group becomes one group for every list of degrees. -/
theorem HardSums.tensors {p : ℕ} (h : HardSums R Γ B Q (monomialsOf (Fin p) k) ε) (pos : 0 < l)
    (total : card (Small (Fin p) k) < a ^ d) (long : a * 2 ^ l ≤ card κ) :
    ∃ (X : Type) (_ : Fintype X), card X ≤ (l + 1) ^ (p / l + 1) ∧ HardSums R (Γ × X) B Q (tensorOf d κ) ε := by
  obtain ⟨β, clean, hard⟩ := h
  let part (x : Fin p) : Fin (p / l + 1) := ⟨x / l, Nat.lt_succ_of_le (Nat.div_le_div_right x.2.le)⟩
  have short (S : Finset (Fin p)) (i) : (S.filter (part · = i)).card ≤ l := by
    refine (Finset.card_le_card_of_injOn (t := Finset.range l) (·.1 % l) (fun x _ => by simpa using Nat.mod_lt _ pos)
      fun x hx y hy e => Fin.ext ?_).trans (by simp)
    have : x.1 / l = y.1 / l := congrArg Fin.val ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm)
    rw [← Nat.div_add_mod x l, ← Nat.div_add_mod y l, this]
    exact congrArg _ e
  let X := {χ : Fin (p / l + 1) → Fin (l + 1) // ∑ i, (χ i).1 ≤ k}
  choose name point value covers using fun χ : X => exists_tensor χ.2 (short _) total long
  have onto : Surjective fun x : (Γ × X) × (Fin d → Option κ) => (x.1.1, name x.1.2 x.2) := fun ⟨i, S⟩ =>
    let χ : X := ⟨fun i => ⟨_, Nat.lt_succ_of_le (short S.1 i)⟩,
      (Finset.card_eq_sum_card_fiberwise fun _ _ => by simp).ge.trans S.2⟩
    (covers χ S fun _ => le_rfl).elim fun x e => ⟨((i, χ), x), congrArg _ e⟩
  refine ⟨X, inferInstance, (card_subtype_le _).trans (by simp),
    β.map fun p => (fun x => point x.2 (p.1 x.1), fun x => p.2 x.1), fun _ h => ?_,
    by simpa only [Law.map_map, value] using hard.duplicate onto⟩
  obtain ⟨p, hp, rfl⟩ := Law.mem_support_map.1 h
  exact fun x => clean p hp x.1

/-- **The factors may be taken uniform,** since a translation of the factors acts on the tensor by an invertible matrix. -/
theorem HardSums.uniform_points (h : HardSums R Γ B Q (tensorOf d κ) ε) :
    ∃ τ : Law (Γ → Matrix B Q F2), (∀ T ∈ τ.support, ∀ i, ZeroOrActive (T i)) ∧
      Hard R (τ.bind fun T => law fun (s : Γ → Fin d → κ → F2) (x : Γ × _) => tensorOf d κ (s x.1) x.2 • T x.1) ε := by
  classical
  obtain ⟨β, clean, hard⟩ := h
  let shift (r : κ → F2) (o o' : Option κ) : F2 := o'.elim (o.elim 1 r) fun y => if o = some y then 1 else 0
  have moves (r s : κ → F2) (o) : ∑ o', shift r o o' * o'.elim 1 s = o.elim 1 (r + s) := by cases o <;> simp [shift]
  have twice (r o o'') : ∑ o', shift r o o' * shift r o' o'' = if o = o'' then 1 else 0 := by
    cases o <;> cases o'' <;> simp [shift, F2.module_add_self]
  let M (r : Γ → Fin d → κ → F2) : Matrix (Γ × (Fin d → Option κ)) (Γ × (Fin d → Option κ)) F2 :=
    .of fun x y => if x.1 = y.1 then ∏ j, shift (r x.1 j) (x.2 j) (y.2 j) else 0
  have one (r) : OneToOne (M r) := oneToOne_iff_inverse.2 ⟨M r, by
    ext ⟨i, x⟩ ⟨i', z⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i (fun _ _ ne => by simp [M, ne.symm]) (by simp)]
    by_cases e : i = i'
    · simp only [M, of_apply, ite_eq_left e, ite_true, ← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum fun j o => shift (r i j) (x j) o * shift (r i j) o (z j), Matrix.one_apply]
      exact (F2.prod_eq_ite _ _ (by simp only [twice]; simp [e, funext_iff])).symm
    · simp [M, e]⟩
  refine ⟨β.map Prod.snd, fun _ h => let ⟨p, hp, e⟩ := Law.mem_support_map.1 h; e ▸ clean p hp,
    (Hard.bind (unif _) fun r => hard.combine (one r)).congr (each% β fun p _ => ?_)⟩
  refine Eq.trans (law_congr fun r => funext fun ⟨i, x⟩ => ?_) (law_shift p.1 _)
  refine (Fintype.sum_prod_type _).trans ((Finset.sum_eq_single i (fun _ _ ne => by simp [M, ne.symm]) (by simp)).trans ?_)
  simp only [M, of_apply, ite_true, smul_smul, ← Finset.sum_smul, tensorOf, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun j o => shift (r i j) (x j) o * o.elim 1 (p.1 i j)]
  simp only [moves, Pi.add_apply]

end OneHardCode
