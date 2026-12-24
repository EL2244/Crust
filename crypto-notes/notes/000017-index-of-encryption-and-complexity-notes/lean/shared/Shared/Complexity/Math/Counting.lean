import Mathlib

/-! # Finite sets

Fixed-length enumerations, cardinalities of unions, disjoint and small subsets, induction on a rank,
and sums and counts transported along injections. -/

noncomputable section

namespace Complexity

variable {α β γ : Type}

/-- If `p` holds for all values of `f` and of `g`, it holds for all values of the extension along an
injective map. -/
theorem forall_extend {e : α → β} (he : Function.Injective e) {f : α → γ} {g : β → γ} {p : γ → Prop}
    (hf : ∀ a, p (f a)) (hg : ∀ b, p (g b)) (b : β) : p (Function.extend e f g b) := by
  by_cases h : ∃ a, e a = b
  · obtain ⟨a, rfl⟩ := h
    exact he.extend_apply f g a ▸ hf a
  · exact Function.extend_apply' f g b h ▸ hg b

/-- A property holds at all positions iff it holds outside the range of `ε` and on the range of `ε`. -/
theorem forall_iff_outside (ε : α ↪ β) (p : β → Prop) :
    (∀ j, p j) ↔ (∀ j, (∀ i, ε i ≠ j) → p j) ∧ ∀ i, p (ε i) :=
  ⟨fun h => ⟨fun j _ => h j, fun _ => h _⟩, fun h j => by
    by_cases mem : ∃ i, ε i = j
    · obtain ⟨i, rfl⟩ := mem
      exact h.2 i
    · exact h.1 j (not_exists.1 mem)⟩

/-- The entry of a tuple indexed by a natural number, taken to be zero when the index is out of range. -/
def orZero [Zero α] {n : ℕ} (f : Fin n → α) (i : ℕ) : α := if h : i < n then f ⟨i, h⟩ else 0

/-- Data given where a condition holds and data given where it fails are both restrictions of a single family. -/
theorem exists_glue {α : Type*} {c : α → Prop} {B : α → Sort*} (yes : ∀ p : {a // c a}, B p.1)
    (no : ∀ p : {a // ¬c a}, B p.1) :
    ∃ b : ∀ a, B a, yes = (fun p : {a // c a} => b p.1) ∧ no = fun p : {a // ¬c a} => b p.1 := by
  classical
  exact ⟨fun a => if h : c a then yes ⟨a, h⟩ else no ⟨a, h⟩, funext fun p => by simp [p.2],
    funext fun p => by simp [p.2]⟩

/-- A set with at most `n` elements can be listed without repetition in an `n`-tuple that may have blanks. -/
theorem exists_enum_option {n : ℕ} (Z : Finset α) (hZ : Z.card ≤ n) :
    ∃ en : Fin n → Option α, (∀ t t' e, en t = some e → en t' = some e → t = t') ∧ ∀ e ∈ Z, ∃ t, en t = some e := by
  refine ⟨fun t => Z.toList[t.1]?, fun t t' e ht ht' => ?_, fun e he => ?_⟩
  · exact Fin.ext ((List.getElem?_inj (List.getElem?_eq_some_iff.1 ht).1 Z.nodup_toList).1 (ht.trans ht'.symm))
  · obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 (Finset.mem_toList.2 he)
    exact ⟨⟨t, ((List.getElem?_eq_some_iff.1 ht).1.trans_eq Z.length_toList).trans_le hZ⟩, ht⟩

/-- The size of a finite union of sets, each with at most `d` elements. -/
theorem ncard_biUnion_le_mul {s : Set α} (hs : s.Finite) {f : α → Set β} {d : ℕ} (h : ∀ a ∈ s, (f a).ncard ≤ d) :
    (⋃ a ∈ s, f a).ncard ≤ s.ncard * d := by
  classical
  lift s to Finset α using hs
  rw [Set.ncard_coe_finset]
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.biUnion_insert, Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [Finset.mem_coe.1 hb])))

theorem exists_notMem_of_ncard_lt {T : Set α} (h : T.ncard < Nat.card α) : ∃ v, v ∉ T := by
  by_contra! hT
  rw [Set.eq_univ_of_forall hT, Set.ncard_univ] at h
  exact h.false

/-- A choice, in each nonempty fiber of `f`, of a point minimizing `c`. -/
theorem exists_argmin_on_fibers [Finite α] [Nonempty α] [LinearOrder γ] (f : α → β) (c : α → γ) :
    ∃ g : β → α, ∀ a, f (g (f a)) = f a ∧ c (g (f a)) ≤ c a := by
  have best (b : β) : ∃ a₀, ∀ a, f a = b → f a₀ = b ∧ c a₀ ≤ c a := by
    by_cases hb : ∃ a, f a = b
    · obtain ⟨a₀, h₀, min⟩ := Set.exists_min_image {a | f a = b} c (Set.toFinite _) hb
      exact ⟨a₀, fun a ha => ⟨h₀, min a ha⟩⟩
    · exact ⟨Classical.arbitrary α, fun a ha => absurd ⟨a, ha⟩ hb⟩
  choose g hg using best
  exact ⟨g, fun a => hg _ a rfl⟩

/-- The rows of an array of distinct elements of `B` are pairwise disjoint subsets of `B`. -/
theorem disjoint_rows {k n : ℕ} {B : Set α} (e : Fin k × Fin n ↪ B) :
    (Pairwise fun a b => Disjoint {v | ∃ i, (e (a, i) : α) = v} {v | ∃ i, (e (b, i) : α) = v}) ∧
      (∀ a, {v | ∃ i, (e (a, i) : α) = v} ⊆ B) ∧ ∀ a, n ≤ {v | ∃ i, (e (a, i) : α) = v}.ncard := by
  have he : Function.Injective fun p => (e p : α) := Subtype.val_injective.comp e.injective
  refine ⟨fun a b hab => Set.disjoint_left.2 ?_, fun a => ?_, fun a => ?_⟩
  · rintro _ ⟨i, rfl⟩ ⟨i', hi⟩
    exact hab (congrArg Prod.fst (he hi)).symm
  · rintro _ ⟨i, rfl⟩
    exact (e (a, i)).2
  · exact (by simp : n ≤ Nat.card (Fin n)).trans_eq
      (Set.ncard_range_of_injective fun i i' hi => (Prod.ext_iff.1 (he hi)).2).symm

/-- The number of subsets of size at most `e` of a finite set `A` is at most `(|A| + 1) ^ e`. -/
theorem card_filter_powerset_card_le {ι : Type} [DecidableEq ι] (A : Finset ι) (e : ℕ) :
    (A.powerset.filter fun S => S.card ≤ e).card ≤ (A.card + 1) ^ e := by
  induction e with
  | zero =>
    refine Finset.card_le_one.2 fun S hS T hT => ?_
    rw [Finset.mem_filter, Nat.le_zero, Finset.card_eq_zero] at hS hT
    rw [hS.2, hT.2]
  | succ e ih =>
    have hsub : (A.powerset.filter fun S => S.card ≤ e + 1) ⊆
        ((A.powerset.filter fun S => S.card ≤ e) ×ˢ A.insertNone).image fun p => p.1 ∪ p.2.toFinset := by
      intro S hS
      obtain ⟨hSA, hSe⟩ := Finset.mem_filter.1 hS
      rw [Finset.mem_powerset] at hSA
      rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · exact Finset.mem_image.2 ⟨(∅, none), by simp, by simp⟩
      · refine Finset.mem_image.2 ⟨(S.erase i, some i), ?_, by simp [hi]⟩
        simp [(S.erase_subset i).trans hSA, hSA hi, hi, hSe]
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_product, Finset.card_insertNone, pow_succ]
    exact Nat.mul_le_mul_right _ ih

/-- A bound on the number of objects, each determined by a subset of `A` of size at most `e`. -/
theorem card_le_pow_of_injOn {ι : Type} {S : Finset α} {A : Finset ι} {e : ℕ} (f : α → Finset ι)
    (hf : Set.InjOn f S) (hA : ∀ a ∈ S, f a ⊆ A) (he : ∀ a ∈ S, (f a).card ≤ e) : S.card ≤ (A.card + 1) ^ e := by
  classical
  exact (Finset.card_le_card_of_injOn f (fun a ha => by simp [hA a ha, he a ha]) hf).trans
    (card_filter_powerset_card_le A e)

/-- Induction over a finite type, adding the elements in order of rank. -/
theorem rank_induction {ι : Type} [Fintype ι] [DecidableEq ι] (rk : ι → ℕ) {P : Finset ι → Prop} (h0 : P ∅)
    (step : ∀ a T, a ∉ T → (∀ j, rk j < rk a → j ∈ T) → P T → P (insert a T)) : P Finset.univ := by
  have key : ∀ T : Finset ι, (∀ i ∈ T, ∀ j, rk j < rk i → j ∈ T) → P T := by
    intro T
    induction T using Finset.induction_on_max_value rk with
    | empty => exact fun _ => h0
    | insert a T ha hmax ih =>
      intro hlow
      have below : ∀ j, rk j < rk a → j ∈ T := fun j hj =>
        (Finset.mem_insert.1 (hlow a (Finset.mem_insert_self _ _) j hj)).resolve_left fun e => by
          subst e; omega
      exact step a T ha below (ih fun i hi j hj => below j (hj.trans_le (hmax i hi)))
  exact key _ fun _ _ j _ => Finset.mem_univ j

/-- The sum of products of two families, when the first is extended by zero along an injection. -/
theorem sum_extend_mul {I J R : Type} [Semiring R] [Fintype I] [Fintype J] {e : I → J} (he : Function.Injective e)
    (a : I → R) (b : J → R) : ∑ j, Function.extend e a 0 j * b j = ∑ i, a i * b (e i) :=
  (Fintype.sum_of_injective e he _ _ (fun j hj => by rw [Function.extend_apply' _ _ _ hj, Pi.zero_apply, zero_mul])
    fun i => by rw [he.extend_apply]).symm

/-- Each element is named by exactly one index. -/
def IsNumbering {κ ι : Type} (o : κ → Option ι) : Prop := ∀ i, ∃! k, o k = some i

/-- Summing over the names gives the sum over the elements. -/
theorem IsNumbering.sum_elim {κ ι M : Type} [Fintype κ] [Fintype ι] [AddCommMonoid M] {o : κ → Option ι}
    (h : IsNumbering o) (f : ι → M) : ∑ k, (o k).elim 0 f = ∑ i, f i := by
  classical
  have row (k) : (o k).elim 0 f = ∑ i, if o k = some i then f i else 0 := by cases o k <;> simp
  simp only [row]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨k, hk, unique⟩ := h i
  rw [Finset.sum_eq_single k (fun k' _ ne => ite_eq_right fun eq => ne (unique k' eq)) (by simp), ite_eq_left hk]

open Finset in
/-- The position of an element in the increasing enumeration equals the count of elements below it. -/
theorem card_filter_lt_orderEmbOfFin [LinearOrder α] {B : Finset α} {n : ℕ} (h : #B = n) (i : Fin n) :
    #(B.filter (· < B.orderEmbOfFin h i)) = i := by
  have : B.filter (· < B.orderEmbOfFin h i) = (Iio i).map (B.orderEmbOfFin h).toEmbedding := by
    ext x
    simp only [mem_filter, mem_map, mem_Iio]
    constructor
    · rintro ⟨hx, hlt⟩
      obtain ⟨j, rfl⟩ : x ∈ Set.range (B.orderEmbOfFin h) := by rwa [range_orderEmbOfFin]
      exact ⟨j, (B.orderEmbOfFin h).lt_iff_lt.1 hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨B.orderEmbOfFin_mem h j, (B.orderEmbOfFin h).lt_iff_lt.2 hj⟩
  rw [this, card_map, Fin.card_Iio]

/-- A numbering in which each element gets the count of elements whose key is smaller. -/
theorem exists_equivFin_key {ι K : Type} [Fintype ι] [LinearOrder K] {key : ι → K} (inj : Function.Injective key) :
    ∃ φ : ι ≃ Fin (Fintype.card ι),
      (∀ i, (φ i).val = (Finset.univ.filter fun j => key j < key i).card) ∧ ∀ i j, key i < key j → φ i < φ j := by
  let := LinearOrder.lift' key inj
  let ψ := monoEquivOfFin ι rfl
  refine ⟨ψ.symm, ψ.surjective.forall.2 fun k => ?_, fun _ _ => ψ.symm.lt_iff_lt.2⟩
  exact (congrArg Fin.val (ψ.symm_apply_apply k)).trans (card_filter_lt_orderEmbOfFin Finset.card_univ k).symm

open Finset in
/-- A sum is the part over the range of an injection plus the part over the complement. -/
theorem sum_eq_sum_range_add {I J X : Type} [AddCommMonoid X] [Fintype I] [Fintype J] [DecidableEq J]
    (ε : I ↪ J) {F F' : J → X} {G : I → X} (hG : ∀ i, F (ε i) = G i)
    (hF : ∀ j, (¬∃ i, ε i = j) → F j = F' j) :
    ∑ j, F j = ∑ i, G i + ∑ j ∈ (univ.map ε)ᶜ, F' j := by
  rw [← sum_add_sum_compl (univ.map ε), sum_map, sum_congr rfl fun i _ => hG i]
  exact congrArg _ (sum_congr rfl fun j hj => hF j (by simpa using hj))

/-- A bound on the sizes of fibers is preserved by an injective renumbering. -/
theorem card_filter_comp_eq_le {G : Type} [Fintype G] {r r' n : ℕ} {lay : G → Fin r}
    {σ : Fin r → Fin r'} (hσ : Function.Injective σ)
    (h : ∀ l, (Finset.univ.filter fun g => lay g = l).card ≤ n) (l : Fin r') :
    (Finset.univ.filter fun g => σ (lay g) = l).card ≤ n := by
  by_cases hl : ∃ k, σ k = l
  · obtain ⟨k, rfl⟩ := hl
    simpa only [hσ.eq_iff] using h k
  · rw [Finset.filter_false_of_mem fun g _ eq => hl ⟨_, eq⟩]
    exact Nat.zero_le n

open Finset in
/-- If a set contains `i` and every marked element before `i`, then the number of marked elements before
`i` is less than the size of the set. -/
theorem card_filter_lt_and_lt_card {ι : Type} [Fintype ι] [Preorder ι] {p : ι → Prop} {i : ι}
    {_ : DecidablePred fun k => k < i ∧ p k} {s : Finset ι} (hi : i ∈ s) (hs : ∀ k < i, p k → k ∈ s) :
    #{k | k < i ∧ p k} < #s :=
  card_lt_card ((ssubset_iff_of_subset fun k h => hs k (mem_filter.1 h).2.1 (mem_filter.1 h).2.2).2 ⟨i, hi, by simp⟩)

theorem card_filter_sum {G G' : Type} [Fintype G] [Fintype G'] (p : G ⊕ G' → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (Finset.univ.filter fun g => p (.inl g)).card + (Finset.univ.filter fun g => p (.inr g)).card := by
  simp only [Finset.card_filter, Fintype.sum_sum_type]

/-- A function factoring through `c` has no more values than the codomain of `c` has elements. -/
theorem card_image_le_of_factors {C : Type} [Fintype C] [DecidableEq β] (Y : Finset α) {g : α → β} (c : α → C)
    (h : ∀ y ∈ Y, ∀ y' ∈ Y, c y = c y' → g y = g y') : (Y.image g).card ≤ Fintype.card C := by
  choose y hy eq using fun b : Y.image g => Finset.mem_image.1 b.2
  rw [← Fintype.card_coe]
  exact Fintype.card_le_of_injective (fun b => c (y b)) fun b b' e =>
    Subtype.ext (by rw [← eq b, ← eq b']; exact h _ (hy b) _ (hy b') e)

/-- Summing over the fixed points of `pad ∘ cut` is the same as summing over the domain of `pad`. -/
theorem sum_ite_pad_cut {X Y M : Type} [Fintype X] [Fintype Y] [DecidableEq Y] [AddCommMonoid M] {pad : X → Y}
    {cut : Y → X} (h : ∀ x, cut (pad x) = x) (f : Y → M) :
    ∑ y, (if pad (cut y) = y then f y else 0) = ∑ x, f (pad x) :=
  (Fintype.sum_of_injective pad (Function.LeftInverse.injective h) _ _ (fun _ hy => ite_eq_right fun e => hy ⟨_, e⟩)
    fun x => by rw [h, ite_eq_left rfl]).symm

/-- A product of sums of two terms, expanded as a sum over subsets. -/
theorem prod_add_eq_sum_bool {ι R : Type} [Fintype ι] [DecidableEq ι] [CommSemiring R] (e z : ι → R) :
    ∏ q, (e q + z q) = ∑ b : ι → Bool, (∏ q, if b q then e q else 1) * ∏ q, if b q then 1 else z q := by
  calc ∏ q, (e q + z q) = ∏ q, ∑ b : Bool, (if b then e q else 1) * if b then 1 else z q := by simp
    _ = _ := by simp only [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib]

end Complexity
