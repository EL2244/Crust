import ConcreteGap.Extraction.Code.Wires
import ConcreteGap.Extraction.Field
import Shared.Probability.Basic

/-!
# Blocks with the same codeword

If the leading terms of the wires are independent, a codeword gives away its block, one degree after the other from the
top. If they become independent only when a few *free* wires are left out, some changes `e` of the block escape the top
degree. Such a change must also escape the lower degrees, and each of these imposes linear conditions on the block.
-/

namespace ConcreteGap
open Complexity Finset Code

/-- The words `P i` for `i ∈ S` are linearly independent modulo `U`. -/
def Code.Independent {r : ℕ} {ι : Type} (U : Submodule F2 (Word r)) (P : ι → Word r) (S : Finset ι) : Prop :=
  LinearIndepOn F2 (U.mkQ ∘ P) S

theorem Code.independent_iff {r : ℕ} {ι : Type} {U : Submodule F2 (Word r)} {P : ι → Word r} {S : Finset ι} :
    Independent U P S ↔ ∀ c : ι → F2, ∑ i ∈ S, c i • P i ∈ U → ∀ i ∈ S, c i = 0 := by
  simp only [Independent, linearIndepOn_finset_iff, Function.comp_apply, ← map_smul, ← map_sum]
  simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- The leading term of a sum comes from the leading terms of the highest degree. -/
theorem Code.sum_sub_leading_mem {r d : ℕ} {ι : Type} {S : Finset ι} {degree : ι → ℕ} {P g : ι → Word r} {c : ι → F2}
    (leads : ∀ i ∈ S, g i - P i ∈ below r (degree i)) (bounded : ∀ i ∈ S, g i ∈ below r (degree i + 1))
    (vanishes : ∀ i ∈ S, d < degree i → c i = 0) :
    ∑ i ∈ S, c i • g i - ∑ i ∈ S with degree i = d, c i • P i ∈ below r d := by
  rw [sum_filter, ← sum_sub_distrib]
  refine Submodule.sum_mem _ fun i mem => ?_
  rcases lt_trichotomy (degree i) d with lt | rfl | gt
  · rw [ite_eq_right lt.ne, sub_zero]
    exact Submodule.smul_mem _ _ (below_mono lt (bounded i mem))
  · rw [ite_eq_left rfl, ← smul_sub]
    exact Submodule.smul_mem _ _ (leads i mem)
  · simp [vanishes i mem gt]

namespace BaseCode
variable (K : BaseCode)

/-- The stored bits. -/
abbrev Block : Type := Fin K.blockLength → F2

/-- A linear form, as a word. -/
def form (a : ℕ) : Word K.r := fun z => K.forms (pad z) a

/-- The codeword of a block. -/
def word (x : K.Block) : Word K.r := sumWord K.form K.formulas 0 (pad x)

/-- The wires, one for each stored bit. -/
def wires : List Wire := wiresOfSum K.formulas 0

/-- The leading term of the change that flipping a wire causes. -/
def lead (w : Wire) : Word K.r := product K.form 0 w.outside

/-- The differences of codewords have degree at most `r - e`, and the code loses at most `Υ` bits of a block. -/
structure IsGood (e : ℕ) (Υ : ℚ) : Prop where
  low : ∀ x x', K.word x - K.word x' ∈ below K.r (K.r + 1 - e)
  collisions : (unif K.Block).ex (multiplicity K.word) ≤ (2 : ℝ) ^ (Υ : ℝ)

theorem form_mem (a : ℕ) : K.form a ∈ below K.r 2 := by
  have sums (l : List (ℕ × ℕ)) (n : ℕ) (y : ℕ → Word K.r) (linear : ∀ a, y a ∈ below K.r 2) :
      (fun z => withSums l n (y · z) a) ∈ below K.r 2 := by
    induction l generalizing n y with
    | nil => exact linear a
    | cons p l ih =>
      refine ih (n + 1) (fun i z => if i = n then y p.1 z + y p.2 z else y i z) fun i => ?_
      split_ifs
      exacts [add_mem (linear _) (linear _), linear i]
  refine sums _ _ (fun i z => if i < K.r then pad z i else 0) fun i => ?_
  split_ifs with h
  · convert monomial_mem (S := {⟨i, h⟩}) (d := 2) (by simp) using 1
    exact funext fun z => by simp [monomial, pad_of_lt z h]
  · exact zero_mem _

theorem map_index_wires : K.wires.map Wire.index = List.range K.blockLength := by
  rw [blockLength, K.ands_eq]
  exact (map_index_wiresOfSum _ _).trans List.range_eq_range'.symm

theorem index_injOn : Set.InjOn Wire.index K.wires.toFinset := fun _ h _ h' =>
  List.inj_on_of_nodup_map (K.map_index_wires ▸ List.nodup_range) (List.mem_toFinset.1 h) (List.mem_toFinset.1 h')

theorem image_index : K.wires.toFinset.image Wire.index = range K.blockLength := by
  ext i
  simp [← List.mem_range, ← K.map_index_wires]

/-- The change that flipping the bit `i` of `x` causes. -/
def slope (i : ℕ) (x : ℕ → F2) : Word K.r := sumWord K.form K.formulas 0 (flipped i x) - sumWord K.form K.formulas 0 x

/-- Flip the bits one by one. -/
theorem word_add_sub (x δ : K.Block) : K.word (x + δ) - K.word x =
    ∑ w ∈ K.wires.toFinset, pad δ w.index • K.slope w.index (pad x + fun j => if j < w.index then pad δ j else 0) := by
  let hybrid (n : ℕ) : ℕ → F2 := pad x + fun j => if j < n then pad δ j else 0
  have step (i : ℕ) : pad δ i • K.slope i (hybrid i) =
      sumWord K.form K.formulas 0 (hybrid (i + 1)) - sumWord K.form K.formulas 0 (hybrid i) := by
    have next : hybrid (i + 1) = fun j => if j = i then hybrid i j + pad δ i else hybrid i j := funext fun j => by
      by_cases same : j = i
      · simp [hybrid, same]
      · simp only [hybrid, Pi.add_apply, ite_eq_right same, show j < i + 1 ↔ j < i by omega]
    rcases F2.eq_zero_or_one (pad δ i) with h | h <;> rw [next, h]
    · simp
    · exact one_smul _ _
  have last : hybrid K.blockLength = pad (x + δ) := funext fun j => by by_cases h : j < K.blockLength <;> simp [hybrid, pad, h]
  rw [← sum_image (f := fun i => pad δ i • K.slope i (hybrid i)) K.index_injOn, image_index, sum_congr rfl fun i _ => step i,
    sum_range_sub fun n => sumWord K.form K.formulas 0 (hybrid n), last,
    show hybrid 0 = pad x from funext fun j => by simp [hybrid]]
  rfl

variable {K} {w : Wire}

theorem slope_sub_lead_mem (mem : w ∈ K.wires.toFinset) (x : ℕ → F2) : K.slope w.index x - K.lead w ∈ below K.r w.level :=
  sub_add_sub_cancel (K.slope w.index x) _ (K.lead w) ▸
    add_mem (below_mono (Nat.sub_le _ 1) (near_sumWord_flipped K.form_mem (List.mem_toFinset.1 mem)))
      (product_sub_mem K.form_mem x _)

theorem slope_mem (mem : w ∈ K.wires.toFinset) (x : ℕ → F2) : K.slope w.index x ∈ below K.r (w.level + 1) :=
  sub_add_cancel (K.slope w.index x) (K.lead w) ▸
    add_mem (below_mono (Nat.le_succ _) (slope_sub_lead_mem mem x)) (product_mem K.form_mem 0 _)

theorem word_sub_mem {d : ℕ} (low : ∀ w ∈ K.wires, w.level < d) (x x' : K.Block) : K.word x - K.word x' ∈ below K.r d := by
  rw [← add_sub_cancel x' x, word_add_sub]
  exact Submodule.sum_mem _ fun w mem => Submodule.smul_mem _ _ (below_mono (low w (List.mem_toFinset.1 mem)) (slope_mem mem _))

/-- The leading term of a first difference. -/
theorem first_difference {d : ℕ} (x : K.Block) {δ : K.Block}
    (vanishes : ∀ w ∈ K.wires.toFinset, d < w.level → pad δ w.index = 0) :
    K.word (x + δ) - K.word x - ∑ w ∈ K.wires.toFinset with w.level = d, pad δ w.index • K.lead w ∈ below K.r d := by
  rw [word_add_sub]
  exact sum_sub_leading_mem (fun w mem => slope_sub_lead_mem mem _) (fun w mem => slope_mem mem _) vanishes

/-- The leading term of a second difference. -/
theorem second_difference {d : ℕ} (x e : K.Block) {δ : K.Block}
    (vanishes : ∀ w ∈ K.wires.toFinset, d < w.level - 1 → pad δ w.index = 0) :
    K.word (x + e + δ) - K.word (x + e) - (K.word (x + δ) - K.word x) -
      ∑ w ∈ K.wires.toFinset with w.level - 1 = d, pad δ w.index • tilt K.form (pad e) w.outside ∈ below K.r d := by
  rw [word_add_sub, word_add_sub, ← sum_sub_distrib]
  simp only [← smul_sub, pad_add, add_right_comm (pad x) (pad e)]
  refine sum_sub_leading_mem (degree := fun w : Wire => w.level - 1) (c := fun w : Wire => pad δ w.index)
    (P := fun w : Wire => tilt K.form (pad e) w.outside) (fun w mem => ?_) (fun w mem => ?_) vanishes <;>
    generalize (pad x + fun j => if j < w.index then pad δ j else 0) = h
  · have near (h) : K.slope w.index h - product K.form h w.outside ∈ below K.r (w.level - 1) :=
      near_sumWord_flipped K.form_mem (List.mem_toFinset.1 mem)
    convert add_mem (sub_mem (near (h + pad e)) (near h)) (product_add_sub_mem K.form_mem h (pad e) w.outside) using 1
    ring
  · refine below_mono (a := w.level) (by omega) ?_
    simpa using sub_mem (slope_sub_lead_mem mem (h + pad e)) (slope_sub_lead_mem mem h)

variable (K)

/-- Apart from the free wires, the leading terms of each degree are independent. -/
def Graded (free : List ℕ) : Prop :=
  ∀ d, Independent (below K.r d) K.lead {w ∈ K.wires.toFinset | w.level = d ∧ w.index ∉ free}

/-- The change `e` makes the bits on the wires `R` show up in independent ways, which no other wires can cancel. -/
def Exposes (free : List ℕ) (e : ℕ → F2) (R : Finset Wire) : Prop :=
  ∀ d, ∃ U, below K.r d ≤ U ∧ (∀ w ∈ K.wires.toFinset, w.level = d ∧ w.index ∉ free → K.lead w ∈ U) ∧
    Independent U (fun w => tilt K.form e w.outside) {w ∈ R | w.level - 1 = d}

variable {K} {free : List ℕ} {R : Finset Wire}

theorem sum_level_eq {c : ℕ → F2} (vanishes : ∀ i ∈ free, c i = 0) (d : ℕ) :
    ∑ w ∈ K.wires.toFinset with w.level = d, c w.index • K.lead w =
      ∑ w ∈ K.wires.toFinset with w.level = d ∧ w.index ∉ free, c w.index • K.lead w := by
  rw [sum_filter, sum_filter]
  exact sum_congr rfl fun w _ => by by_cases h : w.index ∈ free <;> simp [h, vanishes]

/-- **Two collisions that agree on the free wires cannot differ only on the exposed bits.** -/
theorem Graded.collision_unique (graded : K.Graded free) {x e δ ε : K.Block} (exposes : K.Exposes free (pad e) R)
    (subset : R ⊆ K.wires.toFinset) (collides : K.word (x + e) = K.word x) (collides' : K.word (x + e + δ + ε) = K.word (x + δ))
    (supportδ : ∀ w ∈ K.wires.toFinset, w ∉ R → pad δ w.index = 0) (supportε : ∀ i ∈ free, pad ε i = 0) : δ = 0 ∧ ε = 0 := by
  have descend (n d : ℕ) (high : K.wires.toFinset.sup Wire.level < d + n) :
      (∀ w ∈ K.wires.toFinset, d ≤ w.level - 1 → pad δ w.index = 0) ∧
        ∀ w ∈ K.wires.toFinset, d ≤ w.level → pad ε w.index = 0 := by
    induction n generalizing d with
    | zero => constructor <;> exact fun w mem _ => absurd (le_sup (f := Wire.level) mem) (by omega)
    | succ n ih =>
      obtain ⟨aboveδ, aboveε⟩ := ih (d + 1) (by omega)
      obtain ⟨U, belowU, leadsU, independent⟩ := exposes d
      have relation : ∑ w ∈ R with w.level - 1 = d, pad δ w.index • tilt K.form (pad e) w.outside +
          ∑ w ∈ K.wires.toFinset with w.level = d ∧ w.index ∉ free, pad ε w.index • K.lead w ∈ below K.r d := by
        convert neg_mem (add_mem (second_difference x e aboveδ) (first_difference (x + e + δ) aboveε)) using 1
        rw [collides, collides', sum_level_eq supportε, sum_subset (filter_subset_filter _ subset) fun w mem out => by
          rw [supportδ w (mem_filter.1 mem).1 fun h => out (mem_filter.2 ⟨h, (mem_filter.1 mem).2⟩), zero_smul]]
        ring
      have atδ := independent_iff.1 independent (fun w => pad δ w.index) <| (U.add_mem_iff_left <| U.sum_mem fun w mem =>
        U.smul_mem _ (leadsU w (mem_filter.1 mem).1 (mem_filter.1 mem).2)).1 (belowU relation)
      rw [sum_eq_zero fun w mem => by rw [atδ w mem, zero_smul], zero_add] at relation
      have atε := independent_iff.1 (graded d) (fun w => pad ε w.index) relation
      refine ⟨fun w mem le => ?_, fun w mem le => ?_⟩ <;> rcases le.eq_or_lt with eq | lt
      · by_cases h : w ∈ R
        exacts [atδ w (mem_filter.2 ⟨h, eq.symm⟩), supportδ w mem h]
      · exact aboveδ w mem lt
      · by_cases h : w.index ∈ free
        exacts [supportε _ h, atε w (mem_filter.2 ⟨mem, eq.symm, h⟩)]
      · exact aboveε w mem lt
  obtain ⟨allδ, allε⟩ := descend (K.wires.toFinset.sup Wire.level + 1) 0 (by omega)
  constructor <;> funext i <;> obtain ⟨w, mem, index⟩ := mem_image.1 (K.image_index ▸ mem_range.2 i.2)
  · simpa [index] using allδ w mem (Nat.zero_le _)
  · simpa [index] using allε w mem (Nat.zero_le _)

/-- With no free wires, the code is injective. -/
theorem Graded.injective (graded : K.Graded []) : Function.Injective K.word := fun x x' same =>
  sub_eq_zero.1 (graded.collision_unique (x := x') (e := 0) (δ := 0) (ε := x - x') (R := ∅)
    (fun _ => ⟨⊤, le_top, fun _ _ _ => trivial, by simp [Independent]⟩) (empty_subset _) (by simp) (by simpa)
    (by simp [pad]) (by simp)).2

/-- So each exposed bit halves the number of collisions `(x, e)` with given values on the free wires. -/
theorem Graded.card_collisions_le (graded : K.Graded free) (subset : R ⊆ K.wires.toFinset) {C : Finset (K.Block × K.Block)}
    (collides : ∀ c ∈ C, K.word (c.1 + c.2) = K.word c.1 ∧ K.Exposes free (pad c.2) R)
    (same : ∀ c ∈ C, ∀ c' ∈ C, ∀ i ∈ free, pad c.2 i = pad c'.2 i) : #C * 2 ^ #R ≤ 2 ^ K.blockLength := by
  have indices : R.image Wire.index ⊆ range K.blockLength := K.image_index ▸ image_subset_image subset
  have total := card_sdiff_add_card_eq_card indices
  rw [card_image_of_injOn (K.index_injOn.mono subset), card_range] at total
  have pad_sub (x x' : K.Block) (i : ℕ) : pad (x - x') i = pad x i - pad x' i := by unfold pad; split_ifs <;> simp
  have bound := card_le_card_of_injOn (s := C) (t := univ)
    (fun c (i : ↥(range K.blockLength \ R.image Wire.index)) => pad c.1 i) (fun _ _ => mem_univ _) fun c hc c' hc' agree => by
      obtain ⟨first, second⟩ := graded.collision_unique (δ := c'.1 - c.1) (ε := c'.2 - c.2) (collides c hc).2 subset
        (collides c hc).1 (by convert (collides c' hc').1 using 2 <;> abel)
        (fun w mem out => (pad_sub _ _ _).trans <| sub_eq_zero.2 <| congrFun agree.symm ⟨w.index, mem_sdiff.2
          ⟨K.image_index ▸ mem_image_of_mem _ mem, fun h => by
            obtain ⟨w', mem', index⟩ := mem_image.1 h
            exact out (K.index_injOn (subset mem') mem index ▸ mem')⟩⟩)
        fun i mem => by rw [pad_sub, same c hc c' hc' i mem, sub_self]
      exact (Prod.ext (sub_eq_zero.1 first) (sub_eq_zero.1 second)).symm
  rw [card_univ, Fintype.card_fun, Fintype.card_coe, ZMod.card] at bound
  exact (Nat.mul_le_mul_right _ bound).trans_eq (by rw [← pow_add, total])

/-- The mean multiplicity counts the collisions. -/
theorem ex_multiplicity (K : BaseCode) : (unif K.Block).ex (multiplicity K.word) =
    #{c : K.Block × K.Block | K.word (c.1 + c.2) = K.word c.1} / 2 ^ K.blockLength := by
  rw [ex_unif, card_filter, Fintype.sum_prod_type]
  congr 1
  · rw [Nat.cast_sum]
    refine sum_congr rfl fun x _ => congrArg Nat.cast ?_
    rw [← card_filter]
    exact (card_equiv (Equiv.addLeft x) fun e => by simp).symm
  · simp

end BaseCode
end ConcreteGap
