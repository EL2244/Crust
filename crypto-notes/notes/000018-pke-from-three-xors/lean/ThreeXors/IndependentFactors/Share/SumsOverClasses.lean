import ThreeXors.Background.Probability.HybridOverSubspaces
import ThreeXors.IndependentFactors.Share.SharingOfProducts
import ThreeXors.Pads.Tree.ChoosingFamiliesOfPads
import Foundations.Bits.DegreeSmul

/-! # Class sums

Lemma 20.4. The origins of a family of products are sorted into classes, and the aggregate of a class is the sum of one
masked table for each of its left components (`classSum`). If each of these tables looks uniform, even beside some
further information, then so do the aggregates (`indist_classSum`).

The file begins with the hybrid argument and with single pads, which the tools Copy and Open use as well. -/

open scoped Classical

noncomputable section

namespace Pke

/-- **Lemma 12.20(a),** the hybrid argument. If `Φ` is 1-local (`IsShift`) in each argument, then independent samples
can be replaced one at a time, with no loss in size. -/
theorem Indist.pi_shift {ι β : Type} [Fintype ι] [DecidableEq ι] [Bits β] {K K' A : ι → Type} [∀ i, Finite (K i)]
    [∀ i, Nonempty (K i)] [∀ i, Finite (K' i)] [∀ i, Nonempty (K' i)] [∀ i, Bits (A i)] {X : ∀ i, K i → A i}
    {Y : ∀ i, K' i → A i} {s : ℕ} {e : ι → ℝ} (h : ∀ i, law (X i) ≈[s, e i] law (Y i)) {Φ : (∀ i, A i) → β}
    (hΦ : ∀ w i, IsShift fun a => Φ (Function.update w i a)) :
    (law fun k : ∀ i, K i => Φ fun i => X i (k i)) ≈[s, ∑ i, e i] law fun k : ∀ i, K' i => Φ fun i => Y i (k i) :=
  fun D hD => by
    simp only [Law.pr_eq]
    refine abs_ex_triangular_sub_le (fun _ => 0) (P := fun k i => X i (k i)) (Y := Y) (e := e)
      (fun w => if D (Φ w) = 1 then 1 else 0) (fun i k k' e _ => by rw [e]) fun i k w => ?_
    simpa only [Function.update_self, Law.pr_eq, Law.ex_map] using (h i).map_shift (hΦ w i) D hD

section Affine
variable {α X : Type} [Bits α] [Finite X] {f : α → Keys.Table X}

@[fun_prop] theorem IsAffine.table_mul (c : Keys.Table X) (h : IsAffine f) : IsAffine fun a => c * f a :=
  .linearMap (LinearMap.mulLeft F2 c) h

@[fun_prop] theorem IsAffine.mul_table (c : Keys.Table X) (h : IsAffine f) : IsAffine fun a => f a * c :=
  .linearMap (LinearMap.mulRight F2 c) h

/-- A product of two affine tables has degree at most 2. -/
theorem IsAffine.degLE_mul {g : α → Keys.Table X} (hf : IsAffine f) (hg : IsAffine g) : DegLE (fun a => f a * g a) 2 :=
  DegLE.mul (d := 1) (e := 1) hf.degLE_pi hg.degLE_pi

end Affine

namespace Keys
variable {X : Type} [DecidableEq X] {T : PadTree X}

/-- The masks over `D` are blind to `D`. -/
theorem PadTree.mask_le (D : Finset X) : T.mask D ≤ Bl D :=
  iSup_le fun _ => Bl_antitone Finset.subset_union_left

variable [Fintype X] {F : Type} {D : F → Finset X} {S : F → T.Node → Finset X} {size s : ℕ} {ε : ℝ}

/-- Pads of any width give single pads, for any windows `D` and cuts `S`. -/
theorem PadTree.Holds.single {idx : ℕ} (h : T.Holds idx size s ε) (D : F → Finset X) (S : F → T.Node → Finset X) :
    Nonempty (Pads T D S Unit Unit size s ε) :=
  h.pads D S (by simpa using Nat.one_le_two_pow) (by simpa using Nat.one_le_two_pow)

/-- The sum of the products of a pad is blind to the window of the pad. -/
theorem Pads.diag_mem {A B : Type} [Finite A] [Finite B] (p : Pads T D S A B size s ε) (x : F) (k : T.Key) (a : A)
    (b : B) : p.diag x k a b ∈ Bl (D x) :=
  sum_mem fun y _ => Bl.mul (Bl.mono (p.P_mem x k y a) Finset.subset_union_left)
    (Bl.mono (p.Q_mem x k y b) Finset.subset_union_left)

/-- A single pad looks like a uniform table blind to its window. -/
theorem Pads.hides_single (p : Pads T D S Unit Unit size s ε) (x : F) :
    (law fun q : T.Key × T.mask (D x) => (q.2 : Table X) + p.diag x q.1 () ()) ≈[s, ε]
      law fun t : Bl (D x) => (t : Table X) := by
  have := (p.hides x).map_proj (IsProj.apply ((), ()))
  simp only [law_map] at this
  rwa [law_comp (law_apply (K := fun _ : Unit × Unit => Bl (D x)) ((), ())) Subtype.val,
    law_comp_snd (fun _ => law_apply (K := fun _ : Unit × Unit => T.mask (D x)) ((), ()))
      fun q : T.Key × T.mask (D x) => (q.2 : Table X) + ∑ y, p.P x q.1 y () * p.Q x q.1 y ()] at this

end Keys

namespace IndependentFactors

open Keys Classical

namespace Pairs
variable {X : Type} (P : Pairs X) {Cl : Type} (cls : P.O → Cl)

/-- The space of the cross terms of `o`, which multiply its right components by the left components of the other origins
in its class. -/
def cross [DecidableEq X] (o : P.O) : Keys.Sub X :=
  ⨆ (i) (_ : P.orgA i ≠ o) (_ : cls (P.orgA i) = cls o) (j) (_ : P.orgB j = o), Bl (P.α i ∩ P.β j)

/-- The space of the aggregate of a class. -/
def classSpace (c : Cl) : Keys.Sub X :=
  ⨆ (i) (_ : cls (P.orgA i) = c), Bl (P.α i)

/-- The aggregate of the class `c`, when the table `v i` is posted for each left component `i`. -/
noncomputable def classSum (v : P.A → Table X) (c : Cl) : Table X := ∑ i with cls (P.orgA i) = c, v i

/-- The foreign part of the aggregate of `o`, which the other origins of its class have posted. -/
noncomputable def others (v : P.A → Table X) (o : P.O) : Table X :=
  ∑ i with P.orgA i ≠ o ∧ cls (P.orgA i) = cls o, v i

/-- **Lemma 20.4(a).** An aggregate consists of the posts of one origin and the foreign part. -/
theorem classSum_eq (v : P.A → Table X) (o : P.O) :
    P.classSum cls v (cls o) = ∑ i with P.orgA i = o, v i + P.others cls v o := by
  simp only [classSum, others, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : P.orgA i = o <;> simp [h]

variable {P cls}

/-- For valid data, each right factor lies in its space. -/
theorem Valid.right_mem {d : P.Data} (hd : P.Valid d) (o : P.O) : P.right d o ∈ P.rightSpace o :=
  sum_mem fun j hj => Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (Finset.mem_filter.1 hj).2 (hd.2 j))

/-- **Lemma 20.4(b).** The foreign part times the right factor is a sum of cross terms. -/
theorem Valid.others_mul_mem [DecidableEq X] {d : P.Data} (hd : P.Valid d) {v : P.A → Table X}
    (hv : ∀ i, v i ∈ Bl (P.α i)) (o : P.O) : P.others cls v o * P.right d o ∈ P.cross cls o := by
  rw [others, right, Finset.sum_mul_sum]
  refine sum_mem fun i hi => sum_mem fun j hj => ?_
  obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.1 hi).2
  exact (le_iSup₂_of_le i h₁ (le_iSup₂_of_le h₂ j (le_iSup_of_le (Finset.mem_filter.1 hj).2 le_rfl)) :
    _ ≤ P.cross cls o) (Bl.mul_inter (hv i) (hd.2 j))

variable [Finite X]

@[fun_prop] theorem isAffine_left (o : P.O) : IsAffine fun d => P.left d o := .sum _ fun _ => by fun_prop
@[fun_prop] theorem isAffine_right (o : P.O) : IsAffine fun d => P.right d o := .sum _ fun _ => by fun_prop

variable [Finite Cl]

/-- The aggregates are 1-local in each posted table. -/
theorem isShift_classSum [DecidableEq P.A] (v : P.A → Table X) (i : P.A) :
    IsShift fun a => P.classSum cls (Function.update v i a) := IsShift.pi fun c => by
  unfold classSum
  by_cases h : cls (P.orgA i) = c
  · simp only [Finset.sum_update_of_mem (show i ∈ ({i | cls (P.orgA i) = c} : Finset P.A) by simpa)]
    fun_prop
  · simp only [Finset.sum_update_of_notMem (show i ∉ ({i | cls (P.orgA i) = c} : Finset P.A) by simpa)]
    fun_prop

/-- If each component is masked by a uniform table, then the aggregates are independent and uniform in their spaces. -/
theorem law_classSum {v : P.A → Table X} (hv : ∀ i, v i ∈ Bl (P.α i)) :
    (law fun t : ∀ i, Bl (P.α i) => P.classSum cls fun i => v i + t i) =
      law fun (u : ∀ c, P.classSpace cls c) c => (u c : Table X) := by
  rw [unifOn_pi]
  -- The uniform tables absorb the fixed ones.
  refine .trans (law_comp (law_add_left fun i => (⟨v i, hv i⟩ : Bl (P.α i)))
    fun t => P.classSum cls fun i => (t i : Table X)) ?_
  -- Summing by classes is a linear map onto the product of the spaces of the classes.
  refine law_eq_unifOn (AddMonoidHom.mk' (fun t : ∀ i, Bl (P.α i) => P.classSum cls fun i => (t i : Table X))
    fun _ _ => funext fun c => Finset.sum_add_distrib) fun y => ⟨fun hy => ?_, ?_⟩
  · have split (c) : ∃ t : ∀ i, Bl (P.α i), ∑ i with cls (P.orgA i) = c, (t i : Table X) = y c := by
      simpa using (Submodule.mem_iSup_finset_iff_exists_sum (s := {i | cls (P.orgA i) = c}) _ (y c)).1
        (by simpa [classSpace] using hy c trivial)
    choose t ht using split
    refine ⟨fun i => t (cls (P.orgA i)) i, funext fun c => .trans (Finset.sum_congr rfl fun i hi => ?_) (ht c)⟩
    simp only [(Finset.mem_filter.1 hi).2]
  · rintro ⟨t, rfl⟩ c -
    exact sum_mem fun i hi => Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem (Finset.mem_filter.1 hi).2 (t i).2)

/-- **Lemma 20.4(c).** Let each left component have its own coins, which give a post `v i` and further information
`w i`. If each post looks uniform and independent of that information, then so do the aggregates. -/
theorem indist_classSum {K K' B : P.A → Type} [∀ i, Finite (K i)] [∀ i, Nonempty (K i)] [∀ i, Finite (K' i)]
    [∀ i, Nonempty (K' i)] [∀ i, Bits (B i)] {v : ∀ i, K i → Table X} {w : ∀ i, K i → B i} {w' : ∀ i, K' i → B i}
    {s : ℕ} {e : P.A → ℝ} (h : ∀ i, (law fun k => (v i k, w i k)) ≈[s, e i]
      law fun p : Bl (P.α i) × K' i => ((p.1 : Table X), w' i p.2)) :
    (law fun k : ∀ i, K i => (P.classSum cls fun i => v i (k i), fun i => w i (k i))) ≈[s, ∑ i, e i]
      law fun p : (∀ c, P.classSpace cls c) × ∀ i, K' i => (fun c => (p.1 c : Table X), fun i => w' i (p.2 i)) := by
  -- Replace the posts one at a time. The view is 1-local in each of them.
  have main := Indist.pi_shift h (Φ := fun y => (P.classSum cls fun i => (y i).1, fun i => (y i).2)) fun y i => by
    have split (a : Table X × B i) : (fun j => (Function.update y i a j).1) = Function.update (fun j => (y j).1) i a.1 ∧
        (fun j => (Function.update y i a j).2) = Function.update (fun j => (y j).2) i a.2 := by
      constructor <;> funext j <;> by_cases hj : j = i <;> first | (subst hj; simp) | simp [hj]
    simp only [split]
    exact ((isShift_classSum _ i).comp IsShift.id.fst).prodMk (IsProj.isShift (by fun_prop))
  -- Uniform posts give uniform aggregates.
  convert main using 1
  rw [← law_equiv (Equiv.arrowProdEquivProdArrow _ (fun i => Bl (P.α i)) K').symm, law_prod', law_prod']
  refine Law.bind_congr _ fun k => ?_
  simpa using law_comp_congr (law_classSum (cls := cls) (v := 0) fun _ => zero_mem _).symm
    fun u => (u, fun i => w' i (k i))

end Pairs

end IndependentFactors

end Pke
