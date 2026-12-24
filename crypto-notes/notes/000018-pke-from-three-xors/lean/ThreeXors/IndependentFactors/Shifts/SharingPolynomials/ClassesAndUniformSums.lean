import ThreeXors.Background.Probability.HybridOverSubspaces
import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.SplitMasksAndSharings

/-! # Multidegrees, products and uniform sums

Basic facts for split masks. Multidegrees with different classes can be added if their sets of classes are disjoint
(Section 23.6), and the windows of a product are the intersections of those of its factors (Lemma 23.2(c)). The value of
a split mask lies in its space, and a sum of independent uniform tables is uniform in the sum of their spaces. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys MvPolynomial Pointwise

section Distinct
variable {Cl : Type} {A A' : Set Cl} {d d' : ℕ} {t t' : Multiset Cl} {c : Cl}

theorem Distinct.mono (hA : A ⊆ A') (hd : d ≤ d') : Distinct A d ⊆ Distinct A' d' :=
  fun _ h => ⟨h.1, h.2.1.trans hd, fun c hc => hA (h.2.2 c hc)⟩

theorem Distinct₁.mono (hA : A ⊆ A') (hd : d ≤ d') : Distinct₁ A d ⊆ Distinct₁ A' d' :=
  fun _ h => ⟨h.1, Distinct.mono hA hd h.2⟩

theorem zero_mem_distinct : 0 ∈ Distinct A d := ⟨Multiset.nodup_zero, d.zero_le, by simp⟩

theorem singleton_mem_distinct₁ (h : c ∈ A) : {c} ∈ Distinct₁ A 1 :=
  ⟨Multiset.singleton_ne_zero c, Multiset.nodup_singleton c, le_rfl, by simpa⟩

/-- The classes in a product of monomials are still different if those of the factors come from disjoint sets. -/
theorem add_mem_distinct (h : t ∈ Distinct A d) (h' : t' ∈ Distinct A' d') (dis : Disjoint A A') :
    t + t' ∈ Distinct (A ∪ A') (d + d') :=
  ⟨Multiset.nodup_add.2 ⟨h.1, h'.1, Multiset.disjoint_left.2 fun hc hc' =>
      Set.disjoint_left.1 dis (h.2.2 _ hc) (h'.2.2 _ hc')⟩,
    (Multiset.card_add ..).trans_le (Nat.add_le_add h.2.1 h'.2.1),
    fun c hc => (Multiset.mem_add.1 hc).imp (h.2.2 c) (h'.2.2 c)⟩

theorem add_mem_distinct₁ (h : t ∈ Distinct₁ A d) (h' : t' ∈ Distinct A' d') (dis : Disjoint A A') :
    t + t' ∈ Distinct₁ (A ∪ A') (d + d') :=
  ⟨fun e => h.1 (add_eq_zero.1 e).1, add_mem_distinct h.2 h' dis⟩

/-- The rule for adding sets of multidegrees, from the beginning of Section 23.6. -/
theorem distinct₁_add_subset (dis : Disjoint A A') :
    Distinct₁ A d + Distinct A' d' ⊆ Distinct₁ (A ∪ A') (d + d') := by
  rintro _ ⟨t, h, t', h', rfl⟩
  exact add_mem_distinct₁ h h' dis

end Distinct

variable {X N Sy Cl : Type} [DecidableEq X] {S : Symbols X N Cl} {F G F' G' : Finset X} {T T' : Set (Multiset Cl)}
  {f g : Poly X N}

/-- Lemma 23.2(c): the windows of a product are the intersections of the windows of its factors, and the multidegrees
add up. -/
theorem Symbols.mul_mem_Mon_inter (hf : f ∈ S.Mon F G T) (hg : g ∈ S.Mon F' G' T') :
    f * g ∈ S.Mon (F ∩ F') (G ∩ G') (T + T') :=
  Symbols.Mon_mono subset_rfl (by grind) subset_rfl (Symbols.mul_mem_Mon hf hg)

/-- Multiplying by a table intersects the windows and leaves the multidegrees alone. -/
theorem Symbols.mul_C_mem_Mon (hf : f ∈ S.Mon F G T) {a : Table X} (ha : a ∈ Bl (F' ∪ G')) :
    f * C a ∈ S.Mon (F ∩ F') (G ∩ G') T := by
  simpa [show ({0} : Set (Multiset Cl)) = 0 from rfl] using
    Symbols.mul_mem_Mon_inter hf (Symbols.C_mem_Mon (S := S) ha)

/-- Multiplying a sum of components by `g` gives a sum of products, so it lies in `W` if each product does. -/
theorem mul_mem_of_mem_iSup {R ι : Type} [CommRing R] [Algebra F2 R] {V : ι → Submodule F2 R} {W : Submodule F2 R}
    {f g : R} (hf : f ∈ ⨆ i, V i) (h : ∀ i, ∀ u ∈ V i, u * g ∈ W) : f * g ∈ W :=
  (iSup_le h : ⨆ i, V i ≤ W.comap (LinearMap.mulRight F2 g)) hf

/-- Lemma 23.2(e) for a sum of pieces: under a valid assignment each piece is blind to its window `F i`. -/
theorem Symbols.eval_mem_iSup {ι : Type} {F G : ι → Finset X} {val : N → Table X} (hval : S.Valid val)
    (hf : f ∈ ⨆ i, S.Mon (F i) (G i) T) : eval val f ∈ ⨆ i, Bl (F i) := by
  induction hf using Submodule.iSup_induction' with
  | mem i f hf => exact Submodule.mem_iSup_of_mem i (Symbols.eval_mem_Bl hval hf)
  | zero => simp
  | add f g _ _ hf hg => simpa using add_mem hf hg

variable [Fintype X]

/-- Symbols can stand for themselves. -/
theorem Symbols.stands_X (S : Symbols X N Cl) : S.Stands S MvPolynomial.X := S.X_mem_Mon

omit [DecidableEq X] [Fintype X] in
/-- Evaluation, as a map of algebras over the tables. -/
theorem Symbols.value_eq_aeval (S : Symbols X Sy Cl) (u : ∀ ν, Bl (S.win ν)) (f : Poly X Sy) :
    S.value u f = aeval (fun ν => (u ν : Table X)) f := rfl

/-- The value of a split mask lies in its space. -/
theorem Draw.Maps.value_mask_mem {J Cp : Type} [Fintype Sy] [Fintype J] {D : Draw X Cl Sy J Cp} {s : ℕ} {ε : ℝ}
    (M : D.Maps s ε) (k : M.K) (u : ∀ ν, Bl (D.sym.win ν)) : D.sym.value u (M.mask k) ∈ D.space :=
  Symbols.eval_mem_iSup (fun ν => (u ν).2) (by simpa using M.mask_mem D.sym.stands_X k)

theorem Draw.Holds.mono {J Cp : Type} [Fintype Sy] [Fintype J] {D : Draw X Cl Sy J Cp} {s s' : ℕ} {ε ε' : ℝ}
    (h : D.Holds s ε) (hs : s' ≤ s) (hε : ε ≤ ε') : D.Holds s' ε' := by
  obtain ⟨M⟩ := h
  refine ⟨{ M with hides t := ?_ }⟩
  obtain ⟨Ξ, _, _, U, hU, H⟩ := M.hides t
  exact ⟨Ξ, ‹_›, ‹_›, U, hU, fun b hb => (H b hb).mono hs hε⟩

theorem Sharing.Holds.mono {O I I' J Cp Kd Pc : Type} [Fintype O] [Fintype Sy] [Fintype J] [Fintype Kd]
    {Z : Sharing X Cl O I I' Sy J Cp Kd Pc} {s s' : ℕ} {ε ε' : ℝ} (h : Z.Holds s ε) (hs : s' ≤ s) (hε : ε ≤ ε') :
    Z.Holds s' ε' := by
  obtain ⟨M⟩ := h
  refine ⟨{ M with hides t := ?_ }⟩
  obtain ⟨Ξ, _, _, U, hU, H⟩ := M.hides t
  exact ⟨Ξ, ‹_›, ‹_›, U, hU, fun a b ha hb => (H a b ha hb).mono hs hε⟩

omit [DecidableEq X] in
/-- A sum of independent uniform members of spaces is uniform in the sum of the spaces. -/
theorem law_sum_iSup {ι : Type} [Fintype ι] (V : ι → Keys.Sub X) :
    (law fun t : ∀ i, V i => ∑ i, (t i : Table X)) = law fun u : (⨆ i, V i : Keys.Sub X) => (u : Table X) := by
  refine law_eq_unifOn (AddMonoidHom.mk' (fun t : ∀ i, V i => ∑ i, (t i : Table X))
    fun _ _ => Finset.sum_add_distrib) fun y => ⟨fun hy => ?_, ?_⟩
  · simpa using (Submodule.mem_iSup_finset_iff_exists_sum (s := Finset.univ) V y).1 (by simpa using hy)
  · rintro ⟨t, rfl⟩
    exact sum_mem fun i _ => Submodule.mem_iSup_of_mem i (t i).2

end Pke.IndependentFactors
