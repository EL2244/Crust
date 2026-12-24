import ThreeXors.IndependentFactors.Share.StagesAlongLevels
import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.ClassesAndUniformSums
import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.WindowsOfOneStep

/-! # Common factors from a key

Lemma 20.16, in the form that split masks need. The uniform common factors of a row scheme, those of its columns, are
replaced by pads. Each pad is a sum of products that come from a key and of one mask ζ for each leaf, which will be a
symbol. The rows still look uniform, by a hybrid argument over the columns (`Rows.Holds.keyed`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys MvPolynomial

variable {X Name Col Mask : Type} [DecidableEq X]

/-- The tables that a key gives to a row scheme: the common factors `A` outside the columns, and the factors `P` and `Q`
of the pads of the columns, with the cuts `S`. -/
structure Rows.Keyed (G : Rows X Name Col Mask) (T : PadTree X) (S : Col → T.Node → Finset X) : Type 1 where
  K : Type
  [finite : Finite K] [nonempty : Nonempty K]
  A : K → Name → Table X
  P : K → Col → T.Node → Table X
  Q : K → Col → T.Node → Table X
  A_mem : ∀ k y, A k y ∈ Bl (G.common (.inl y))
  P_mem : ∀ k w ν, P k w ν ∈ Bl (T.win (G.common (.inr w)) (S w) ν 0)
  Q_mem : ∀ k w ν, Q k w ν ∈ Bl (T.win (G.common (.inr w)) (S w) ν 1)

attribute [instance] Rows.Keyed.finite Rows.Keyed.nonempty

namespace Rows.Keyed
variable {G : Rows X Name Col Mask} {T : PadTree X} {S : Col → T.Node → Finset X} (f : G.Keyed T S) (k : f.K)

/-- The table P_ξ in the first factor of a product, which is 1 outside the columns. -/
def first : Name ⊕ Col × T.Node → Table X := Sum.elim (fun _ => 1) fun x => f.P k x.1 x.2

/-- The second factor Q_ξ of a product. Outside the columns it is the common factor itself. -/
def second : Name ⊕ Col × T.Node → Table X := Sum.elim (f.A k) fun x => f.Q k x.1 x.2

variable {R R' : Type} [CommRing R] [Algebra (Table X) R] [CommRing R'] [Algebra (Table X) R']

/-- The common factors G_y, for the masks `W` of the pads. These may be tables or polynomials. -/
def common (W : Col → T.Leaf → R) : Name ⊕ Col → R :=
  Sum.elim (fun y => algebraMap _ R (f.A k y)) fun w => ∑ l, W w l + algebraMap _ R (∑ ν, f.P k w ν * f.Q k w ν)

/-- The common factors commute with substitution. -/
theorem map_common (φ : R →ₐ[Table X] R') (W : Col → T.Leaf → R) (y) :
    φ (f.common k W y) = f.common k (fun w l => φ (W w l)) y := by
  cases y <;> simp only [common, Sum.elim_inl, Sum.elim_inr, map_add φ, map_sum φ, AlgHom.commutes]

/-- Equation (20.4): expanding the pads turns Σ B_y G_y into a sum of products and the terms with the masks of the
pads. -/
theorem sum_mul_common [Fintype Name] [Fintype Col] (W : Col → T.Leaf → R) (B : Name ⊕ Col → R) :
    ∑ y, B y * f.common k W y = ∑ x, B (Rows.row x) * algebraMap _ R (f.first k x) * algebraMap _ R (f.second k x) +
      ∑ w, B (.inr w) * ∑ l, W w l := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, common, first, second, Rows.row, Sum.elim_inl, Sum.elim_inr,
    Sum.map_inl, Sum.map_inr, id, mul_add, Finset.sum_add_distrib, map_sum, map_mul, map_one, one_mul, mul_assoc,
    Finset.mul_sum _ fun _ => algebraMap _ R _ * _]
  abel

/-- The sum of the products in the pad of a column is blind to the common window of that column. -/
theorem padProducts_mem (w : Col) : ∑ ν, f.P k w ν * f.Q k w ν ∈ Bl (G.common (.inr w)) :=
  sum_mem fun ν _ => Bl.mul (Bl.mono (f.P_mem k w ν) Finset.subset_union_left)
    (Bl.mono (f.Q_mem k w ν) Finset.subset_union_left)

/-- The common factors are blind to their windows. -/
theorem common_mem {W : Col → T.Leaf → Table X} (hW : ∀ w l, W w l ∈ Bl (G.common (.inr w) ∪ T.leaf l)) :
    ∀ y, f.common k W y ∈ Bl (G.common y)
  | .inl y => f.A_mem k y
  | .inr w => add_mem (sum_mem fun l _ => Bl.mono (hW w l) Finset.subset_union_left) (f.padProducts_mem k w)

variable [Fintype X]

/-- P_ξ is blind to its window. -/
theorem first_mem : ∀ x, f.first k x ∈ Bl (G.firstWin T S x ∪ G.firstBaseWin T x)
  | .inl _ => fun _ _ _ => rfl
  | .inr x => Bl.mono (f.P_mem k x.1 x.2) (Finset.union_subset subset_rfl Finset.subset_union_left)

omit [Fintype X] in
/-- Q_ξ is blind to its window. -/
theorem second_mem : ∀ x, f.second k x ∈ Bl (G.second T S x)
  | .inl y => f.A_mem k y
  | .inr x => f.Q_mem k x.1 x.2

/-- As a polynomial, a common factor has its common window and at most one symbol in each monomial. So it can be the
cofactor of a split mask. -/
theorem common_mem_Mon {N Cl : Type} {S₀ : Symbols X N Cl} {W : Col → T.Leaf → Poly X N} {c : Cl}
    (hW : ∀ w l, W w l ∈ S₀.Mon (G.common (.inr w) ∪ T.leaf l) .univ {{c}}) :
    ∀ y, f.common k W y ∈ S₀.Mon (G.common y) ∅ (Distinct {c} 1) := by
  have const {F : Finset X} {a : Table X} (h : a ∈ Bl F) : C a ∈ S₀.Mon F ∅ (Distinct {c} 1) :=
    Symbols.Mon_mono subset_rfl subset_rfl (Set.singleton_subset_iff.2 zero_mem_distinct)
      (Symbols.C_mem_Mon (by simpa using h))
  rintro (y | w)
  · exact const (f.A_mem k y)
  · exact add_mem (sum_mem fun l _ => Symbols.Mon_mono Finset.subset_union_left
      (by rw [Finset.union_empty]; exact Finset.subset_union_left.trans Finset.subset_union_left)
      (Set.singleton_subset_iff.2 (singleton_mem_distinct₁ (Set.mem_singleton c)).2) (hW w l))
      (const (f.padProducts_mem k w))

variable [Fintype Name] [Fintype Col] [Fintype Mask] {I : Type} [Fintype I]

/-- With these common factors, the rows look independent and uniform among the tables blind to their windows `E i`. The
own factors have the windows `R i y`. -/
def Hides (E : I → Finset X) (R : I → Name ⊕ Col → Finset X) (s : ℕ) (ε : ℝ) : Prop :=
  (law fun (p : (f.K × ∀ w l, Bl (G.common (.inr w) ∪ T.leaf l)) × (∀ i m, Bl (G.mask m ∪ E i)) × ∀ i y, Bl (R i y))
    i =>
    ∑ m, (p.2.1 i m : Table X) + ∑ y, (p.2.2 i y : Table X) * f.common p.1.1 (fun w l => (p.1.2 w l : Table X)) y)
      ≈[s, ε] law fun (t : ∀ i, Bl (E i)) i => (t i : Table X)

end Rows.Keyed

variable [Fintype X] [Fintype Name] [Fintype Col] [Fintype Mask] {G : Rows X Name Col Mask} {T : PadTree X}
  {I : Type} [Fintype I] {idx idx' size s : ℕ} {ε η : ℝ}

/-- Lemma 20.16: a secure row scheme stays secure when its uniform common factors are replaced by pads, with a loss of
`ε` for each column. -/
theorem Rows.Holds.keyed (h : G.Holds idx s η) (pad : T.Holds idx' size s ε) (S : Col → T.Node → Finset X)
    (few : Fintype.card I ≤ 2 ^ idx) {E : I → Finset X} (base : ∀ i, G.base ⊆ E i) (common : ∀ i y, E i ⊆ G.common y)
    {R : I → Name ⊕ Col → Finset X} (hR : ∀ i y, R i y = G.own y ∪ E i) :
    ∃ f : G.Keyed T S, f.Hides E R s (η + Fintype.card Col * ε) := by
  classical
  obtain rfl : R = fun i y => G.own y ∪ E i := funext₂ hR
  -- a key consists of the coins of the common factors outside the columns and a key for the pad of each column
  obtain ⟨Ω, _, _, A, hA, rows⟩ := h I few E common
  obtain ⟨p⟩ := pad.single (fun w => G.common (.inr w)) S
  refine ⟨{ K := Ω × (Col → T.Key), A k := A k.1, P k w ν := p.P w (k.2 w) ν (), Q k w ν := p.Q w (k.2 w) ν ()
            A_mem k := hA k.1, P_mem k w ν := p.P_mem _ _ _ _, Q_mem k w ν := p.Q_mem _ _ _ _ }, ?_⟩
  -- the windows of the rows contain the base
  rw [show (law fun (t : ∀ i, Bl (G.base ∪ E i)) i => (t i : Table X)) =
      law fun (t : ∀ i, Bl (E i)) i => (t i : Table X) by
    rw [unifOn_pi, unifOn_pi, _root_.funext fun i => congrArg Bl (Finset.union_eq_right.2 (base i))]] at rows
  -- each pad looks uniform, also when its mask is drawn as a sum over the leaves
  have single (w : Col) : (law fun q : T.Key × ∀ l, Bl (G.common (.inr w) ∪ T.leaf l) =>
      ∑ l, (q.2 l : Table X) + p.diag w q.1 () ()) ≈[s, ε] law fun t : Bl (G.common (.inr w)) => (t : Table X) := by
    refine (Indist.of_eq (law_prod_congr fun k => ?_)).trans (p.hides_single w) |>.mono le_rfl (zero_add ε).le
    exact law_comp_congr (law_sum_iSup _) (· + p.diag w k () ())
  -- fix everything but the pads, and replace them one at a time
  let e : (Ω × ∀ w, T.Key × ∀ l, Bl (G.common (.inr w) ∪ T.leaf l)) ≃
      (Ω × (Col → T.Key)) × ∀ w l, Bl (G.common (.inr w) ∪ T.leaf l) :=
    ((Equiv.refl Ω).prodCongr (Equiv.arrowProdEquivProdArrow ..)).trans (Equiv.prodAssoc ..).symm
  rw [add_comm, Keyed.Hides, ← law_equiv (e.prodCongr (.refl _))]
  refine Indist.trans (Indist.law_prod' fun q => Indist.law_prod fun ω => ?_) rows
  have := Indist.pi_shift single
    (Φ := fun z i => ∑ m, (q.1 i m : Table X) + ∑ y, (q.2 i y : Table X) * y.elim (A ω) z) fun z w => by
      -- the rows are 1-local in each pad, which is only multiplied by a fixed own factor
      refine .pi fun i => .const_add _ ?_
      have split (a : Table X) : ∑ y, (q.2 i y : Table X) * y.elim (A ω) (Function.update z w a) =
          q.2 i (.inr w) * a + ∑ y ∈ Finset.univ.erase (.inr w), (q.2 i y : Table X) * y.elim (A ω) z := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (.inr w))]
        congr 1
        · simp
        · refine Finset.sum_congr rfl fun y hy => ?_
          rcases y with y | w'
          · rfl
          · simp [show w' ≠ w by simpa using hy]
      simp only [split]
      exact .add_const (IsProj.isShift (.pi fun x => .const_mul _ (.apply x))) _
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  exact this

end Pke.IndependentFactors
