import ThreeXors.IndependentFactors.Rows.RowsAndTheirWindows
import ThreeXors.IndependentFactors.Share.SumsOverClasses

/-! # Common factors from a seed

Lemma 20.16. The uniform common factors of a row scheme are replaced by pads (`Rows.Factors`), so that every product in
a row splits into products whose windows are cut by sets of our choice. The rows still look uniform
(`Rows.Holds.factors`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys

variable {X Name Col Mask : Type} [DecidableEq X]

/-- The common factors of the row scheme `G` as functions of a seed from `K`. The keyed ones are the tables `A`. Each
uniform one is a pad with the mask `W`, the factors `P` and `Q`, and the cuts `S`. -/
structure Rows.Factors (G : Rows X Name Col Mask) (T : PadTree X) (S : Col → T.Node → Finset X) : Type 1 where
  K : Type
  [finite : Finite K] [nonempty : Nonempty K]
  A : K → Name → Table X
  W : K → Col → Table X
  P : K → Col → T.Node → Table X
  Q : K → Col → T.Node → Table X
  A_mem : ∀ k y, A k y ∈ Bl (G.common (.inl y))
  W_mem : ∀ k w, W k w ∈ T.mask (G.common (.inr w))
  P_mem : ∀ k w ν, P k w ν ∈ Bl (T.win (G.common (.inr w)) (S w) ν 0)
  Q_mem : ∀ k w ν, Q k w ν ∈ Bl (T.win (G.common (.inr w)) (S w) ν 1)

attribute [instance] Rows.Factors.finite Rows.Factors.nonempty

namespace Rows.Factors
variable {G : Rows X Name Col Mask} {T : PadTree X} {S : Col → T.Node → Finset X} (f : G.Factors T S)

/-- The common factors that the seed `k` defines. -/
def common (k : f.K) : Name ⊕ Col → Table X :=
  Sum.elim (f.A k) fun w => f.W k w + ∑ ν, f.P k w ν * f.Q k w ν

/-- Each common factor is blind to its common window. -/
theorem common_mem (k : f.K) : ∀ y, f.common k y ∈ Bl (G.common y)
  | .inl y => f.A_mem k y
  | .inr w => add_mem (T.mask_le _ (f.W_mem k w)) (sum_mem fun ν _ =>
      Bl.mul (Bl.mono (f.P_mem k w ν) Finset.subset_union_left) (Bl.mono (f.Q_mem k w ν) Finset.subset_union_left))

/-- The products into which the inner product of `B` with the common factors splits when the pads are multiplied out,
each as a pair of factors. They will be the shares. -/
def prods (k : f.K) (B : Name ⊕ Col → Table X) : Name ⊕ Col × T.Node → Fin 2 → Table X
  | .inl y => ![B (.inl y), f.A k y]
  | .inr x => ![B (.inr x.1) * f.P k x.1 x.2, f.Q k x.1 x.2]

/-- The right factors of `prods`, which depend only on the seed. -/
def second (k : f.K) : Name ⊕ Col × T.Node → Table X := Sum.elim (f.A k) fun x => f.Q k x.1 x.2

variable [Fintype Name] [Fintype Col]

/-- Equation (20.4). An inner product with the common factors is the sum of `prods` and of products with the masks of
the pads. -/
theorem sum_mul_common (k : f.K) (B : Name ⊕ Col → Table X) :
    ∑ y, B y * f.common k y = ∑ x, f.prods k B x 0 * f.prods k B x 1 + ∑ w, B (.inr w) * f.W k w := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, common, prods, Sum.elim_inl, Sum.elim_inr, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, Matrix.cons_val_zero, Matrix.cons_val_one, mul_assoc]
  abel

variable [Fintype X]

/-- For a fixed seed, `prods` is a projection of `B`, so it can be applied to indistinguishable samples without loss. -/
theorem isProj_prods (k : f.K) : IsProj (f.prods k) := IsProj.pi fun x => IsProj.pi fun a => IsProj.pi fun z => by
  rcases x with y | x <;> fin_cases a <;> simp only [prods, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.mul_apply, mul_comm _ (f.P _ _ _ _)] <;> fun_prop

variable [Fintype Mask] {I : Type} [Fintype I]

/-- The rows formed with these common factors look uniform. Row `i` is blind to `E i`, and its own factors have the
windows `R i`. -/
def Hides (E : I → Finset X) (R : I → Name ⊕ Col → Finset X) (s : ℕ) (ε : ℝ) : Prop :=
  (law fun (p : f.K × (∀ i m, Bl (G.mask m ∪ E i)) × ∀ i y, Bl (R i y)) i =>
    ∑ m, (p.2.1 i m : Table X) + ∑ y, (p.2.2 i y : Table X) * f.common p.1 y) ≈[s, ε]
      law fun (t : ∀ i, Bl (E i)) i => (t i : Table X)

end Rows.Factors

variable [Fintype X] [Fintype Name] [Fintype Col] [Fintype Mask] {G : Rows X Name Col Mask} {T : PadTree X}
  {I : Type} [Fintype I] {idx idx' size s : ℕ} {ε η : ℝ}

/-- **Lemma 20.16.** The rows of a secure scheme still look uniform when the uniform common factors are pads. The rows
are 1-local in each common factor, so the pads can be replaced by uniform tables one at a time. -/
theorem Rows.Holds.factors (h : G.Holds idx s η) (pad : T.Holds idx' size s ε) (S : Col → T.Node → Finset X)
    (few : Fintype.card I ≤ 2 ^ idx) {E : I → Finset X} (base : ∀ i, G.base ⊆ E i) (common : ∀ i y, E i ⊆ G.common y)
    {R : I → Name ⊕ Col → Finset X} (hR : ∀ i y, R i y = G.own y ∪ E i) :
    ∃ f : G.Factors T S, f.Hides E R s (η + Fintype.card Col * ε) := by
  classical
  obtain rfl : R = fun i y => G.own y ∪ E i := funext₂ hR
  -- Take the keyed common factors from the security of the scheme, and a single pad for each uniform one.
  obtain ⟨Ω, _, _, A, hA, rows⟩ := h I few E common
  obtain ⟨p⟩ := pad.single (fun w => G.common (.inr w)) S
  refine ⟨{ K := Ω × ∀ w, T.Key × T.mask (G.common (.inr w)), A k := A k.1, W k w := (k.2 w).2
            P k w ν := p.P w (k.2 w).1 ν (), Q k w ν := p.Q w (k.2 w).1 ν (), A_mem k := hA k.1
            W_mem k w := (k.2 w).2.2, P_mem k w ν := p.P_mem _ _ _ _, Q_mem k w ν := p.Q_mem _ _ _ _ }, ?_⟩
  -- Each set `E i` already contains the base.
  rw [show (law fun (t : ∀ i, Bl (G.base ∪ E i)) i => (t i : Table X)) =
      law fun (t : ∀ i, Bl (E i)) i => (t i : Table X) by
    rw [unifOn_pi, unifOn_pi, funext fun i => congrArg Bl (Finset.union_eq_right.2 (base i))]] at rows
  rw [add_comm]
  -- Fix the masks, the own factors and the keyed common factors, and replace the pads by uniform tables.
  refine Indist.trans (Indist.law_prod' fun q => Indist.law_prod fun ω => ?_) rows
  have := Indist.pi_shift p.hides_single
    (Φ := fun z i => ∑ m, (q.1 i m : Table X) + ∑ y, (q.2 i y : Table X) * y.elim (A ω) z) fun z w => by
      refine .pi fun i => .const_add _ ?_
      -- As a function of one common factor, a row is a fixed multiple of it plus a constant.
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
