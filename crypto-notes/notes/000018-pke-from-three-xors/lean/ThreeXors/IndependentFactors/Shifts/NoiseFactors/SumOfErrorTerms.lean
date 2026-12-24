import ThreeXors.IndependentFactors.Shifts.NoiseFactors.CancellingAtOneName

/-! # The seven rows list every unknown term

Step 2 in the proof of Theorem 25.17. The unknown terms of a noise factor add up to all that is unknown in it, except
the products of two planted tables: the sinks and planted tables times p_l, the planted tables times the opposite masks,
and the shift (`sum_debts`). Each summand may carry a table as a weight. This paper needs only the weights 1. -/

open scoped Classical

section
noncomputable section

namespace Pke.IndependentFactors.Lane

open Pke.Keys

/-- A table as a weight for each factor content, cofactor index and sink, such that an unknown term has the same weight
at its name as where it arises. -/
structure Weights {X : Type} (g : Geo X) : Type where
  cont : g.Cont → Table X
  leg : g.Leg → Table X
  root : g.Root → Table X
  site_root : ∀ ρ d h, cont (g.cont (g.siteRoot ρ d h)) = root ρ * leg d
  site_leg : ∀ u lam d h, cont (g.cont (g.siteLeg u lam d h)) = leg d
  site_half : ∀ u lam a, cont (g.cont (g.siteHalf u lam a)) = cont u.1
  opt : ∀ v lam d h, cont (g.optCont v lam d h) = leg d

/-- The factor content of a name. -/
def Geo.nameCont {X : Type} (g : Geo X) : g.Name → g.Cont := Sum.elim (fun v => g.cont v.1) Prod.fst

/-- A name has the weight of its factor content. -/
def Weights.name {X : Type} {g : Geo X} (W : Weights g) (n : g.Name) : Table X := W.cont (g.nameCont n)

/-- All weights are 1, as in the paper. -/
def Weights.one {X : Type} (g : Geo X) : Weights g :=
  ⟨1, 1, 1, fun _ _ _ => (mul_one _).symm, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

end Pke.IndependentFactors.Lane
end
end

noncomputable section

namespace Pke.IndependentFactors.Lane

open Pke.Keys Classical

section Sums
variable {X M : Type} {g : Geo X} [AddCommMonoid M]

/-- A sum over the terms at stacks, split into the rows (I) to (IV). -/
private theorem Geo.VDebt.sum_eq (F : g.VDebt → M) : ∑ x, F x =
    ∑ ρ, ∑ d, (if h : _ then F (.root ρ d h) else 0) + ∑ u, ∑ lam, ∑ d, (if h : _ then F (.leg u lam d h) else 0) +
      ∑ u, ∑ lam, ∑ lam', ∑ a, F (.half u lam lam' a) +
      ∑ v, ∑ σ, ∑ lam, ∑ lam', if h : _ then F (.tail v lam lam' σ h) else 0 := by
  let f : g.VDebt → g.Root × g.Leg ⊕ g.Prim × g.Core × g.Leg ⊕ g.Prim × g.Core × g.Core × Bool ⊕
      g.Pair × g.Site × g.Core × g.Core
    | .root ρ d _ => .inl (ρ, d)
    | .leg u l d _ => .inr (.inl (u, l, d))
    | .half u l l' a => .inr (.inr (.inl (u, l, l', a)))
    | .tail v l l' σ _ => .inr (.inr (.inr (v, σ, l, l')))
  have inj : f.Injective := fun x y h => by cases x <;> cases y <;> simp_all [f]
  rw [Fintype.sum_of_injective f inj F (Sum.elim (fun x => if h : _ then F (.root x.1 x.2 h) else 0) <|
    Sum.elim (fun x => if h : _ then F (.leg x.1 x.2.1 x.2.2 h) else 0) <|
      Sum.elim (fun x => F (.half x.1 x.2.1 x.2.2.1 x.2.2.2))
        fun x => if h : _ then F (.tail x.1 x.2.2.1 x.2.2.2 x.2.1 h) else 0) ?_ fun x => by cases x <;> simp [f, *]]
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type (α₂ := g.Leg),
      Fintype.sum_prod_type (α₂ := g.Core × _), Fintype.sum_prod_type (α₂ := g.Site × _),
      Fintype.sum_prod_type (α₂ := Bool), Fintype.sum_prod_type (α₂ := g.Core), add_assoc]
  · rintro (x | x | x | x) hx
    exacts [dite_eq_right fun h => hx ⟨.root _ _ h, rfl⟩, dite_eq_right fun h => hx ⟨.leg _ _ _ h, rfl⟩,
      (hx ⟨.half .., rfl⟩).elim, dite_eq_right fun h => hx ⟨.tail _ _ _ _ h, rfl⟩]

/-- A sum over the terms at inputs, split into the rows (V) to (VII). -/
private theorem Geo.IDebt.sum_eq (F : g.IDebt → M) : ∑ x, F x =
    ∑ v, ∑ i, ∑ lam, ∑ lam', (if h : _ then F (.mask v lam lam' i h) else 0) +
      ∑ v, ∑ i, ∑ lam, ∑ d, (if h : _ then if h' : _ then F (.leg v lam d i h h') else 0 else 0) +
      ∑ c, F (.shift c) := by
  let f : g.IDebt → g.Pair × g.V × g.Core × g.Core ⊕ g.Pair × g.V × g.Core × g.Leg ⊕ g.Cont
    | .mask v l l' i _ => .inl (v, i, l, l')
    | .leg v l d i _ _ => .inr (.inl (v, i, l, d))
    | .shift c => .inr (.inr c)
  have inj : f.Injective := fun x y h => by cases x <;> cases y <;> simp_all [f]
  rw [Fintype.sum_of_injective f inj F
    (Sum.elim (fun x => if h : _ then F (.mask x.1 x.2.2.1 x.2.2.2 x.2.1 h) else 0) <|
      Sum.elim (fun x => if h : _ then if h' : _ then F (.leg x.1 x.2.2.1 x.2.2.2 x.2.1 h h') else 0 else 0)
        fun c => F (.shift c)) ?_ fun x => by cases x <;> simp [f, *]]
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type (α₂ := g.Leg),
      Fintype.sum_prod_type (α₂ := g.Core × _), Fintype.sum_prod_type (α₂ := g.V × _),
      Fintype.sum_prod_type (α₂ := g.Core), add_assoc]
  · rintro (x | x | x) hx
    exacts [dite_eq_right fun h => hx ⟨.mask _ _ _ _ h, rfl⟩,
      dite_eq_right_iff.2 fun h => dite_eq_right fun h' => hx ⟨.leg _ _ _ _ h h', rfl⟩, (hx ⟨.shift _, rfl⟩).elim]

end Sums

namespace Print
open Setting

variable {X : Type} [Fintype X] [DecidableEq X] {T : Setting X} {s : ℕ} {ε : ℝ} (m : Print T s ε) (k : m.Key)

/-- A table `a` in the frame `g` meets the cofactor indices of the noise factor `l` exactly if `g` is the frame of
`l`. -/
private theorem sum_legs (g : T.G) (l : T.Ln) (a : Table X) (b : T.Leg → Table X) :
    ∑ d, (if g = T.frame (T.legLane d) then if T.legLane d = l then a * b d else 0 else 0) =
      if g = T.frame l then a * ∑ d with T.legLane d = l, b d else 0 := by
  rw [Finset.mul_sum, Finset.sum_filter, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases h : T.legLane d = l <;> simp [h]

variable {c rv tab val} (good : T.Good) (W : Weights T.toGeo) (runs : Runs c rv (m.live k c) tab val) (l : T.Ln)

/-- The known factor of a term at a stack, before the stack is expanded: Q̃ in row (IV), and 1 otherwise. -/
private def vertexTable : T.VDebt → Table X
  | .tail v lam .. => m.out₂ k v lam true
  | _ => 1

include runs in
/-- Summing the unknown terms over the edges of a site gives back the value of the site. -/
private theorem sum_edges (x : T.VDebt) :
    ∑ e, (if T.lane (Geo.target (.inl (x, e))) = l then W.name (Geo.target (.inl (x, e))) *
        (factor c val (Geo.target (.inl (x, e))) * m.debt k tab (.inl (x, e))) else 0) =
      if T.contLane (T.cont x.site) = l then
        W.cont (T.cont x.site) * (val x.site * m.vertexTable k x * m.cell k x.cell) else 0 := by
  rw [runs.val_eq, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun e _ => if_congr .rfl (congrArg (_ * ·) ?_) rfl
  cases x <;> simp only [Geo.target, Sum.map_inl, factor, debt, debtTable, vertexTable, Geo.VDebt.site, Sum.elim_inl,
    smul_mul_assoc] <;> congr 1 <;> ring

include good runs in
/-- The sum of the rows (I) to (IV). The known terms of the edge names with an empty tail complete row (IV). -/
private theorem sum_terms_at_stacks :
    ∑ x : T.VDebt, (if T.contLane (T.cont x.site) = l then
          W.cont (T.cont x.site) * (val x.site * m.vertexTable k x * m.cell k x.cell) else 0) +
        ∑ v with T.lane (.inl v) = l ∧ T.next v.1 v.2 = none,
          W.name (.inl v) * (m.mask k (.inl v) false * ∑ lam, m.out₂ k v lam true) =
      (∑ ρ with T.rootFrame ρ = T.frame l, W.root ρ * rv ρ) * ∑ d with T.legLane d = l, W.leg d * m.cell k (.inl d) +
        (∑ u with T.nameFrame (.inr u) = T.frame l, m.planted k c val (.inr u) false) *
          ∑ d with T.legLane d = l, W.leg d * m.cell k (.inl d) +
        ∑ u with T.lane (.inr u) = l, W.name (.inr u) * (m.planted k c val (.inr u) false * m.mask k (.inr u) true +
          m.mask k (.inr u) false * m.planted k c val (.inr u) true) +
        ∑ v with T.lane (.inl v) = l,
          W.name (.inl v) * (m.mask k (.inl v) false * m.planted k c val (.inl v) true) := by
  have tail (v lam lam' σ h) : T.cont (Geo.VDebt.tail v lam lam' σ h).site = T.cont v.1 := good.next_cont _ _ _ h
  have root (ρ d) (y : Table X) : W.root ρ * W.leg d * (rv ρ * y) = W.root ρ * rv ρ * (W.leg d * y) := by ring
  -- split into the four rows, and insert the values of the sites at which the programs start
  rw [Geo.VDebt.sum_eq, add_assoc]
  simp only [tail]
  simp only [Geo.VDebt.site, Geo.VDebt.cell, vertexTable, good.lane_root, good.lane_leg, good.lane_half, runs.root,
    runs.leg, runs.half, W.site_root, W.site_leg, W.site_half, root, mul_left_comm (W.leg _), mul_one, dite_eq_ite,
    sum_legs]
  simp only [Finset.sum_filter (s := (.univ : Finset (_ × _))), Finset.sum_filter (s := (.univ : Finset T.Root)),
    ← Finset.sum_add_distrib (s := .univ), Finset.sum_mul, ite_mul, zero_mul]
  -- row (I) is now in its final form
  congr 1
  congr 1
  congr 1
  -- row (II)
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.ite_sum_zero, planted, Finset.sum_mul]
    rfl
  -- row (III)
  · refine Finset.sum_congr rfl fun u _ => ?_
    simp only [← Finset.ite_sum_zero, Fintype.sum_bool, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [add_comm, mul_comm (m.mask k _ false)]
    rfl
  -- row (IV), or the known term if the tail is empty
  · refine Finset.sum_congr rfl fun v _ => ?_
    rcases e : T.next v.1 v.2 with _ | σ
    · simp [planted, hat, tailVal, e]
    · simp only [Option.some.injEq, ← Finset.ite_sum_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        reduceCtorEq, and_false, ite_false, add_zero, ← Finset.mul_sum, ← Finset.sum_mul, planted, hat,
        tailVal, e, Option.elim]
      rw [mul_comm (m.mask k _ false)]
      rfl

include good in
/-- The sum of the rows (V) to (VII). The known terms of the edge names that read no bit complete the rows (V) and
(VI). -/
private theorem sum_terms_at_inputs :
    ∑ y : T.IDebt, (if T.lane (Geo.target (.inr y)) = l then W.name (Geo.target (.inr y)) *
          (factor c val (Geo.target (.inr y)) * m.debt k tab (.inr y)) else 0) +
        (∑ v with T.nameFrame (.inl v) = T.frame l ∧ T.scal v.1 v.2 = none, ∑ lam, m.root k (.inl (v, lam))) *
          ∑ d with T.legLane d = l, W.leg d * m.cell k (.inl d) +
        ∑ v with T.lane (.inl v) = l ∧ T.scal v.1 v.2 = none,
          W.name (.inl v) * ((∑ lam, m.root k (.inl (v, lam))) * m.mask k (.inl v) true) =
      ∑ v with T.lane (.inl v) = l, W.name (.inl v) * (m.planted k c val (.inl v) false * m.mask k (.inl v) true) +
        (∑ v with T.nameFrame (.inl v) = T.frame l, m.planted k c val (.inl v) false) *
          ∑ d with T.legLane d = l, W.leg d * m.cell k (.inl d) +
        c T.v₀ • ∑ y with T.contLane y = l, W.cont y * m.cell k (.inr (.inl y)) := by
  -- the noise factor and the weight of a term, row by row
  have mask (v lam lam' i h) : T.lane (Geo.target (.inr (.mask v lam lam' i h))) = T.lane (.inl v) := rfl
  have leg (v lam d i h h') : T.lane (Geo.target (.inr (.leg v lam d i h h'))) = T.legLane d := good.lane_opt ..
  have shift (c) : T.lane (Geo.target (.inr (.shift c))) = T.contLane c := rfl
  have mask' (v lam lam' i h) : W.name (Geo.target (.inr (.mask v lam lam' i h))) = W.name (.inl v) := rfl
  have leg' (v lam d i h h') : W.name (Geo.target (.inr (.leg v lam d i h h'))) = W.leg d := W.opt ..
  have shift' (c) : W.name (Geo.target (.inr (.shift c))) = W.cont c := rfl
  -- split into the three rows
  rw [Geo.IDebt.sum_eq, add_right_comm _ (∑ _ : T.Cont, _), add_right_comm _ (∑ _ : T.Cont, _)]
  simp only [mask, leg, shift, mask', leg', shift']
  simp only [Geo.target, Sum.map_inr, Geo.IDebt.prim, Geo.IDebt.cell, factor, debt, debtTable, Sum.elim_inr,
    ← mul_assoc (c _ • (1 : Table X)), mul_one, mul_left_comm (W.leg _), dite_eq_ite, ← Finset.ite_sum_zero, sum_legs]
  simp only [Finset.sum_filter (s := (.univ : Finset (_ × _))), Finset.sum_mul,
    ite_mul, zero_mul, ← Finset.sum_add_distrib (s := .univ)]
  congr 1
  -- the rows (V) and (VI), or the known terms if the edge reads no bit
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [show T.helper (T.contLane (T.cont v.1)) true = T.nameFrame (.inl v) from rfl]
    rcases e : T.scal v.1 v.2 with _ | i
    · simp [planted, hat, Setting.bit, e, Finset.sum_mul, add_comm]
    · simp [planted, hat, Setting.bit, e, Finset.sum_mul, Print.mask, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.smul_sum]
  -- row (VII)
  · simp only [Finset.sum_filter, Finset.smul_sum, smul_ite, smul_zero, smul_mul_assoc, one_mul, mul_smul_comm]

include good runs in
/-- The sum of all unknown terms of the noise factor `l`, with the known terms of the same form, is Ξ₂ p_l + Ξ₁ + c_{v₀}
ζ_l in the notation of the paper. -/
theorem sum_debts :
    ∑ n with T.lane n = l, W.name n * (factor c val n * ∑ d with Geo.target d = n, m.debt k tab d) +
        (∑ v with T.nameFrame (.inl v) = T.frame l ∧ T.scal v.1 v.2 = none, ∑ lam, m.root k (.inl (v, lam))) *
          ∑ d with T.legLane d = l, W.leg d * m.cell k (.inl d) +
        ∑ v with T.lane (.inl v) = l ∧ T.next v.1 v.2 = none,
          W.name (.inl v) * (m.mask k (.inl v) false * ∑ lam, m.out₂ k v lam true) +
        ∑ v with T.lane (.inl v) = l ∧ T.scal v.1 v.2 = none,
          W.name (.inl v) * ((∑ lam, m.root k (.inl (v, lam))) * m.mask k (.inl v) true) =
      (∑ ρ with T.rootFrame ρ = T.frame l, W.root ρ * rv ρ +
            ∑ n with T.nameFrame n = T.frame l, m.planted k c val n false) *
          ∑ d with T.legLane d = l, W.leg d * m.cell k (.inl d) +
        ∑ n with T.lane n = l, W.name n * (m.planted k c val n false * m.mask k n true +
          m.mask k n false * m.planted k c val n true) +
        c T.v₀ • ∑ y with T.contLane y = l, W.cont y * m.cell k (.inr (.inl y)) := by
  -- a sum over the names of `l` and their terms is a sum over the unknown terms of `l`
  have all : ∑ n with T.lane n = l, W.name n * (factor c val n * ∑ d with Geo.target d = n, m.debt k tab d) =
      ∑ d, if T.lane (Geo.target d) = l then W.name (Geo.target d) * (factor c val (Geo.target d) * m.debt k tab d)
        else 0 := by
    simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero, Finset.ite_sum_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [← ite_and, and_comm (a := T.lane _ = l)]
    simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  -- split it into the terms at stacks and those at inputs, and add the two sums
  have names (P : T.Name → Prop) (f : T.Name → Table X) :
      ∑ n with P n, f n = ∑ v with P (.inl v), f (.inl v) + ∑ u with P (.inr u), f (.inr u) := by
    simp only [Finset.sum_filter, Fintype.sum_sum_type]
  have vertex := m.sum_terms_at_stacks k good W runs l
  have input := m.sum_terms_at_inputs k (c := c) (tab := tab) (val := val) good W l
  rw [all, Fintype.sum_sum_type, Fintype.sum_prod_type, names, names]
  simp only [m.sum_edges k W runs, mul_add (W.name _), Finset.sum_add_distrib] at vertex ⊢
  linear_combination vertex + input

end Print

end Pke.IndependentFactors.Lane
