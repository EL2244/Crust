import ThreeXors.IndependentFactors.Shifts.NoiseFactors.SumOfErrorTerms

/-! # The identity, with weights

The main computation for Theorem 25.17. It adds up the cancellations at the names of one noise factor (Lemma 25.16) and
the sum of its unknown terms (`sum_debts`). The summands may carry weights, and the unassigned helper names are left to
`IdentityAtCommonZeros`, which takes all weights to be 1. -/

noncomputable section

namespace Pke.IndependentFactors.Lane.Print

open Pke.Keys Classical Setting

variable {X : Type} [Fintype X] [DecidableEq X] {T : Setting X} {s : ℕ} {ε : ℝ} (m : Print T s ε) (k : m.Key)

/-- The value of a box together with what is planted there, the paper's K⁺. Nothing is planted in p_l and ζ_l. -/
noncomputable def comp (c : T.V → F2) (val : T.Vals) : T.Cell → Table X
  | .inr (.inr (n, lam, a)) => m.cell k (.inr (.inr (n, lam, a))) + m.hat k c val n lam a
  | κ => m.cell k κ

/-- The known part of what the names put into H_g: the masks, and the link tables of edges that read no bit. -/
noncomputable def free (g : T.G) : Table X :=
  ∑ n with T.nameFrame n = g, m.mask k n false +
    ∑ v with T.nameFrame (.inl v) = g ∧ T.scal v.1 v.2 = none, ∑ lam, m.root k (.inl (v, lam))

/-- The known part of the product at a name: the product of the masks, those products of a mask and a planted table that
involve nothing hidden, and at an input name Y⁰. -/
noncomputable def own : T.Name → Table X
  | .inl v => m.mask k (.inl v) false * m.mask k (.inl v) true +
      (if T.next v.1 v.2 = none then m.mask k (.inl v) false * ∑ lam, m.out₂ k v lam true else 0) +
      if T.scal v.1 v.2 = none then (∑ lam, m.root k (.inl (v, lam))) * m.mask k (.inl v) true else 0
  | .inr u => m.mask k (.inr u) false * m.mask k (.inr u) true +
      (∑ lam, m.item k u 0 lam false) * ∑ lam, m.item k u 0 lam true

/-- A box stays blind to its window after planting. -/
theorem comp_mem (good : T.Good) {c rv live tab val} (runs : Setting.Runs (T := T) c rv live tab val) (κ) :
    m.comp k c val κ ∈ Bl (T.cellWin κ) := by
  rcases κ with d | y | ⟨n, lam, a⟩
  exacts [m.cell_mem good k _, m.cell_mem good k _,
    add_mem (m.cell_mem good k _) (m.hat_mem good k c (runs.tailVal_mem good) n lam a)]

/-- One side of a name is its mask plus its planted table. -/
private theorem sum_comp (c val n a) :
    ∑ lam, m.comp k c val (.inr (.inr (n, lam, a))) = m.mask k n a + m.planted k c val n a :=
  Finset.sum_add_distrib

/-- Step 1 in the proof of Theorem 25.17. When f_h is multiplied by side 1 of a name, only side 0 of the same name
matters: the other names and the remaining part `F` of f_h give members of the base space. -/
private theorem helper_mem (good : T.Good) {y : T.Cell → Table X} (hy : ∀ κ, y κ ∈ Bl (T.cellWin κ)) (n : T.Name)
    {B : Keys.Sub X} {F a : Table X} (base : ∀ t ∈ T.B (T.lane n), a * t ∈ B)
    (top : ∀ lam, ∀ y ∈ Bl (T.hwin n lam true), F * (a * y) ∈ B) :
    (F + ∑ n' with T.nameFrame n' = T.nameFrame n, ∑ lam, y (.inr (.inr (n', lam, false)))) *
        (a * ∑ lam, y (.inr (.inr (n, lam, true)))) +
      a * ((∑ lam, y (.inr (.inr (n, lam, false)))) * ∑ lam, y (.inr (.inr (n, lam, true)))) ∈ B := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ n, rfl⟩ :
    n ∈ ({n' | T.nameFrame n' = T.nameFrame n} : Finset T.Name)), ← add_assoc, add_mul, add_assoc,
    mul_left_comm a, Table.add_self, add_zero, add_mul, mul_left_comm (Finset.sum ..) a]
  refine add_mem ?_ (base _ ?_)
  · rw [Finset.mul_sum, Finset.mul_sum]
    exact sum_mem fun lam _ => top lam _ (hy (.inr (.inr (n, lam, true))))
  · rw [Finset.sum_mul]
    refine sum_mem fun n' hn' => ?_
    obtain ⟨ne, same⟩ := Finset.mem_erase.1 hn'
    rw [Finset.sum_mul_sum]
    exact sum_mem fun lam' _ => sum_mem fun lam _ => good.cross n n' lam lam' ne.symm (Finset.mem_filter.1 same).2
      (Bl.mul_inter (hy (.inr (.inr (n', lam', false)))) (hy (.inr (.inr (n, lam, true)))))

/-- The known parts of the names add up to the second line of Definition 25.12(v). -/
theorem sum_own (a : T.Name → Table X) (l : T.Ln) : ∑ n with T.lane n = l, a n * m.own k n =
    ∑ n with T.lane n = l, a n * (m.mask k n false * m.mask k n true) +
      ∑ v with T.lane (.inl v) = l ∧ T.next v.1 v.2 = none,
        a (.inl v) * (m.mask k (.inl v) false * ∑ lam, m.out₂ k v lam true) +
      ∑ v with T.lane (.inl v) = l ∧ T.scal v.1 v.2 = none,
        a (.inl v) * ((∑ lam, m.root k (.inl (v, lam))) * m.mask k (.inl v) true) +
      ∑ u with T.lane (.inr u) = l, a (.inr u) * ((∑ lam, m.item k u 0 lam false) * ∑ lam, m.item k u 0 lam true) := by
  simp only [Finset.sum_filter, Fintype.sum_sum_type, own, mul_add, mul_ite, mul_zero, ite_and, ite_add_zero,
    Finset.sum_add_distrib]
  ring

/-- Theorem 25.17 with weights. Here `F g` is the part of f_g outside the names, which consists of a known table `F₀ g`
and the sinks, and `B l` is a space that contains the weighted base space and absorbs the products with `F`. -/
theorem weighted_identity (good : T.Good) (W : Weights T.toGeo) {c rv tab val}
    (runs : Setting.Runs c rv (m.live k c) tab val) {B : T.Ln → Keys.Sub X} {F₀ F f : T.G → Table X}
    (hF : ∀ g, F g = F₀ g + ∑ ρ with T.rootFrame ρ = g, W.root ρ * rv ρ)
    (hf : ∀ g, f g = F g + ∑ n with T.nameFrame n = g, ∑ lam, m.comp k c val (.inr (.inr (n, lam, false))))
    (base : ∀ n, ∀ t ∈ T.B (T.lane n), W.name n * t ∈ B (T.lane n))
    (top : ∀ n lam, ∀ y ∈ Bl (T.hwin n lam true), F (T.nameFrame n) * (W.name n * y) ∈ B (T.lane n)) (l : T.Ln) :
    ∃ t ∈ B l, BiasedNoise.zeros (m.letter k tab) *
        ((F₀ (T.frame l) + m.free k (T.frame l)) * ∑ d with T.legLane d = l, W.leg d * m.cell k (.inl d) +
          ∑ n with T.lane n = l, W.name n * m.own k n) =
      BiasedNoise.zeros (m.letter k tab) * (t +
        ∑ e, f (T.helper l e) * ∑ n with T.lane n = l ∧ T.kind n = e,
          W.name n * ∑ lam, m.comp k c val (.inr (.inr (n, lam, true))) +
        f (T.frame l) * ∑ d with T.legLane d = l, W.leg d * m.cell k (.inl d) +
        c T.v₀ • ∑ y with T.contLane y = l, W.cont y * m.cell k (.inr (.inl y))) := by
  -- at each name the unknown terms cancel, up to a table `t n` of the base space (Lemma 25.16)
  have paid (n) : factor c val n * ∑ d with Geo.target d = n, m.debt k tab d +
      m.planted k c val n false * m.planted k c val n true + n.elim (fun _ => 0) (m.candidateProd k · 0) ∈
      m.absorbed k tab (T.lane n) := by
    rcases n with v | u
    exacts [add_mem (m.edge_name_cancels k good runs v) (zero_mem _), m.input_name_cancels k good runs u]
  choose t ht eq using fun n => mem_scale.1 (Submodule.mem_comap.1 (paid n))
  -- t_l collects these tables and the products in f_h q_{l,e} that are not at a single name
  have mem (n) (hn : n ∈ ({n | T.lane n = l} : Finset T.Name)) := (Finset.mem_filter.1 hn).2 ▸
    add_mem (base n _ (ht n)) (helper_mem good (m.comp_mem k good runs) n (base n) (top n))
  refine ⟨_, sum_mem mem, ?_⟩
  -- write the two products f_h q_{l,e} as one sum over the names
  have kinds : ∑ e, f (T.helper l e) * ∑ n with T.lane n = l ∧ T.kind n = e,
      W.name n * ∑ lam, m.comp k c val (.inr (.inr (n, lam, true))) =
      ∑ n with T.lane n = l, f (T.nameFrame n) * (W.name n * ∑ lam, m.comp k c val (.inr (.inr (n, lam, true)))) := by
    rw [← Finset.sum_fiberwise (s := {n | T.lane n = l}) T.kind]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum, Finset.filter_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨rfl, rfl⟩ := (Finset.mem_filter.1 hn).2
    rfl
  have items : ∑ n with T.lane n = l, W.name n * n.elim (fun _ => 0) (m.candidateProd k · 0) =
      ∑ u with T.lane (.inr u) = l, W.name (.inr u) * m.candidateProd k u 0 := by simp [Finset.sum_filter]
  -- add the cancellations at all names to the sum of the unknown terms; then everything occurs twice
  have sum := Finset.sum_congr (s₁ := {n | T.lane n = l}) rfl fun n _ => congrArg (W.name n * ·) (eq n)
  have debts := m.sum_debts k good W runs l
  have two : (2 : Table X) = 0 := one_add_one_eq_two.symm.trans (Table.add_self 1)
  simp only [← hf]
  rw [kinds, hf (T.frame l), hF, sum_own, free]
  simp only [LinearMap.mulLeft_apply, mul_left_comm (W.name _) (BiasedNoise.zeros _), ← Finset.mul_sum] at sum
  simp only [Finset.sum_add_distrib, sum_comp, add_mul (m.mask k _ _), mul_add (W.name _),
    mul_add (m.mask k _ _), mul_add (m.planted k c val _ _), items] at sum debts ⊢
  simp only [candidateProd] at sum
  linear_combination (norm := (ring_nf; simp only [two, mul_zero, sub_zero, neg_zero]))
    BiasedNoise.zeros (m.letter k tab) * debts - sum

end Pke.IndependentFactors.Lane.Print
