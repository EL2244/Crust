import ThreeXors.Compression.Noise.NoisePolynomial
import ThreeXors.IndependentFactors.Shifts.NoiseFactors.TablesBlindToWindows

/-! # Cancellation at one name

Lemma 25.16. At the common zeros of the aggregates and modulo the base space, the sum of the unknown terms of a name
equals the product of the two tables planted there (`edge_name_cancels`). At an input name the known product of the
candidates of side 0 is added (`input_name_cancels`). The proof follows the product through the gadgets, with one lemma
for each step. -/

noncomputable section

namespace Pke.IndependentFactors.Lane

open Pke.Keys Classical

variable {X : Type} [Fintype X] [DecidableEq X] {T : Setting X} {s : ℕ} {ε : ℝ}

/-- The unknown factor that all terms of a name share: the bit of the edge times the value of its tail, or the hidden
bit of the input. -/
def Setting.factor (c : T.V → F2) (val : T.Vals) : T.Name → Table X :=
  Sum.elim (fun v => Setting.bit c v • Setting.tailVal val v) fun u => c u.2 • 1

namespace Print
open Setting

variable (m : Print T s ε) (k : m.Key)

/-- The tables that are ≡_l 0 in Section 25.6: those that agree with a member of the base space of `l` at the common
zeros of the aggregates. -/
noncomputable def absorbed (tab : T.Tabs) (l : T.Ln) : Keys.Sub X :=
  (scale (BiasedNoise.zeros (m.letter k tab)) (T.B l)).comap (LinearMap.mulLeft F2 (BiasedNoise.zeros (m.letter k tab)))

/-- An unknown term without its unknown factor: the known table times the value of the box. -/
noncomputable def debt (tab : T.Tabs) (d : T.Debt) : Table X :=
  m.debtTable k tab d () * m.cell k (T.debts.cell d)

/-- The table planted on one side of a name, summed over the node pairs. -/
noncomputable def planted (c : T.V → F2) (val : T.Vals) (n : T.Name) (a : Bool) : Table X :=
  ∑ lam, m.hat k c val n lam a

/-- The product Y^β of the two candidates on the side `β` of an input name. -/
noncomputable def candidateProd (u : T.Prim) (β : F2) : Table X :=
  (∑ lam, m.item k u β lam false) * ∑ lam, m.item k u β lam true

variable {m k} {tab : T.Tabs} {l : T.Ln} {t : Table X}

/-- The base space is absorbed. -/
theorem absorbed_of_mem_base (h : t ∈ T.B l) : t ∈ m.absorbed k tab l := mul_mem_scale _ h

/-- A multiple of an aggregate vanishes at the common zeros. -/
private theorem absorbed_letter (i : T.Letter) (t : Table X) : m.letter k tab i * t ∈ m.absorbed k tab l := by
  have zero : BiasedNoise.zeros (m.letter k tab) * (m.letter k tab i * t) = 0 := by
    rw [BiasedNoise.zeros, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc, ← mul_assoc (1 + _),
      add_mul, one_mul, Table.mul_self, Table.add_self, zero_mul, mul_zero]
  exact Submodule.mem_comap.2 (zero.symm ▸ zero_mem _ : BiasedNoise.zeros (m.letter k tab) * _ ∈ _)

variable (m k)

/-- The product μ₀ μ₁ of the middle factors of a name. -/
private noncomputable def midProd (n : T.Name) : Table X := (∑ c, m.midTable k n c 0) * ∑ c, m.midTable k n c 1

/-- One side of the sharing of an input name: the sum of the products of its shares. -/
private noncomputable def side (t : T.Prim × F2) : Table X :=
  ∑ j with T.side j = t, (m.sideData k).1 j * (m.sideData k).2 j

variable (good : T.Good)
include good

/-- Equation (25.2), from the gadgets (G1) and (G2): the terms of a name add up to the product of its middle factors.
This survives multiplication by any table `a` that is blind to the window of the unknown factor. -/
private theorem first_copy_absorbed (htab : ∀ σ e, tab σ e ∈ Bl (T.tagWin σ)) (n : T.Name) {a : Table X}
    (ha : a ∈ Bl (T.unknownFactorWin n)) :
    a * (∑ d with Geo.target d = n, m.debt k tab d + m.midProd k n) ∈ m.absorbed k tab (T.lane n) := by
  have valid := m.valid_normData good k htab
  -- opening and copying turn the sum into μ₀ μ₁, cross terms, remainders and multiples of aggregates
  have merged := T.debts.identity m.ν m.μ₁ Geo.target n (idle := fun _ => False) (A := m.debtTable k tab) nofun k.2.1
    k.2.2.1 (fun κ => m.ν.post κ (k.2.1 κ)) (fun d => m.μ₁.post d (k.2.2.1 d) (m.normData k tab))
    (fun _ _ _ => rfl) fun _ _ => rfl
  have posts : T.opening.Valid fun κ => m.ν.post κ (k.2.1 κ) := fun κ => m.ν.post_mem κ _
  have posts' : T.norm.Valid fun d => m.μ₁.post d (k.2.2.1 d) (m.normData k tab) := fun d => m.μ₁.post_mem d _ valid
  have mul {b : Table X} {W : Keys.Sub X} (h : b ∈ W) : a * b ∈ Bl (T.unknownFactorWin n) * W :=
    Submodule.mul_mem_mul ha h
  -- the product μ₀ μ₁ cancels
  rw [show ∑ d with Geo.target d = n, m.debt k tab d = _ from
    .trans (by simp only [debt, cell, Fintype.sum_unique]; try congr!) merged, midProd]
  simp only [midTable]
  rw [add_assoc _ (_ + _), add_assoc _ (_ + _), add_right_comm, Table.add_self, zero_add]
  simp only [mul_add, Finset.mul_sum _ _ a, mul_left_comm a (Board.total _ _ _)]
  -- the multiples of aggregates vanish, and `a` times the rest lies in the base space
  refine add_mem (add_mem (absorbed_of_mem_base (add_mem (good.norm_cross n (mul (m.μ₁.cross_mem _ _ _)))
    (sum_mem fun d hd => ?_))) (sum_mem fun i _ => absorbed_letter (.inr (.inl i)) _))
    (sum_mem fun i _ => absorbed_letter (.inl i) _)
  obtain rfl : Geo.target d = n := by simpa using hd
  exact add_mem (good.norm_rest d (mul (m.μ₁.rest_mem _ _ _ (valid.right_mem d) _ posts')))
    (good.open_rest d (mul (Submodule.mul_mem_mul (sum_mem fun be _ =>
      Submodule.mem_iSup_of_mem be (m.debtTable_mem good k htab d be)) (m.ν.rest_mem _ _ _ _ posts))))

/-- The copy (G3) replaces the product of the middle factors of an edge name by P̃ Q̃. -/
private theorem second_mem (v : T.Pair) {a : Table X} (ha : a ∈ Bl (T.tagWin v.1)) :
    a * (m.midProd k (.inl v) + (∑ lam, m.out₂ k v lam false) * ∑ lam, m.out₂ k v lam true) ∈
      m.absorbed k tab (T.lane (.inl v)) := by
  have valid := m.valid_pairData good k
  have eq := m.μ₂.identity v (k.2.2.2.1 v) (m.pairData k) (fun v => m.μ₂.post v (k.2.2.2.1 v) (m.pairData k))
    fun _ => rfl
  have comp (a) : ∑ lam, m.out₂ k v lam a = ∑ c, m.μ₂.out v (k.2.2.2.1 v) c (ix a) :=
    T.secondComp.sum_comp fun c => m.μ₂.out v (k.2.2.2.1 v) c (ix a)
  rw [show m.midProd k (.inl v) = _ from
    .trans (by simp only [midProd, Pairs.left, Pairs.right, sum_filter_fst, pairData]) eq, comp, comp,
    add_assoc _ _ (Finset.sum _ fun _ => Board.total _ _ _ * _), add_right_comm]
  erw [Table.add_self, zero_add]
  simp only [mul_add, Finset.mul_sum _ _ a, mul_left_comm a (Board.total _ _ _)]
  exact add_mem (absorbed_of_mem_base (good.second_rest v (Submodule.mul_mem_mul ha
    (m.μ₂.rest_mem _ _ _ (valid.right_mem v) _ fun v => m.μ₂.post_mem v _ valid))))
    (sum_mem fun i _ => absorbed_letter (.inr (.inr (.inl i))) _)

/-- The sharing (G4) replaces the product of the middle factors of an input name by the sum of two sides. -/
private theorem sharing_absorbed (u : T.Prim) :
    m.midProd k (.inr u) + (m.side k (u, 0) + m.side k (u, 1)) ∈ m.absorbed k tab (T.lane (.inr u)) := by
  have valid := m.valid_primData good k
  have sides : ∑ j with T.share.org j = u, (m.sideData k).1 j * (m.sideData k).2 j =
      m.side k (u, 0) + m.side k (u, 1) := by
    simp only [side, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : T.share.org j = u <;> rcases F2.eq_zero_or_one (T.share.side j) with e | e <;>
      simp [Setting.side, h, e]
  rw [show m.midProd k (.inr u) = _ from .trans (by simp only [midProd, Pairs.left, Pairs.right, sum_filter_fst,
    primData]) (m.η.identity k.2.2.2.2.1 _ valid u), ← sides, add_assoc _ _ (Finset.sum _ fun _ => m.η.pub _ _ _ * _),
    add_right_comm]
  erw [Table.add_self, zero_add]
  exact add_mem (absorbed_of_mem_base (good.share_rest u (m.η.rest_mem _ _ valid u)))
    (sum_mem fun i _ => absorbed_letter (.inr (.inr (.inr (.inl i)))) _)

/-- The copy (G5) replaces a side by the product P̃ Q̃ of its merged factors. -/
private theorem side_copy_absorbed (u : T.Prim) (β : F2) :
    m.side k (u, β) + (∑ lam, m.out₃ k u β lam false) * ∑ lam, m.out₃ k u β lam true ∈
      m.absorbed k tab (T.lane (.inr u)) := by
  have valid := m.valid_sideData good k
  have left (j) : T.share.sides.left (m.sideData k) j = (m.sideData k).1 j := by simp [Pairs.left, Finset.sum_filter]
  have right (j) : T.share.sides.right (m.sideData k) j = (m.sideData k).2 j := by simp [Pairs.right, Finset.sum_filter]
  have merged := m.μ₃.identity_merged T.side k.2.2.2.2.2.1 (u, β) (m.sideData k)
    (fun j => m.μ₃.post j (k.2.2.2.2.2.1 j) (m.sideData k)) fun _ _ => rfl
  have comp (a) : ∑ lam, m.out₃ k u β lam a = ∑ c, m.μ₃.merged T.side k.2.2.2.2.2.1 (u, β) c (ix a) :=
    T.thirdComp.sum_comp fun c => m.μ₃.merged T.side k.2.2.2.2.2.1 (u, β) c (ix a)
  rw [show m.side k (u, β) = _ from .trans (by simp only [left, right, side]; try congr!) merged, comp, comp,
    add_assoc _ (_ + _), add_right_comm]
  erw [Table.add_self, zero_add]
  refine add_mem (absorbed_of_mem_base (add_mem (good.third_cross (u, β) (m.μ₃.cross_mem _ _ _))
    (sum_mem fun j hj => ?_)))
    (sum_mem fun i _ => absorbed_letter (.inr (.inr (.inr (.inr (.inl i))))) _)
  obtain rfl : T.share.org j = u := congrArg Prod.fst (show T.side j = (u, β) by simpa using hj)
  exact good.third_rest j (m.μ₃.rest_mem _ _ _ (valid.right_mem j) _ fun j => m.μ₃.post_mem j _ valid)

/-- Equation (25.3): the link tables can stand in for P̃ in a product with a table on side 1 of the same name. The posts
of the name, which `e` lists, differ from their aggregate by posts of other names, and those products lie in the base
space. -/
private theorem link_posts_absorbed (n : T.Name) (o : Option F2) (e : T.Core → T.PRoot) (inj : e.Injective)
    (he : ∀ r, T.pLetter r = (T.nameFrame n, o) ∧ r.map Prod.fst Prod.fst = n ↔ ∃ lam, e lam = r)
    {y : T.Core → Table X} (hy : ∀ lam, y lam ∈ Bl (T.hwin n lam true)) :
    (∑ lam, m.linkPost k (e lam)) * ∑ lam, y lam ∈ m.absorbed k tab (T.lane n) := by
  have all := absorbed_letter (m := m) (k := k) (tab := tab) (l := T.lane n)
    (.inr (.inr (.inr (.inr (.inr (T.nameFrame n, o)))))) (∑ lam, y lam)
  simp only [letter, Sum.elim_inr] at all
  rw [← Finset.sum_filter_add_sum_filter_not _ fun r : T.PRoot => r.map Prod.fst Prod.fst = n, add_mul,
    Finset.filter_filter, show Finset.filter _ _ = Finset.univ.image e by ext r; simp [he],
    Finset.sum_image inj.injOn] at all
  refine (Submodule.add_mem_iff_left _ (absorbed_of_mem_base ?_)).1 all
  rw [Finset.sum_mul_sum]
  refine sum_mem fun r hr => sum_mem fun lam _ => ?_
  have prod := Bl.mul_inter (m.linkPost_mem good k r) (hy lam)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
  rcases r with x | x <;> exact good.cross n _ lam _ (Ne.symm hr.2) (Prod.mk.inj hr.1).1 prod

variable {c rv val} (runs : Runs c rv (m.live k c) tab val)
include runs

/-- Lemma 25.16 for an edge name: its unknown terms are cancelled by the product of its planted tables. -/
theorem edge_name_cancels (v : T.Pair) :
    factor c val (.inl v) * ∑ d with Geo.target d = .inl v, m.debt k tab d +
      m.planted k c val (.inl v) false * m.planted k c val (.inl v) true ∈ m.absorbed k tab (T.lane (.inl v)) := by
  have tail := runs.tailVal_mem good
  -- the link table can stand in for P̃
  have post := m.link_posts_absorbed k good (tab := tab) (.inl v) none (fun lam => .inl (v, lam)) (fun _ _ => by simp)
    (by rintro (⟨v', lam⟩ | x) <;> simp +contextual [pLetter, eq_comm, iff_def])
    fun lam => m.hat_mem good k c tail (.inl v) lam true
  -- add this to the two copies, multiplied by the value of the tail, and multiply by the bit of the edge
  convert Submodule.smul_mem _ (Setting.bit c v)
    (add_mem (add_mem (m.first_copy_absorbed k good runs.tab_mem (.inl v) (tail v))
      (m.second_mem k good v (tail v))) post) using 1
  simp only [factor, planted, hat, linkPost, Sum.elim_inl, Finset.sum_add_distrib,
    ← Finset.smul_sum, ← Finset.mul_sum, smul_mul_assoc, ← smul_add]
  congr 1
  linear_combination -Table.add_self (tailVal val v * m.midProd k (.inl v)) -
    Table.add_self (tailVal val v * (∑ lam, m.out₂ k v lam false) * ∑ lam, m.out₂ k v lam true)

/-- Lemma 25.16 for an input name. Its terms add up to c (Y⁰ + Y¹) = Y⁰ + Y^c, where Y⁰ is known and Y^c is the product
of the planted tables. -/
theorem input_name_cancels (u : T.Prim) :
    factor c val (.inr u) * ∑ d with Geo.target d = .inr u, m.debt k tab d +
      m.planted k c val (.inr u) false * m.planted k c val (.inr u) true + m.candidateProd k u 0 ∈
      m.absorbed k tab (T.lane (.inr u)) := by
  -- each side of the sharing is the product of its candidates, by the side copy and the link tables
  have side (β) : m.side k (u, β) + m.candidateProd k u β ∈ m.absorbed k tab (T.lane (.inr u)) := by
    have post := m.link_posts_absorbed k good (tab := tab) (.inr u) (some β) (fun lam => .inr (u, lam, β))
      (fun _ _ => by simp) (by rintro (x | ⟨u', lam, β'⟩) <;> simp +contextual [pLetter, eq_comm, iff_def])
      fun lam => m.out₃_mem good k u β lam true
    convert add_mem (m.side_copy_absorbed k good u β) post using 1
    simp only [candidateProd, item, linkPost, Sum.elim_inr, Finset.sum_add_distrib, Bool.cond_true,
      Bool.cond_false]
    linear_combination -Table.add_self ((∑ lam, m.out₃ k u β lam false) * ∑ lam, m.out₃ k u β lam true)
  -- the planted tables are the selected candidates, so for the bit 0 nothing is left
  rw [show m.planted k c val (.inr u) false * m.planted k c val (.inr u) true = m.candidateProd k u (c u.2) from rfl,
    factor, Sum.elim_inr]
  rcases F2.eq_zero_or_one (c u.2) with h | h <;> rw [h]
  · simp [Table.add_self]
  -- for the bit 1, the terms add up to μ₀ μ₁, which is the sum of both sides
  · convert add_mem
      (add_mem (m.first_copy_absorbed k good runs.tab_mem (.inr u) one_mem_Bl) (m.sharing_absorbed k good u))
      (add_mem (side 0) (side 1)) using 1
    rw [one_smul]
    linear_combination -Table.add_self (m.midProd k (.inr u) + m.side k (u, 0) + m.side k (u, 1))

end Print

end Pke.IndependentFactors.Lane
