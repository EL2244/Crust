import ThreeXors.IndependentFactors.Shifts.NoiseFactors.HybridsByRank
import ThreeXors.IndependentFactors.Shifts.NoiseFactors.KeysAndTheirTables
import ThreeXors.IndependentFactors.Shifts.NoiseFactors.TablesBlindToWindows

/-! # Hiding for the noise factors

Theorem 25.18: the revealed tables are indistinguishable from independent uniform members of their spaces
(`Print.hides`). The hybrids start from the sides of the sharings that are not selected, go up through the programs and
finish on the selected sides (`slotRank`). As in the paper there are three steps: a bundle depends only on its own key
and on keys of larger rank (`entry_congr`), it looks uniform when these are fixed (`entry_hides`), and the revealed
tables are sums of tables of the bundles (`shown_eq`). -/

noncomputable section

namespace Pke.IndependentFactors.Lane

open Pke.Keys Classical

variable {X : Type} [Fintype X] [DecidableEq X] {T : Setting X} {s : ℕ} {ε : ℝ}

omit [DecidableEq X] in
/-- A uniform table is a uniform family with one member. -/
theorem unifIn_unit (V : Keys.Sub X) :
    ((unifOn V).map fun t (_ : Unit) => t) = unifIn fun _ : Unit => V :=
  (law_equiv (Equiv.funUnique Unit V) fun (t : V) (_ : Unit) => (t : Table X)).symm

omit [DecidableEq X] in
/-- A uniform table and an independent uniform family form a uniform family. -/
theorem unifIn_option {I : Type} [Finite I] (V : Option I → Keys.Sub X) :
    (((unifOn (V none)).prod (unifIn fun i => V (some i))).map fun y o => Option.elim o y.1 y.2) = unifIn V := by
  rw [unifOn, ← law_pair, law_map, ← law_equiv (Equiv.piOptionEquivProd (β := fun o => V o))]
  exact law_congr fun u => funext (Option.rec rfl fun _ => rfl)

/-- Factors of the shares, as data for the side copy (G5). -/
def sides (U : T.share.J → Fin 2 → Table X) : T.share.sides.Data := (fun j => U j 0, fun j => U j 1)

/-- Valid data stay valid when only one side of each sharing is kept. -/
theorem valid_live (b) {U : T.share.J → Fin 2 → Table X} (h : ∀ j a, U j a ∈ Bl (T.share.win j a)) :
    T.share.sides.Valid (sides (T.share.live b U)) := by
  constructor <;> intro j <;> simp only [sides, Share.live] <;> split_ifs
  exacts [h j 0, zero_mem _, h j 1, zero_mem _]

/-- What the factors `U` of the shares add to the posts of (G5). They add nothing to the other summands. -/
noncomputable def sidePart (U : T.share.J → Fin 2 → Table X) : T.Atom → Table X
  | .inl ⟨.side j, i⟩ => T.third.datum (sides U) j i
  | _ => 0

/-- `sidePart` only copies bits, so it costs no gates. -/
theorem isProj_sidePart : IsProj (sidePart (T := T)) := by
  refine .pi ?_
  rintro (⟨_ | _ | _ | _ | j | _, i⟩ | _)
  case inl.inr.inr.inr.inr.inl =>
    dsimp only [sidePart, Copy.datum, sides]
    obtain _ | x | x := T.third.src j i <;> dsimp only [Option.elim, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  all_goals exact .const 0

/-- The factors of a share lie in the spaces of the posts that hide them. -/
theorem sidePart_mem {U : T.share.J → Fin 2 → Table X} (h : T.share.sides.Valid (sides U)) (a) :
    sidePart U a ∈ T.atomSpace a := by
  rcases a with ⟨_ | _ | _ | _ | j | _, i⟩ | _
  case inl.inr.inr.inr.inr.inl =>
    change T.third.datum _ j i ∈ Bl _
    unfold Copy.datum
    rcases e : T.third.src j i with _ | x | x
    exacts [zero_mem _, Bl.mono (h.1 x) (T.third.src_win j _ _ e), Bl.mono (h.2 x) (T.third.src_win j _ _ e)]
  all_goals exact zero_mem _

/-- The data of (G5) are the sum of their parts on the two sides. -/
theorem datum_live (b) (U : T.share.J → Fin 2 → Table X) (j i) :
    T.third.datum (sides (T.share.live (fun o => b o + 1) U)) j i + T.third.datum (sides (T.share.live b U)) j i =
      T.third.datum (sides U) j i := by
  have both (j a) : T.share.live (fun o => b o + 1) U j a + T.share.live b U j a = U j a := by
    simp only [Share.live]
    rcases F2.eq_zero_or_one (T.share.side j) with e | e <;>
      rcases F2.eq_zero_or_one (b (T.share.org j)) with e' | e' <;> simp [e, e', CharTwo.add_self_eq_zero]
  unfold Copy.datum
  rcases T.third.src j i with _ | x | x
  exacts [add_zero _, both x 0, both x 1]

/-- The ranks of the keys, as in the table in the proof of Theorem 25.18. The rank 2 is kept for the coins of the
sharing. -/
noncomputable def slotRank (c : T.V → F2) : T.Slot → ℕ
  | .root (.inl x) => 4 * T.rank x.1.1 + 5
  | .root (.inr x) => if x.2.2 = c x.1.2 then 4 * Finset.univ.sup T.rank + 9 else 0
  | .cell (.inr (.inr (.inl v, _))) => 4 * T.rank v.1 + 4
  | .cell (.inr (.inr (.inr _, _))) => 4 * Finset.univ.sup T.rank + 8
  | .debt (.inl x) => 4 * T.rank x.1.site + 7
  | .debt (.inr _) => 3
  | .pair v => 4 * T.rank v.1 + 6
  | .side j => if T.share.side j = c (T.share.org j).2 then 4 * Finset.univ.sup T.rank + 10 else 1
  | _ => 4 * Finset.univ.sup T.rank + 10

theorem rank_le (σ : T.Site) : T.rank σ ≤ Finset.univ.sup T.rank := Finset.le_sup (Finset.mem_univ σ)

/-- The keys of unknown terms come before the keys of the selected links and shares. -/
theorem rank_debt_le (c : T.V → F2) (d : T.Debt) : slotRank c (.debt d) ≤ 4 * Finset.univ.sup T.rank + 8 := by
  rcases d with x | _ <;> simp only [slotRank]
  exacts [by have := rank_le x.1.site; omega, by omega]

/-- The key of an unknown term comes before the key of its box. In row (IV) this is because the rank of a site falls
along tails. -/
theorem rank_debt_lt (good : T.Good) (c : T.V → F2) (d : T.Debt) :
    slotRank c (.debt d) < slotRank c (.cell (T.debts.cell d)) := by
  rcases d with ⟨x, e⟩ | x
  · have := rank_le x.site
    rcases x with _ | _ | _ | ⟨v, _, _, σ, h⟩ <;> simp only [slotRank, Geo.VDebt.cell, Sum.elim_inl]
    iterate 3 omega
    have := good.next_rank _ _ _ h
    simp only [Geo.VDebt.site]
    omega
  · cases x <;> simp only [slotRank, Geo.IDebt.cell, Sum.elim_inr] <;> omega

namespace Print
variable (m : Print T s ε) (c : T.V → F2) (tab : T.Live → T.Tabs) (val : T.Live → T.Vals)

/-- The new factor P̃_r, which the link table hides in its post. -/
noncomputable def under (k : m.Key) : T.PRoot → Table X :=
  Sum.elim (fun x => m.out₂ k x.1 x.2 false) fun x => m.out₃ k x.1 x.2.2 x.2.1 false

/-- The planted table that the value of a box hides, which is 0 for the boxes of p_l and ζ_l. -/
noncomputable def underCell (k : m.Key) : T.Cell → Table X :=
  Sum.elim 0 (Sum.elim 0 fun x => m.hat k c (val (m.live k c)) x.1 x.2.1 x.2.2)

/-- The bundle of the key `t` as a function of that key, with all other keys taken from `k`. The posts of a selected
share are formed at the data 0. -/
noncomputable def entry (k : m.Key) : ∀ t, m.Coin t → T.Part t → Table X
  | .root r, a, _ => m.p r a + m.under k r
  | .cell κ, a, o => o.elim (m.ν.value κ a) (m.ν.post κ a) + o.elim (m.underCell c val k κ) 0
  | .debt d, a, i => m.μ₁.post d a (m.normData k (tab (m.live k c))) i
  | .pair v, a, i => m.μ₂.post v a (m.pairData k) i
  | .side j, a, i =>
    m.μ₃.post j a (sides (T.share.live (fun u => c u.2 + 1) (m.η.prod k.2.2.2.2.1 (m.primData k)))) i
  | .frame g, a, _ => (show T.H₀ g from a).1
  | .lane x, a, _ => (show T.Q₀ x.1 x.2 from a).1

/-- The bundle of the coins `ω` of the sharing: its aggregates, and the factors of the selected shares. -/
noncomputable def shared (k : m.Key) (ω : m.η.Ω) : (T.share.L → Table X) × (T.share.J → Fin 2 → Table X) :=
  (m.η.pub ω (m.primData k), T.share.live (fun u => c u.2) (m.η.prod ω (m.primData k)))

/-- The values of all summands: the tables of the bundles and the aggregates of the sharing. -/
noncomputable def atom (k : m.Key) : T.Atom → Table X :=
  Sum.elim (fun x => m.entry c tab val k x.1 (m.coin k x.1) x.2) (m.shared c k k.2.2.2.2.1).1

/-- What is planted on side 0 does not depend on the values of sites. -/
theorem hat_false (k val n lam) : m.hat k c 0 n lam false = m.hat k c val n lam false := by cases n <;> rfl

/-- Each revealed table is the sum of its summands, once the selected shares are added back to their posts. -/
theorem shown_eq (k : m.Key) (o) : m.shown k c (tab (m.live k c)) (val (m.live k c)) o =
    ∑ a with T.atomClass a = o, (m.atom c tab val k a + sidePart (m.shared c k k.2.2.2.2.1).2 a) := by
  have swap (P : T.Name → Prop) [DecidablePred P] (f : T.Name → T.Core → Table X) :
      ∑ n, ∑ lam with P n, f n lam = ∑ n with P n, ∑ lam, f n lam := by
    simp only [Finset.sum_filter, Finset.sum_ite_irrel, Finset.sum_const_zero]
  -- split the summands by the kind of their key
  rw [Finset.sum_filter, Setting.sum_atom, Fintype.sum_sum_type (α₁ := T.Leg), Fintype.sum_sum_type (α₁ := T.Cont),
    Fintype.sum_prod_type (α₁ := T.Name)]
  simp only [Fintype.sum_prod_type (α₁ := T.Core), Fintype.sum_bool, Finset.sum_add_distrib]
  dsimp only [Setting.atomClass, Setting.partClass, Setting.cellClass, atom, entry, coin, underCell, sidePart,
    shared, Sum.elim_inl, Sum.elim_inr, Option.elim, Copy.Maps.post]
  -- for an aggregate, p_l or ζ_l, what is left is its definition
  rcases o with (l | l | l | l | l | l) | l | l | g | ⟨l, e⟩ <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ite_false, Finset.sum_const_zero, zero_add, add_zero,
      Pi.zero_apply, add_assoc, datum_live, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_filter]
  iterate 8 rfl
  -- for H_g and q_{l,e}, collect the masks and the planted tables
  all_goals rw [swap]
  · simp only [shown, Sum.elim_inr, Sum.elim_inl, H, maskH, mask, cell, m.hat_false c k (val (m.live k c)),
      Finset.sum_add_distrib]
    abel
  · simp only [shown, Sum.elim_inr, q, mask, cell, Finset.sum_add_distrib, Prod.mk.injEq]
    abel

/-! ## What the entries depend on -/

section Reads
variable {m c} {n : ℕ} {k k' : m.Key} (h : ∀ t, n < slotRank c t → m.coin k t = m.coin k' t)
include h

/-- A link table depends only on the key of the link. -/
theorem root_congr (r) (lt : n < slotRank c (.root r)) : m.root k r = m.root k' r :=
  congrArg (m.p r) (h (.root r) lt)

/-- The new factors of (G3) depend only on the key of their edge name. -/
theorem out₂_congr (v) (lt : n < slotRank c (.pair v)) : m.out₂ k v = m.out₂ k' v :=
  funext₂ fun _ _ => congrArg (m.μ₂.out v · _ _) (h (.pair v) lt)

/-- The merged factors of one side depend only on the keys of the shares on that side. -/
theorem out₃_congr (u β) (lt : n < if β = c u.2 then 4 * Finset.univ.sup T.rank + 10 else 1) :
    m.out₃ k u β = m.out₃ k' u β :=
  funext₂ fun _ _ => congrFun₂ (m.μ₃.merged_congr _ fun j e => h (.side j) (by cases e; exact lt)) _ _

/-- The selected candidates depend only on the keys of the selected links and shares, which come last. -/
theorem live_congr (le : n ≤ 4 * Finset.univ.sup T.rank + 8) : m.live k c = m.live k' c := by
  funext u lam a
  simp only [live, item, out₃_congr h u (c u.2) (by simp only [ite_true]; omega),
    root_congr h (.inr (u, lam, c u.2)) (by simp only [slotRank, ite_true]; omega)]

/-- The middle factors of a name depend only on the keys of its unknown terms. -/
theorem midTable_congr (x) (lt : ∀ d, Geo.target d = x → n < slotRank c (.debt d)) :
    m.midTable k x = m.midTable k' x :=
  m.μ₁.merged_congr _ fun d e => h (.debt d) (lt d e)

/-- The data of the sharing depend only on the keys of the unknown terms at inputs, which have rank 3. -/
theorem primData_congr (lt : n < 3) : m.primData k = m.primData k' := by
  have same (u) : m.midTable k (.inr u) = m.midTable k' (.inr u) := midTable_congr h _ (by rintro (_ | _) ⟨⟩; exact lt)
  simp only [primData, same]

end Reads

/-- For fixed coefficients, the known table of an unknown term depends only on keys of larger rank. -/
theorem debtTable_congr (good : T.Good) {k k' : m.Key} (y : T.Tabs) (d)
    (h : ∀ t, slotRank c (.debt d) < slotRank c t → m.coin k t = m.coin k' t) :
    m.debtTable k y d = m.debtTable k' y d := by
  funext _
  rcases d with ⟨_ | _ | _ | ⟨v, _, _, σ, e⟩, _⟩ | _ | _ | _
  iterate 3 rfl
  · have := good.next_rank _ _ _ e
    exact congrArg (· * _) (congrFun₂ (out₂_congr h v (by simp only [slotRank, Geo.VDebt.site]; omega)) _ _)
  · exact root_congr h _ (by simp only [slotRank]; omega)
  · exact root_congr h _ (by simp only [slotRank]; omega)
  · rfl

/-- Step 1: besides its own key, a bundle depends only on keys of larger rank. -/
theorem entry_congr (good : T.Good) (t) (k k' : m.Key) (share : slotRank c t < 2 → k.2.2.2.2.1 = k'.2.2.2.2.1)
    (h : ∀ j, slotRank c t < slotRank c j → m.coin k j = m.coin k' j) :
    m.entry c tab val k t = m.entry c tab val k' t := by
  funext a i
  rcases t with r | κ | d | v | j | _ | _
  -- the post of a link contains P̃, from the later key of its edge name or the keys of the shares on its side
  · refine congrArg (_ + ·) ?_
    rcases r with x | x
    · exact congrFun₂ (out₂_congr h _ (by simp only [slotRank]; omega)) _ _
    · exact congrFun₂ (out₃_congr h _ _ (by simp only [slotRank]; split_ifs <;> omega)) _ _
  -- a box hides a planted table, which comes from a link, an edge name and the selected candidates
  · refine congrArg (_ + Option.elim i · 0) ?_
    rcases κ with _ | _ | ⟨v | u, lam, b⟩
    iterate 2 rfl
    · have := rank_le v.1
      cases b <;> simp only [underCell, hat, Sum.elim_inr, live_congr h (by simp only [slotRank]; omega),
        root_congr h (.inl (v, lam)) (by simp only [slotRank]; omega), out₂_congr h v (by simp only [slotRank]; omega)]
    · simp only [underCell, hat, Sum.elim_inr, live_congr h le_rfl]
  -- the data of an unknown term come from its box and its known table
  · have cell : k.2.1 (T.debts.cell d) = k'.2.1 (T.debts.cell d) := h _ (rank_debt_lt good c d)
    have known := m.debtTable_congr c good (tab (m.live k' c)) d h
    refine congrFun (m.μ₁.post_congr d a ?_ ?_) i <;> rintro ⟨_, x⟩ rfl <;>
      simp only [normData, Debts.data, live_congr h (rank_debt_le c _), known, cell]
  -- the data of an edge name come from its unknown terms
  · have same := midTable_congr h (.inl v) (by rintro (_ | _) ⟨⟩; simp only [slotRank]; omega)
    refine congrFun (m.μ₂.post_congr v a ?_ ?_) i <;> rintro x rfl <;> exact congrFun₂ same _ _
  -- a selected share has the data 0, and the data of the others depend only on the coins of the sharing
  · by_cases e : T.share.side j = c (T.share.org j).2
    · refine congrFun (m.μ₃.post_congr j a ?_ ?_) i <;> rintro x (rfl : x = j) <;> simp [sides, Share.live, e]
    · simp only [entry, share (by simp [slotRank, e]), m.η.prod_congr _ (m.primData k) (m.primData k') trivial]
  all_goals rfl

/-- Step 1 for the coins of the sharing. -/
theorem shared_congr (k k' : m.Key) (h : ∀ j, 2 < slotRank c j → m.coin k j = m.coin k' j) :
    m.shared c k = m.shared c k' := by
  unfold shared
  rw [primData_congr h (by omega)]

/-! ## Indistinguishability of the entries from uniform -/

/-- The new factor P̃_r is blind to the window of its link. -/
theorem under_mem (good : T.Good) (k r) : m.under k r ∈ Bl (T.pWin r) := by
  cases r
  exacts [m.out₂_mem good k _ _ _, m.out₃_mem good k _ _ _ _]

variable {c tab val} in
/-- Step 2: when all other keys are fixed, a bundle looks like independent uniform tables. -/
theorem entry_hides (good : T.Good) (hε : 0 ≤ ε) (k : m.Key) {rv}
    (runs : Setting.Runs c rv (m.live k c) (tab (m.live k c)) (val (m.live k c))) (t) :
    law (m.entry c tab val k t) ≈[s, ε] unifIn (T.partSpace t) := by
  rcases t with r | κ | d | v | j | g | x
  -- a link table looks uniform, and so hides P̃
  · have plain := (m.p_hides r).map_proj (f := fun (t : Table X) (_ : Unit) => t) (by fun_prop)
    exact indist_unifIn_add (unifIn_unit (Bl (T.pWin r)) ▸ plain) fun _ => m.under_mem good k r
  -- the value and the posts of a box look uniform, and so hide the planted table
  · have plain := (m.ν.hides κ).map_proj (f := fun y (o : Option (T.opening.Post κ)) => o.elim y.1 y.2) (by fun_prop)
    rw [good.cell] at plain
    refine indist_unifIn_add ((plain.trans (.of_eq (unifIn_option (T.partSpace (.cell κ))))).mono le_rfl
      (add_zero ε).le) (Option.rec ?_ fun _ => zero_mem _)
    rcases κ with _ | _ | x
    exacts [zero_mem _, zero_mem _, m.hat_mem good k c (runs.tailVal_mem good) _ _ _]
  -- the posts of a copy hide any valid data
  · exact m.μ₁.post_hides d (m.valid_normData good k runs.tab_mem)
  · exact m.μ₂.post_hides v (m.valid_pairData good k)
  · exact m.μ₃.post_hides j (valid_live _ (m.η.prod_mem _ _ (m.valid_primData good k)))
  -- the parts at unassigned helper names are uniform
  all_goals exact (Indist.of_eq (unifIn_unit _)).mono le_rfl hε

/-- **Theorem 25.18.** The revealed tables look independent and uniform in their spaces. The coefficients and values of
the programs may depend on the keys in any way through the selected candidates. -/
theorem hides (good : T.Good) (c : T.V → F2) (rv : T.Root → Table X) (tab : T.Live → T.Tabs)
    (val : T.Live → T.Vals)
    (runs : ∀ y : T.Live, (∀ u lam a, y u lam a ∈ Bl (T.hwin (.inr u) lam a)) → Setting.Runs c rv y (tab y) (val y))
    (hε : 0 ≤ ε) {s' : ℕ} (size : s' + 4 * T.count * 2 ^ Fintype.card X ≤ s) :
    (law fun k => m.shown k c (tab (m.live k c)) (val (m.live k c))) ≈[s', T.count * ε] unifIn T.space := by
  -- the selected sides of the sharing look like a family `U` that does not depend on the data
  obtain ⟨Ξ, _, _, U, mem, shared⟩ := m.η.hides fun u => c u.2
  -- Steps 1 and 2: all bundles together look uniform and independent of `U`
  have order := indist_unifIn_order (s := s) (ε := ε) m.coins (slotRank c) 2 (V := T.atomSpace)
    (f := m.entry c tab val) (g := m.shared c) (U := fun ξ => T.share.live (fun u => c u.2) (U ξ))
    (m.entry_congr c tab val good) (m.shared_congr c)
    (fun k => m.entry_hides good hε k (runs _ fun u => m.item_mem good k u _))
    fun k => shared _ (m.valid_primData good k)
  -- Step 3: the revealed tables are sums of their tables and of the selected shares
  have small : 2 * Fintype.card T.Atom ≤ 4 * T.count := by have := T.card_atom_le; omega
  have sums := indist_unifIn_sums (U := fun ξ => T.share.live (fun u => c u.2) (U ξ)) (f := m.atom c tab val)
    (b := fun k => (m.shared c k k.2.2.2.2.1).2) (S := T.space) (fun a => some (T.atomClass a))
    (fun o => by simpa only [Option.some.injEq] using T.space_eq o) order isProj_sidePart
    (fun ξ => sidePart_mem (valid_live _ (mem ξ))) ((Nat.add_le_add_left (Nat.mul_le_mul_right _ small) _).trans size)
  refine ((Indist.of_eq (law_congr fun k => funext fun o => (m.shown_eq c tab val k o).trans
    (Finset.sum_congr (by simp) fun _ _ => rfl))).trans sums).mono le_rfl ?_
  rw [zero_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast T.card_slot_lt) hε

end Print

end Pke.IndependentFactors.Lane
