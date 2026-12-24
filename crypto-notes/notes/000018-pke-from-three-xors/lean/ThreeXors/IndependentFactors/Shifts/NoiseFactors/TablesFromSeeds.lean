import ThreeXors.IndependentFactors.Shifts.NoiseFactors.ErrorTermsAndInclusions

/-! # The tables of the noise factors

Definitions 25.11 and 25.12. A `Print` realizes the five gadgets and the link tables. From its keys, the coefficients
and values of the branching programs, and the hidden bits `c`, this file defines the aggregates (`letter`), the masks,
the planted tables (`hat`), the table that the reduction outputs (`known`) and the revealed tables (`shown`). -/

noncomputable section

namespace Pke.IndependentFactors.Lane

open Pke.Keys Classical

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A realization at `(s, ε)` (Definition 25.11): the maps from keys to tables of the five gadgets, and for each link a
link table `p` that looks uniform among the tables blind to its window. -/
structure Print (T : Setting X) (s : ℕ) (ε : ℝ) : Type 1 where
  /-- The opening (G1). -/
  ν : T.opening.Maps s ε
  /-- The first copy (G2). -/
  μ₁ : T.norm.Maps s ε
  /-- The edge copy (G3). -/
  μ₂ : T.second.Maps s ε
  /-- The sharing (G4), whose shares do not depend on the data. -/
  η : T.share.Maps (fun _ _ => True) s ε
  /-- The side copy (G5). -/
  μ₃ : T.third.Maps s ε
  /-- The keys of a link. -/
  PKey : T.PRoot → Type
  [finite : ∀ r, Finite (PKey r)] [nonempty : ∀ r, Nonempty (PKey r)]
  /-- The link table, as a function of its key. -/
  p : ∀ r, PKey r → Table X
  p_mem : ∀ r k, p r k ∈ Bl (T.pWin r)
  p_hides : ∀ r, law (p r) ≈[s, ε] unifOn (Bl (T.pWin r))

attribute [instance] Print.finite Print.nonempty

namespace Setting
variable (T : Setting X)

/-- A coefficient for each edge of each site. The reduction knows these. -/
abbrev Tabs : Type := T.Site → T.Ed → Table X

/-- A value for each site. The reduction does not know these. -/
abbrev Vals : Type := T.Site → Table X

/-- A table for each input name, node pair and side, such as the family Θ^c of the selected candidates. -/
abbrev Live : Type := T.Prim → T.Core → Bool → Table X

variable {T}

/-- The hidden bit that the edge of an edge name reads, or 1 if it reads none. -/
def bit (c : T.V → F2) (v : T.Pair) : F2 := (T.scal v.1 v.2).elim 1 c

/-- The value at the tail of an edge name, which is 1 if the tail is empty. -/
def tailVal (val : T.Vals) (v : T.Pair) : Table X := (T.next v.1 v.2).elim 1 val

/-- The branching programs are evaluated at `c`: coefficients and values are blind to their windows and satisfy the
equation of Lemma 25.4(d), and the results are the values `rv` of the sinks and the selected candidates `live`. -/
structure Runs (c : T.V → F2) (rv : T.Root → Table X) (live : T.Live) (tab : T.Tabs) (val : T.Vals) : Prop where
  tab_mem : ∀ σ e, tab σ e ∈ Bl (T.tagWin σ)
  val_mem : ∀ σ, val σ ∈ Bl (T.tagWin σ)
  val_eq : ∀ σ, val σ = ∑ e, bit c (σ, e) • (tab σ e * tailVal val (σ, e))
  root : ∀ ρ d h, val (T.siteRoot ρ d h) = rv ρ
  leg : ∀ u lam d h, val (T.siteLeg u lam d h) = live u lam false
  half : ∀ u lam a, val (T.siteHalf u lam a) = live u lam a

end Setting

namespace Print
variable {T : Setting X} {s : ℕ} {ε : ℝ} (m : Print T s ε)

/-- The own keys of Definition 25.11: the keys of the boxes (G1), of the unknown terms (G2) and of the edge names (G3),
the coins of the sharing (G4), the keys of the shares (G5), and the parts of H_g and q_{l,e} at unassigned helper
names. -/
abbrev Own : Type := (∀ κ, m.ν.Key κ) × (∀ d, m.μ₁.Key d) × (∀ v, m.μ₂.Key v) × m.η.Ω × (∀ j, m.μ₃.Key j) ×
  (∀ g, T.H₀ g) × ∀ x : T.Ln × Bool, T.Q₀ x.1 x.2

/-- The keys of the noise factors: those of the links, and the own keys. -/
abbrev Key : Type := (∀ r, m.PKey r) × m.Own

variable (k : m.Key)

/-- The value K_b of a box. -/
def cell (κ : T.Cell) : Table X := m.ν.value κ (k.2.1 κ)

/-- The link table P_r. -/
def root (r : T.PRoot) : Table X := m.p r (k.1 r)

/-- The new factors P̃ (side `false`) and Q̃ (side `true`) of an edge name in the copy (G3). -/
def out₂ (v : T.Pair) (lam : T.Core) (a : Bool) : Table X :=
  m.μ₂.out v (k.2.2.2.1 v) (T.secondComp lam) (Setting.ix a)

/-- The merged new factors P̃ (`a = false`) and Q̃ (`a = true`) of the side `β` of an input name in the copy (G5). -/
noncomputable def out₃ (u : T.Prim) (β : F2) (lam : T.Core) (a : Bool) : Table X :=
  m.μ₃.merged T.side k.2.2.2.2.2.1 (u, β) (T.thirdComp lam) (Setting.ix a)

/-- The candidates Θ^β of an input name (Definition 25.12(ii)): the link table and Q̃. The circuit decrypts the pair
that the hidden bit selects. -/
noncomputable def item (u : T.Prim) (β : F2) (lam : T.Core) (a : Bool) : Table X :=
  bif a then m.out₃ k u β lam true else m.root k (.inr (u, lam, β))

/-- The selected candidates Θ^c. -/
noncomputable def live (c : T.V → F2) : T.Live := fun u => m.item k u (c u.2)

/-- The known table A of an unknown term, the last column of Definition 25.7. -/
def debtTable (tab : T.Tabs) : T.Debt → Unit → Table X
  | .inl (.tail v lam _ σ _, e), _ => m.out₂ k v lam true * tab σ e
  | .inl (x, e), _ => tab x.site e
  | .inr (.mask v lam ..), _ => m.root k (.inl (v, lam))
  | .inr (.leg v lam ..), _ => m.root k (.inl (v, lam))
  | .inr (.shift _), _ => 1

/-- The data of the first copy (G2): for each unknown term, the two factors of its opened box, the left one multiplied
by the known table. -/
noncomputable def normData (tab : T.Tabs) : (T.debts.pairs T.opening).Data :=
  T.debts.data m.ν (fun _ => False) (m.debtTable k tab) k.2.1

/-- The middle factors μ of a name: the new factors of (G2), merged over the unknown terms with that name. -/
noncomputable def midTable (n : T.Name) (c : T.norm.Comp) (a : Fin 2) : Table X :=
  m.μ₁.merged Geo.target k.2.2.1 n c a

/-- The data of the copy (G3): the middle factors of the edge names. -/
noncomputable def pairData : (Pairs.ofComps T.Pair T.norm.Comp fun v => T.mid (.inl v)).Data :=
  (fun i => m.midTable k (.inl i.1) i.2 0, fun j => m.midTable k (.inl j.1) j.2 1)

/-- The data of the sharing (G4): the middle factors of the input names. -/
noncomputable def primData : (Pairs.ofComps T.Prim T.norm.Comp fun u => T.mid (.inr u)).Data :=
  (fun i => m.midTable k (.inr i.1) i.2 0, fun j => m.midTable k (.inr j.1) j.2 1)

/-- The data of the copy (G5): the two factors of each share. -/
noncomputable def sideData : T.share.sides.Data :=
  (fun j => m.η.prod k.2.2.2.2.1 (m.primData k) j 0, fun j => m.η.prod k.2.2.2.2.1 (m.primData k) j 1)

/-- The post P_r + P̃_r, by which the link table takes the place of the new factor P̃_r. -/
noncomputable def linkPost (r : T.PRoot) : Table X :=
  m.root k r + r.elim (fun x => m.out₂ k x.1 x.2 false) fun x => m.out₃ k x.1 x.2.2 x.2.1 false

/-- The values of the aggregates. They depend on the coefficients, but not on the hidden bits or the values of sites. -/
noncomputable def letter (tab : T.Tabs) : T.Letter → Table X :=
  Sum.elim (T.opening.total fun κ => m.ν.post κ (k.2.1 κ)) <|
    Sum.elim (T.norm.total fun d => m.μ₁.post d (k.2.2.1 d) (m.normData k tab)) <|
      Sum.elim (T.second.total fun v => m.μ₂.post v (k.2.2.2.1 v) (m.pairData k)) <|
        Sum.elim (m.η.pub k.2.2.2.2.1 (m.primData k)) <|
          Sum.elim (T.third.total fun j => m.μ₃.post j (k.2.2.2.2.2.1 j) (m.sideData k))
            fun l => ∑ r with T.pLetter r = l, m.linkPost k r

/-- The table p_l, the sum of the boxes of the cofactor indices of `l`. -/
noncomputable def w (l : T.Ln) : Table X := ∑ d with T.legLane d = l, m.cell k (.inl d)

/-- The shift ζ_l, the sum of the boxes of the factor contents of `l`. -/
noncomputable def z (l : T.Ln) : Table X := ∑ c with T.contLane c = l, m.cell k (.inr (.inl c))

/-- The mask K_{n,a} of a name on one side. -/
noncomputable def mask (n : T.Name) (a : Bool) : Table X := ∑ lam, m.cell k (.inr (.inr (n, lam, a)))

/-- The planted tables Δ (Definition 25.12(iii)). An edge name has its bit times the link table, and the value of its
tail times Q̃. An input name has the selected candidates. -/
noncomputable def hat (c : T.V → F2) (val : T.Vals) : T.Name → T.Core → Bool → Table X
  | .inl v, lam, false => Setting.bit c v • m.root k (.inl (v, lam))
  | .inl v, lam, true => Setting.tailVal val v * m.out₂ k v lam true
  | .inr u, lam, a => m.live k c u lam a

/-- The table H_g as it would be with nothing planted. -/
noncomputable def maskH (g : T.G) : Table X := k.2.2.2.2.2.2.1 g + ∑ n with T.nameFrame n = g, m.mask k n false

/-- The table H_g, the summand of f_g for which this section is responsible. What is planted on side 0 does not depend
on the values of sites, so these are set to 0. -/
noncomputable def H (c : T.V → F2) (g : T.G) : Table X :=
  m.maskH k g + ∑ n with T.nameFrame n = g, ∑ lam, m.hat k c 0 n lam false

/-- The table q_{l,e}: the masks and planted tables on side 1 of the names of `l` with the mode `e`, and a part at
unassigned helper names. -/
noncomputable def q (c : T.V → F2) (val : T.Vals) (l : T.Ln) (e : Bool) : Table X :=
  k.2.2.2.2.2.2.2 (l, e) + ∑ n with T.lane n = l ∧ T.kind n = e, (m.mask k n true + ∑ lam, m.hat k c val n lam true)

/-- The table that the reduction outputs for the noise factor `l` (Definition 25.12(v)), where `ϱ₀` is the known part of
the summand that the first component puts into f_g. It does not depend on the hidden bits. -/
noncomputable def known (ϱ₀ : T.G → Table X) (l : T.Ln) : Table X :=
  (ϱ₀ (T.frame l) + m.maskH k (T.frame l) +
      ∑ v with T.nameFrame (.inl v) = T.frame l ∧ T.scal v.1 v.2 = none, ∑ lam, m.root k (.inl (v, lam))) * m.w k l +
    ∑ e, (k.2.2.2.2.2.2.1 (T.helper l e) : Table X) * k.2.2.2.2.2.2.2 (l, e) +
    ∑ n with T.lane n = l, m.mask k n false * m.mask k n true +
    ∑ v with T.lane (.inl v) = l ∧ T.next v.1 v.2 = none, m.mask k (.inl v) false * ∑ lam, m.out₂ k v lam true +
    ∑ v with T.lane (.inl v) = l ∧ T.scal v.1 v.2 = none, (∑ lam, m.root k (.inl (v, lam))) * m.mask k (.inl v) true +
    ∑ u with T.lane (.inr u) = l, (∑ lam, m.item k u 0 lam false) * ∑ lam, m.item k u 0 lam true

/-- The values of the revealed tables. -/
noncomputable def shown (c : T.V → F2) (tab : T.Tabs) (val : T.Vals) : T.Shown → Table X :=
  Sum.elim (m.letter k tab) <| Sum.elim (m.w k) <| Sum.elim (m.z k) <| Sum.elim (m.H k c) fun x => m.q k c val x.1 x.2

end Print

end Pke.IndependentFactors.Lane
