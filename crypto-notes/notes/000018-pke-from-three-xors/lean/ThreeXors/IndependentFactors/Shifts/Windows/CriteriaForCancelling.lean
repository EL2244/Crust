import ThreeXors.IndependentFactors.Shifts.Reduction.DataOfErrorTerms

/-! # Criteria for cancellability

Section 26.10. A monomial is cancellable in a category (`Bin`) if the category has a record whose windows lie inside
those of the monomial and whose classes match. This file constructs such records. In the passes 0 and 1 the record is an
unknown term with a single open root, and the rest of the monomial is its datum (`cancellable_of_entrySite`,
Lemma 26.52). In the later passes all vertices of the monomial are open, and after the last pass the record is a
terminal (`cancellable_of_laterSite`, Lemma 26.53). -/

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Noise Finset Classical MvPolynomial

/-- To prove an additive property of a polynomial in `Mon F G T` that reads only symbols of `A`, it is enough to
consider monomials of the same kind. -/
@[elab_as_elim] theorem Symbols.Mon_supported_induction {X N Cl : Type} [DecidableEq X] {S : Symbols X N Cl}
    {F G : Finset X} {T : Set (Multiset Cl)} {A : Set N} {f : Poly X N} {P : Poly X N → Prop} (hf : f ∈ S.Mon F G T)
    (hA : f ∈ supported (Table X) A) (zero : P 0) (add : ∀ f g, P f → P g → P (f + g))
    (mono : ∀ m a, (∀ ν ∈ m.support, ν ∈ A ∧ F ⊆ S.win ν) → a ∈ Bl (F ∪ G) → S.type m ∈ T → P (monomial m a)) : P f :=
  f.as_sum ▸ Finset.sum_induction _ P add zero fun m hm =>
    let ⟨win, ha, hT⟩ := hf m (mem_support_iff.1 hm)
    mono m _ (fun ν hν => ⟨mem_supported.1 hA ((mem_vars_iff_mem_support ν).2 ⟨m, hm, hν⟩), win ν hν⟩) ha hT

theorem monomial_mem_supported {X N : Type} {A : Set N} {m : N →₀ ℕ} (h : ∀ ν ∈ m.support, ν ∈ A) (a : Table X) :
    (monomial m a : Poly X N) ∈ supported (Table X) A := by
  rw [monomial_eq]
  exact mul_mem (Subalgebra.algebraMap_mem _ a) (prod_mem fun ν hν => pow_mem (X_mem_supported.2 (h ν hν)) _)

attribute [local irreducible] Symbols.Mon

namespace Shift

/-- The category of an unknown term with this header. -/
def Head.bin {T : Setting} (d : Head T) : Bin T := ⟨d.use.chain, d.use.level, d.use.pass, d.use.slot, d.pay⟩

/-- A batch with the track, level and pass of a category, and a dummy label and format. It serves to ask which roots the
category admits. -/
def Bin.use {T : Setting} (b : Bin T) : Use T := ⟨b.chain, b.level, b.pass, b.slot, 0, ⟨0, 0, 0, 0, []⟩⟩

namespace Setting.Graded
variable {T : Setting} (g : T.Graded)
include g

/-- The term width of the carriers of unknown terms never exceeds the common bound `wt`. -/
theorem wD_le_wt (h) {i} (hi : i ≤ T.R + 1) : T.wD h i ≤ T.p.wt := (g.wD_le_W h hi).trans (T.p.W_le h i hi)

/-- That term width grows with the pass. -/
theorem wD_mono (h) {i j} (le : i ≤ j) (hj : j ≤ T.R + 1) : T.wD h i ≤ T.wD h j := by
  induction j, le using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    have := g.wD_succ h j (by omega)
    have := g.wD_le_W h (i := j) (by omega)
    have := ih (by omega)
    omega

end Setting.Graded

namespace Ledger
variable {S : Ledger}

/-- Which roots a batch admits depends only on its track, level and pass. -/
theorem admits_congr {u u' : Use S.toSetting} (c : u.chain = u'.chain) (l : u.level = u'.level) (p : u.pass = u'.pass)
    (r) : S.Admits u r ↔ S.Admits u' r := by
  cases r <;> simp only [Admits, c, l, p]

theorem Fits.lt {id x} (h : S.Fits id x) : id < S.L.nI := h.1

theorem fits_empty {id} (h : id < S.L.nI) : S.Fits id .empty := ⟨h, Palette.fits_empty⟩

theorem Fits.merge {id x y} (h : S.Fits id x) (h' : S.Fits id y) : S.Fits id (x.merge y) := ⟨h.1, h.2.merge h'.2⟩

/-- Lemma 24.15(b): four grids that fit one label fit one reference label. -/
theorem exists_fits (g : S.Graded) {G : Finset S.GridOf} {ω} (card : #G ≤ 4) (valid : ∀ x ∈ G, S.L.Valid S.me S.p.wt x)
    (fits : ∀ x ∈ G, S.L.Fits S.me ω x) : ∃ id, id < S.L.nI ∧ ∀ x ∈ G, S.Fits id x := by
  obtain ⟨i, hi⟩ := g.rich (G.biUnion (S.L.pos S.me))
    (noClash_iff_exists_label.2 ⟨ω, fun l hl => let ⟨x, hx, hl⟩ := mem_biUnion.1 hl; fits x hx l hl⟩)
    ((card_biUnion_le_card_mul _ _ _ fun x hx => Palette.card_pos_le (valid x hx)).trans
      ((Nat.mul_le_mul_right _ card).trans_eq (by simp only [mul_assoc])))
  exact ⟨i, i.2, fun x hx => ⟨i.2, fun l hl => hi l (mem_biUnion.2 ⟨x, hx, hl⟩)⟩⟩

/-- In particular, a grid with consistent pos(x) fits a reference label. -/
theorem exists_fits_of_noClash (g : S.Graded) {x : S.GridOf} (valid : S.L.Valid S.me S.p.wt x)
    (h : NoClash (S.L.pos S.me x)) : ∃ id, S.Fits id x :=
  let ⟨ω, hω⟩ := Palette.exists_fits_iff.2 h
  (exists_fits g (G := {x}) (ω := ω) (by simp) (by simpa) (by simpa)).imp fun _ h => h.2 x (mem_singleton_self x)

/-- Induced terms always go to another track. -/
theorem _root_.Pke.IndependentFactors.Shift.IsStage.ne_below_any_level {T : Setting} {h : Fam T.R} {e : ℕ}
    (s : IsStage h e) (e' i : ℕ) : h ≠ (below h e' i).1 := by
  cases h <;> simp only [below, IsStage] at s ⊢ <;> (try split_ifs) <;> simp

/-- Lemma 26.24(c): the class of an admitted root is old, that is, not created on this track in this pass or a later
one. -/
theorem Admits.old {u r} (h : S.Admits u r) (stage : IsStage u.chain u.level) : r.cls.Old u.chain u.pass := by
  cases r with
  | rek y a K e =>
    have key (c : y.plane.chain = u.chain) : y.plane.pass < u.pass := h.elim (·.2) fun h =>
      absurd (c.trans (congrArg Prod.fst h.2).symm) ((c ▸ stage : IsStage y.plane.chain u.level).ne_below_any_level _ _)
    rw [Root.cls]
    split_ifs with c
    exacts [fun e => key (c.trans e.symm), key]
  | ren | nrm | shr | cp => exact fun _ => h.2
  | _ => trivial

variable (S) in
/-- The hypotheses of Lemma 26.53 on a category `b` of pass at least 2, a content `x` that is compatible with its
unknown, and a mark term `mu`. They give a header, or a terminal after the last pass. -/
structure LaterSite (b : Bin S.toSetting) (x : S.GridOf) (mu : S.LitSet) : Prop where
  stage : IsStage b.chain b.level
  /-- The two frames are equal. -/
  diag : b.slot false = b.slot true
  pay : S.IsPay b.chain b.level b.pass b.pay
  content : S.L.Content S.me b.chain b.pass x
  valid : S.L.Valid S.me (S.wD b.chain b.pass) x
  /-- The content is compatible with the unknown: it fits one reference label together with the unknown's tags. -/
  fits : ∃ id dep, S.Fits id x ∧ S.Tagged id dep b.pay ∧ ∀ q, dep q ≤ S.R
  /-- `mu` is a mark term, of some grade `d`. -/
  mu : ∃ d, (d = 0 ∨ b.chain = .inp ∧ d < b.pass) ∧ Fresh (S.MarkOf d) (S.wB b.pass) mu

variable (S) in
/-- The multiset of classes is open for `(h, i)`: it is a nonempty, small antichain of the color `(h, i)`, so that this
pass can open vertices of these classes together. -/
structure IsOpen (h : Fam S.R) (i : ℕ) (t : Multiset S.Cl) : Prop where
  ne : t ≠ 0
  antichain : Antichain t
  card : t.card ≤ S.sN i
  col : ∀ c ∈ t, S.col (.cls c) = some (h, i)

variable (S) in
/-- The hypotheses of Lemma 26.52 on a category `b` of pass 0 or 1, a state `Y`, a filter `ka`, a term `be` of entry
literals, a mark term `mu` and an entry root `r`. They give an unknown term with the open vertex `r`. -/
structure EntrySite (b : Bin S.toSetting) (Y : Triple S.w.At) (ka : S.GridOf) (be mu : S.LitSet)
    (r : Root S.toSetting) : Prop where
  stage : IsStage b.chain b.level
  pass : b.pass ≤ 1
  slot : b.pass = 0 ↔ b.slot false ≠ b.slot true
  pay : S.IsPay b.chain b.level b.pass b.pay
  state : S.A.IsState b.slot Y
  /-- The carrier lies inside the window of the unknown. -/
  payWin : S.A.stateSet Y ⊆ S.unknownWin b.pay
  /-- `ka` is a filter. -/
  cut : S.L.Cut S.me b.chain b.pass (S.wD b.chain b.pass) ka
  /-- The filter is compatible with the unknown. -/
  fits : ∃ id dep, S.Fits id ka ∧ S.Tagged id dep b.pay ∧ ∀ q, dep q ≤ S.R
  /-- `mu` is a mark term, of some grade `d`. -/
  mu : ∃ d, (d = 0 ∨ b.chain = .inp ∧ d < 2) ∧ Fresh (S.MarkOf d) (S.wB b.pass) mu
  /-- `be` consists of entry literals for the class of `r`. -/
  be : Fresh (S.IsEntryLiteral { b.use with kind := ⟨0, 0, 0, 0, [(r.cls, [])]⟩ }) (S.wB b.pass) be
  entry : r.cls.Entry
  zero : b.pass = 0 → r.cls ≠ .copy b.chain
  base : S.IsBase r
  admits : S.Admits b.use r
  /-- The carrier lies inside the window of the root. -/
  win : S.A.stateSet Y ⊆ S.rootWin r

variable (S) in
/-- The multiset of classes is postponed for `(h, i, c)`: it describes vertices that wait in the datum for pass 2, next
to an open root of the class `c`. -/
structure IsPostponed (h : Fam S.R) (i : ℕ) (c : RC S.R) (t : Multiset S.Cl) : Prop where
  antichain : Antichain t
  card : t.card ≤ S.sN i
  col : ∀ c' ∈ t, S.col (.cls c') = some (h, 2)
  ne : ∀ c' ∈ t, c'.1 ≠ c
  zero : i = 0 → ∀ c' ∈ t, c'.1 ≠ .copy h

theorem isPostponed_zero {h i c} : S.IsPostponed h i c 0 := ⟨antichain_zero, Nat.zero_le _, nofun, nofun, nofun⟩

/-- An admitted entry root has the color of pass 1 on the track of the batch. -/
theorem Admits.col_entry {u r} (h : S.Admits u r) (entry : r.cls.Entry) :
    S.col (.cls (r.cls, [])) = some (u.chain, 1) := by
  have one (f : Fam S.R) : (colorsFrom f 1)[0]? = some (f, 1) := getElem?_colorsFrom_eq_some.2 ⟨S.one_le_R, rfl⟩
  cases r with
  | cell => exact Owner.holderColor_cls_eq_some.2 ⟨trivial, (one _).trans (congrArg (fun x => some (x.1, 1)) h)⟩
  | copy => exact Owner.holderColor_cls_eq_some.2 ⟨trivial, h ▸ one _⟩
  | shift | lane => exact Owner.holderColor_cls_eq_some.2 ⟨trivial, (show _ = _ from h) ▸ one _⟩
  | rek => rw [Root.cls] at entry; split_ifs at entry <;> exact entry.elim
  | _ => exact entry.elim

/-- For every postponed multiset of old classes, there are a reference label and a format with which these data form an
unknown term. -/
theorem EntrySite.exists_isDebt {b Y ka be mu r t} (h : S.EntrySite b Y ka be mu r)
    (ht : S.IsPostponed b.chain b.pass r.cls t) (old : ∀ c ∈ t, c.1.Old b.chain b.pass) : ∃ id k, k.TM = t ∧
      S.IsDebt (⟨⟨b.chain, b.level, b.pass, b.slot, id, k⟩, b.pay, .state Y, ka, be, mu⟩, [(r, [])]) := by
  obtain ⟨id, dep, fits, tagged, dep_le⟩ := h.fits
  obtain ⟨grade, hg, hmu⟩ := h.mu
  have pass := h.pass
  -- The format opens the class of r and postpones t. Their root classes differ, so together they are an antichain.
  have kind : S.IsFormat b.chain b.pass ⟨0, dep, grade, t, [(r.cls, [])]⟩ :=
    { dep := fun q => ⟨Nat.zero_le _, dep_le q⟩
      grade := hg.imp_right (.imp_right (·.trans_le (le_max_right ..)))
      antichain := antichain_add.2 ⟨ht.antichain, antichain_singleton _, fun c hc c' hc' e =>
        ht.ne c hc (e.1.trans (congrArg Prod.fst (List.mem_singleton.1 hc')))⟩
      old := fun c hc => (Multiset.mem_add.1 hc).elim (old c) fun e => List.mem_singleton.1 e ▸ h.entry.old
      colN := fun c hc => by rw [max_eq_right pass, List.mem_singleton.1 hc]; exact h.admits.col_entry h.entry
      colM := ht.col
      early := fun _ => ⟨ht.card, _, rfl, h.entry⟩
      zero := fun z c hc => (Multiset.mem_add.1 hc).elim (ht.zero z c) fun e => List.mem_singleton.1 e ▸ h.zero z
      late := by omega }
  -- With this format and the reference label of the filter, the hypotheses are those of a valid unknown term.
  exact ⟨id, _, rfl,
    { head :=
        { use := ⟨h.stage, pass.trans S.one_le_R, h.slot, fits.lt, kind⟩
          pay := h.pay
          tagged := tagged
          car := ⟨pass, h.state, h.payWin⟩
          mu := hmu
          early := fun _ => ⟨h.cut, fits, h.be⟩
          late := nofun }
      cl := rfl
      node := List.forall_mem_singleton.2
        ⟨h.base.before _, (admits_congr rfl rfl rfl _).1 h.admits, h.win.trans subset_union_left⟩ }⟩

end Ledger

namespace Engine
variable (S : Engine)

variable {S} in
theorem mem_admitted_congr {u u' : Use S.toSetting} {f} (h : f ∈ S.admitted u) (c : u.chain = u'.chain)
    (l : u.level = u'.level) (p : u.pass = u'.pass) : f ∈ S.admitted u' := by
  simpa only [admitted, Ledger.admits_congr c l p, p] using h

theorem mem_admitted {u f} :
    f ∈ S.admitted u ↔ f ∈ supported S.Tb {ν : S.F.Node | S.Before u.pass ν.1.1 ∧ S.Admits u ν.1.1} := .rfl

/-- The expansion of a vertex by `d` steps keeps its window. Its multidegrees are nonempty antichains of at most 2^d
classes, each `d` steps below that of the vertex. -/
theorem ex_mem (ν : Node S.toSetting) (d : ℕ) : S.ex ν d ∈ S.F.symbols.Mon (S.win ν) univ
    {t | t ≠ 0 ∧ Antichain t ∧ t.card ≤ 2 ^ d ∧ ∀ c ∈ t, ν.cl.Below d c} := by
  unfold Ledger.ex
  split_ifs with h
  exacts [by simpa only [S.win_raw, S.cl_raw, Ledger.raw] using S.F.expand_mem (⟨ν.1, h⟩, ν.2) d, zero_mem _]

/-- The expansion of a vertex is admitted if its root is. -/
theorem ex_mem_admitted {u} {ν : Node S.toSetting} (before : S.Before u.pass ν.1) (admits : S.Admits u ν.1) (d : ℕ) :
    S.ex ν d ∈ S.admitted u := by
  unfold Ledger.ex
  split_ifs
  · refine supported_mono ?_ (S.F.expand_mem_supported _ d)
    rintro ⟨_, β⟩ ⟨rfl, -⟩
    exact ⟨before, admits⟩
  · exact zero_mem _

theorem C_mem_admitted (u) (a : S.Tb) : C a ∈ S.admitted u := S.mem_admitted.2 (Subalgebra.algebraMap_mem _ a)

variable {S} in
theorem mul_mem_admitted {u f g} (hf : f ∈ S.admitted u) (hg : g ∈ S.admitted u) : f * g ∈ S.admitted u :=
  S.mem_admitted.2 (mul_mem (S.mem_admitted.1 hf) (S.mem_admitted.1 hg))

/-- The symbol of a vertex of the forest is its variable. -/
theorem sym_raw (ν : S.F.Node) : S.sym (S.raw ν) = X ν := dite_eq_left ν.1.2

variable {S} {b : Bin S.toSetting} {F G : Finset S.X} {T : Set (Multiset S.Cl)} {f : S.P}

/-- A datum of a record, times the record's monomial, is cancellable in the record's category. -/
theorem mul_mono_mem_cancellable {x : S.Ent} (hf : f ∈ S.Sp x) : f * S.mono x ∈ S.cancellable (S.bin x) :=
  emb_mem_iSup (Sp := S.Sp) (emb := S.emb) (s := S.ents (S.bin x)) (mem_filter.2 ⟨mem_univ _, rfl⟩) hf

/-- The case of an unknown term, with its space of data spelled out. -/
theorem datum_mul_mem_cancellable {d : Debt S.toSetting} (hd : S.IsDebt d) (adm : f ∈ S.admitted d.1.bin.use)
    (hf : f ∈ S.F.symbols.Mon (S.A.cset d.1.Y ∪ S.beSet d.1) (S.muSet d.1) {d.1.use.kind.TM}) :
    f * (d.2.map S.sym).prod ∈ S.cancellable d.1.bin :=
  mul_mono_mem_cancellable (x := .inl ⟨d, hd⟩)
    ⟨mem_admitted_congr (u' := d.1.use) adm rfl rfl rfl, hf⟩

/-- A polynomial times a vertex `ν` is cancellable if each of its multidegrees has an unknown term with the open vertex
`ν` and small enough windows. -/
theorem mul_sym_mem_cancellable {ν : Node S.toSetting} (hf : f ∈ S.F.symbols.Mon F G T) (adm : f ∈ S.admitted b.use)
    (h : ∀ t ∈ T, (∀ c ∈ t, c.1.Old b.chain b.pass) → ∃ d, S.IsDebt (d, [ν]) ∧ d.bin = b ∧ d.use.kind.TM = t ∧
      S.A.cset d.Y ∪ S.beSet d ⊆ F ∧ S.A.cset d.Y ∪ S.beSet d ∪ S.muSet d ⊆ F ∪ G) (stage : IsStage b.chain b.level) :
    f * S.sym ν ∈ S.cancellable b := by
  refine Symbols.Mon_supported_induction hf adm (by simp) (fun _ _ h h' => by rw [add_mul]; exact add_mem h h')
    fun m a win ha hT => ?_
  obtain ⟨d, hd, rfl, tm, sub, sub'⟩ := h _ hT fun c hc =>
    let ⟨ν, hν, e⟩ := Symbols.mem_type.1 hc
    e ▸ (win ν hν).1.2.old stage
  simpa using datum_mul_mem_cancellable hd (monomial_mem_supported (fun ν hν => (win ν hν).1) a)
    (Symbols.monomial_mem_Mon (fun ν hν => sub.trans (win ν hν).2) (Bl.mono ha sub') tm.symm)

/-- **Lemma 26.52.** In the passes 0 and 1, an entry root times an admitted polynomial is cancellable, if the polynomial
lies on the windows of the header and has postponed multidegrees. -/
theorem cancellable_of_entrySite {Y ka be mu r} (first : S.EntrySite b Y ka be mu r)
    (hf : f ∈ S.F.symbols.Mon (S.A.stateSet Y ∪ ka.set S.σ ∩ S.σ.meet be) (ka.set S.σ ∩ S.σ.meet mu) T)
    (adm : f ∈ S.admitted b.use) (h : ∀ t ∈ T, S.IsPostponed b.chain b.pass r.cls t) :
    f * S.sym (r, []) ∈ S.cancellable b :=
  mul_sym_mem_cancellable hf adm (fun t ht old =>
    let ⟨_, _, tm, debt⟩ := first.exists_isDebt (h t ht) old
    ⟨_, debt, rfl, tm, subset_rfl, subset_rfl⟩) first.stage

/-- After the last pass, an admitted polynomial is cancellable if its windows contain the content of a terminal. -/
theorem cancellable_of_isFinal {h e π g x} (hφ : S.IsFinal ⟨h, e, π, g, x⟩)
    (adm : f ∈ S.admitted (Bin.use ⟨h, e, S.R + 1, fun _ => g, π⟩)) (hf : f ∈ S.F.symbols.Mon (x.set S.σ) G T) :
    f ∈ S.cancellable ⟨h, e, S.R + 1, fun _ => g, π⟩ :=
  have mem : f ∈ S.F.symbols.Mon (x.set S.σ) ∅ Set.univ := Symbols.Mon_mono subset_rfl (by simp) (Set.subset_univ T) hf
  mul_one f ▸ mul_mono_mem_cancellable (x := .inr ⟨_, hφ⟩)
    ⟨mem_admitted_congr (u' := Final.use ⟨h, e, π, g, x⟩) adm rfl rfl rfl, mem⟩

/-- Admitted vertices whose windows contain the content, and whose classes form an open multiset, are the open vertices
of some unknown term. -/
theorem _root_.Pke.IndependentFactors.Shift.Ledger.LaterSite.exists_isDebt {x mu} (site : S.LaterSite b x mu)
    (le : b.pass ≤ S.R) {N : List (Node S.toSetting)} (o : S.IsOpen b.chain b.pass (N.map Node.cl : List _))
    (node : ∀ ν ∈ N, S.Before b.pass ν.1 ∧ S.Admits b.use ν.1 ∧ x.set S.σ ⊆ S.win ν) :
    ∃ id k, k.TM = 0 ∧
      S.IsDebt (⟨⟨b.chain, b.level, b.pass, b.slot, id, k⟩, b.pay, .win x, x.drop b.chain, mu, mu⟩, N) := by
  obtain ⟨id, dep, fits, tagged, dep_le⟩ := site.fits
  obtain ⟨grade, hg, hmu⟩ := site.mu
  have two := site.content.two_le
  -- The format has the grades of x, opens the classes of all the vertices and postpones none.
  have kind : S.IsFormat b.chain b.pass ⟨x.dep, dep, grade, 0, N.map Node.cl⟩ :=
    { dep := fun q => ⟨(site.valid.dep_lt q).elim (·.trans_le (Nat.zero_le _)) fun h => h.2.le.trans q.is_le, dep_le q⟩
      grade := hg.imp_right (.imp_right (·.trans_le (le_max_left ..)))
      antichain := (zero_add (_ : Multiset S.Cl)).symm ▸ o.antichain
      old := by
        simp only [zero_add, Multiset.mem_coe, List.forall_mem_map]
        exact fun ν hν => (node ν hν).2.1.old site.stage
      colN := fun c hc => by rw [max_eq_left (by omega)]; exact o.col c hc
      colM := nofun
      early := by omega
      zero := by omega
      late := fun _ => ⟨rfl, fun e => o.ne (congrArg _ e), o.card⟩ }
  -- With this format and the reference label of x, the hypotheses are those of a valid unknown term.
  exact ⟨id, _, rfl,
    { head :=
        { use := ⟨site.stage, le, iff_of_false (show b.pass ≠ 0 by omega) (not_not.2 site.diag), fits.lt, kind⟩
          pay := site.pay
          tagged := tagged
          car := ⟨site.content, site.valid, fits, rfl⟩
          mu := hmu
          early := fun h : b.pass ≤ 1 => by omega
          late := by rintro _ ⟨⟩; exact ⟨rfl, rfl⟩ }
      cl := rfl
      node := fun ν hν => (node ν hν).imp_right (.imp_left (Ledger.admits_congr rfl rfl rfl _).1) }⟩

/-- A monomial is its coefficient times the product of the symbols of its vertices. -/
theorem monomial_eq_C_mul (m : S.F.Node →₀ ℕ) (a : S.Tb) :
    monomial m a = C a * ((m.toMultiset.toList.map S.raw).map S.sym).prod := by
  rw [List.map_map, show S.sym ∘ S.raw = X from _root_.funext S.sym_raw, ← Multiset.prod_coe, ← Multiset.map_coe,
    Multiset.coe_toList, monomial_eq, Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index (by simp) (by simp [pow_add])]

/-- Lemma 26.53 for one monomial: all its vertices are open, and its coefficient is the datum. -/
private theorem monomial_mem_cancellable {x mu} (site : S.LaterSite b x mu) (le : b.pass ≤ S.R) {m : S.F.Node →₀ ℕ} {a}
    (node : ∀ ν ∈ m.support, S.Before b.pass ν.1.1 ∧ S.Admits b.use ν.1.1 ∧ x.set S.σ ⊆ S.F.win ν)
    (ha : a ∈ Bl (x.set S.σ ∪ (x.drop b.chain).set S.σ ∩ S.σ.meet mu))
    (o : S.IsOpen b.chain b.pass (S.F.symbols.type m)) : monomial m a ∈ S.cancellable b := by
  have type : (((m.toMultiset.toList.map S.raw).map Node.cl : List _) : Multiset S.Cl) = S.F.symbols.type m := by
    rw [List.map_map, ← Multiset.map_coe, Multiset.coe_toList]; rfl
  obtain ⟨id, k, tm, debt⟩ := site.exists_isDebt le (type ▸ o)
    (List.forall_mem_map.2 fun ν hν => node ν (by simpa using hν))
  rw [monomial_eq_C_mul]
  have mem : C a ∈ S.F.symbols.Mon (x.set S.σ ∪ (x.drop b.chain).set S.σ ∩ S.σ.meet mu)
      ((x.drop b.chain).set S.σ ∩ S.σ.meet mu) {0} :=
    Symbols.C_mem_Mon (Bl.mono ha (union_subset subset_rfl subset_union_right))
  rw [← tm] at mem
  have := datum_mul_mem_cancellable (f := C a) debt (S.mem_admitted.2 (Subalgebra.algebraMap_mem _ a))
  exact this mem

/-- **Lemma 26.53.** From pass 2 on, an admitted polynomial is cancellable if it lies on the windows of a content and a
mark term and, unless the passes are over, has open multidegrees. -/
theorem cancellable_of_laterSite {x mu} (site : S.LaterSite b x mu)
    (hf : f ∈ S.F.symbols.Mon (x.set S.σ) ((x.drop b.chain).set S.σ ∩ S.σ.meet mu) T) (adm : f ∈ S.admitted b.use)
    (h : b.pass ≤ S.R → ∀ t ∈ T, S.IsOpen b.chain b.pass t) : f ∈ S.cancellable b := by
  obtain last | le := (site.content.le).eq_or_lt
  -- After the last pass, x is the content of a terminal.
  · obtain ⟨id, dep, fits, tagged, -⟩ := site.fits
    have e : b = ⟨b.chain, b.level, S.R + 1, fun _ => b.slot false, b.pay⟩ :=
      Bin.ext rfl rfl last (funext fun a => by cases a; exacts [rfl, site.diag.symm]) rfl
    have hφ : S.IsFinal ⟨b.chain, b.level, b.pay, b.slot false, x⟩ :=
      ⟨site.stage, last ▸ site.pay, ⟨last ▸ site.content, last ▸ site.valid⟩, id, dep, fits, tagged⟩
    rw [e]
    exact cancellable_of_isFinal hφ (e ▸ adm) hf
  -- Until then, each monomial has an unknown term of its own.
  · replace le := Nat.le_of_lt_succ le
    exact Symbols.Mon_supported_induction hf adm (zero_mem _) (fun _ _ => add_mem) fun m a win ha hT =>
      monomial_mem_cancellable site le (fun ν hν => and_assoc.1 (win ν hν)) ha (h le _ hT)

end Engine

end Shift

end Pke.IndependentFactors
