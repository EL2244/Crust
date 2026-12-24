import Join.SealLeaf
import Join.LogBound
import Join.ShortTypes
/-! Item types of a block proof whose heads and bodies are spelled from the blocks of committed calls; their tests give Check, Open and Tie. -/
open Finset Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car WitnessLedger WitnessLedger.Par WitnessLedger.Real Frame
variable {B K Gk Gm Bd Yy : Type} [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [IsScalarTower F2 B K] [Fintype Gm]
  [Fintype K] [Fintype Gk] [Fintype Yy] [DecidableEq Yy] {p : St B K (Fin 68) (Fin 4) → St B K (Fin 68) (Fin 4)}
section
variable {Rc Dt : Type} [Inhabited Rc]
variable (B Rc Dt) in
/-- Calls in chains, a test on the symbols of their blocks and outputs, and the data that the blocks spell. -/
structure Net where
  Ca : Type
  [fin : Fintype Ca]
  prev : Ca → Option Ca
  test : Rc → (Ca × Bool × Fin 68 → B) → Prop
  read : Rc → (Ca → Fin 68 → B) → Dt
attribute [instance] Net.fin
namespace Net
variable (n : Net B Rc Dt) (p)
/-- The states st absorb the blocks bl, and the test holds. -/
def Runs (ρ : Rc) (bl : n.Ca → Fin 68 → B) (st : n.Ca → St B K (Fin 68) (Fin 4)) : Prop :=
  (∀ x, st x = (bl x, 0) + (n.prev x).elim 0 fun y => p (st y)) ∧ n.test ρ (sym p bl st)
/-- The block of a call: its input less the output before it. -/
def block (st : n.Ca → St B K (Fin 68) (Fin 4)) (x : n.Ca) : Fin 68 → B := (st x - (n.prev x).elim 0 fun y => p (st y)).1
variable {n p} in
theorem Runs.block {ρ bl st} (h : n.Runs p ρ bl st) : n.block p st = bl := funext fun x => congrArg Prod.fst (sub_eq_iff_eq_add.2 (h.1 x))
variable {n p} in
theorem Runs.self {ρ bl st} (h : n.Runs p ρ bl st) : n.Runs p ρ (n.block p st) st := h.block.symm ▸ h
variable (sg : (Fin 5 × Yy → F2) ≃+ St B K (Fin 68) (Fin 4)) (k : Seal.Kp Yy)
/-- A program with a cell for each call. It serves the records in on, and for those its rows ask that the calls run. -/
structure Laid where
  g : Prg K (Fin 5 × Yy ⊕ Fin 5 × Yy) Rc
  cell : n.Ca ↪ Fin g.C
  on : Rc → Prop
  rows : ∀ ρ (v : Fin g.C → Fin 5 × Yy → F2), on ρ → g.row ρ (fun m => Seal.up K (k.io (v m))) = 0 → ∃ bl, n.Runs p ρ bl fun x => sg (v (cell x))
variable {n p sg k}
/-- The decoder: the data spelled by the blocks of the cells. -/
def Laid.dec (l : n.Laid p sg k) (ρ : Rc) (v : Fin l.g.C → Fin 5 × Yy → F2) : Dt := n.read ρ (n.block p fun x => sg (v (l.cell x)))
/-- The inputs v of the calls meet the rows. -/
def Laid.Meets (l : n.Laid p sg k) (ρ : Rc) (v : Fin l.g.C → Fin 5 × Yy → F2) : Prop := l.g.row ρ (fun m => Seal.up K (k.io (v m))) = 0
variable {q : Gm → MvPolynomial Gk K} (d : ∀ j, (q j).totalDegree ≤ 4) (hp : ∀ v, p (sg v) = sg (k.perm 3 v))
  (t : HLin (fun j v => MvPolynomial.eval v (q j)) n.test) (bat : Bool)
/-- The program of a hash-linear test with gates of degree at most 4, thin or batched. -/
noncomputable def prog (on : Rc → Prop := fun _ => True) : n.Laid p sg k :=
  ⟨netProg n.prev sg t bat, (Fintype.equivFin _).toEmbedding, on, fun ρ v _ => (netProg_rows d n.prev p sg hp t bat ρ v).1⟩
/-- Its rows vanish exactly when the calls run. -/
theorem prog_rows (ρ v) : (prog d hp t bat).Meets ρ v ↔
    let st := fun x => sg (v ((prog d hp t bat).cell x)); n.Runs p ρ (n.block p st) st :=
  (netProg_rows d n.prev p sg hp t bat ρ v).trans ⟨fun ⟨_, r⟩ => Runs.self r, fun r => ⟨_, r⟩⟩
/-- Calls that run meet the rows, and the decoder returns what their blocks spell. -/
theorem prog_meets {ρ bl st} (r : n.Runs p ρ bl st) : ∃ v, (prog d hp t bat).Meets ρ v ∧ (prog d hp t bat).dec ρ v = n.read ρ bl := by
  have e : (fun x => sg (sg.symm (st ((Fintype.equivFin n.Ca).symm ((prog d hp t bat).cell x))))) = st := funext fun x =>
    (sg.apply_symm_apply _).trans (congrArg st (Equiv.symm_apply_apply _ x))
  refine ⟨fun m => sg.symm (st ((Fintype.equivFin n.Ca).symm m)), (prog_rows d hp t bat ρ _).2 ?_, ?_⟩
  · rw [e]; exact r.self
  · rw [Laid.dec, e, r.block]
theorem prog_sizes : let g := (prog d hp t bat).g; g.bat = bat ∧ g.C = g.s ∧ g.s = Nat.card n.Ca ∧ g.nr = Nat.card n.Ca * 4 + Nat.card t.Cn :=
  ⟨rfl, rfl, Nat.card_eq_fintype_card.symm, Nat.card_eq_fintype_card.symm.trans (by simp)⟩
end Net
variable {ga : Gm → (Gk → K) → K} {Dom : Rc → Prop} {Good : Rc → Bd → Prop} (c : HL ga (blocks p) Dom Good)
  (out : Rc → Bd → Dt)
/-- A circuit on calls of its own: each block symbol is its token, and the circuit's test. -/
noncomputable def HL.net : Net B Rc Dt where
  Ca := c.Ca
  prev := c.prev
  test r s := (∀ z : c.Ca × Fin 68, s (z.1, false, z.2) = (c.ptok r z).elim (s ∘ c.ι r) id) ∧ c.P r (s ∘ c.ι r)
  read r bl := out r (c.body r (c.read r bl))
noncomputable def HL.netTest : HLin ga (c.net out).test := c.test.congr fun r _ =>
  and_congr_left' (forall_congr' fun z => Eq.congr_right (by cases c.ptok r z <;> rfl))
theorem HL.net_good {r bl st} (d : Dom r) (h : (c.net out).Runs p r bl st) : Good r (c.body r (c.read r bl)) :=
  (c.iff r _ d fun g o => c.out_eq h.1 g (by simp [spell, c.len_eq]) (fun i => funext fun a => (h.2.1 (⟨g, i⟩, a)).trans (c.ptok_eq _ _ _ _)) o).mp h.2.2
theorem HL.net_runs {r u} (d : Dom r) (h : Good r (c.body r u)) : ∃ bl st, (c.net out).Runs p r bl st ∧ c.read r bl = u := by
  obtain ⟨st, a, b⟩ := (c.eq d).2.2 h
  obtain ⟨x, y, z⟩ := (c.rows_iff r st).1 a
  exact ⟨_, st, ⟨c.chain x, fun w => (y w.1 w.2).trans (c.ptok_eq _ _ _ _).symm, z⟩, b⟩
variable {c} {Ca Sc : Type} [Fintype Ca] [Fintype Sc] {T : Tab B K Gk Gm Rc Ca Sc} {ub : Sc → Fin 2 → K} (m : T.Has ub c)
/-- A circuit on the shared calls of a table. -/
def Tab.Has.net : Net B Rc Dt where
  Ca := Ca
  prev := T.prev
  test r s := T.Ties r s ∧ T.t.Hold ga ub r s
  read r bl := out r (c.body r fun x => bl (m.pl r x).1 (m.pl r x).2)
theorem Tab.Has.net_good {r bl st} (d : Dom r) (h : (m.net out).Runs p r bl st) : Good r (c.body r fun x => bl (m.pl r x).1 (m.pl r x).2) := by
  obtain ⟨ru, t1, t2⟩ := h
  refine (c.iff r _ d (m.out ru fun z => ?_)).mp (m.rest r _ d t1 t2)
  rcases x : c.ptok r z with (y | ⟨g, o⟩) | y
  · simp only [Sum.elim_inl, Function.comp, Tab.put, m.dat _ _ _ x]; rfl
  · exact (m.hsh _ _ _ _ x).elim (fun y => (t1.lnk _ _ _ y).symm) fun y => y.1 ▸ t1.lx _ _ _ y.2
  · exact t1.cst _ _ _ (m.cst _ _ _ x)
theorem Tab.Has.net_runs (ex : m.Exact) {r u} (d : Dom r) (h : Good r (c.body r u)) :
    ∃ bl st, (m.net out).Runs p r bl st ∧ (fun x => bl (m.pl r x).1 (m.pl r x).2) = u := by
  obtain ⟨u, ru, rfl⟩ := c.run_exists r u
  obtain ⟨bl, y, f⟩ := ex r u d ((c.iff r u d ru).mpr h)
  obtain ⟨st, rs⟩ := chain_exists T.prev p T.down bl
  have e : ∀ x, bl (m.pl r x).1 (m.pl r x).2 = u (.inl x) := fun x => by
    obtain ⟨z, i⟩ := c.located r x
    rw [m.dat _ _ _ i, y, i]; rfl
  exact ⟨bl, st, ⟨rs, f _ (fun _ _ => rfl) (funext fun | .inl x => e x | .inr z => (m.out rs y _ _).trans (ru _ _).symm)⟩, funext e⟩
end
namespace Frame
variable {L : Type} [Field L] {C : Car} {sy : Byte × Byte ≃ B} {D : Std C} {R : Kit (bytes C)} {V : Side L}
/-- Empty strings and zeros: the data given where nothing is read. -/
noncomputable def blank (R : Kit (bytes C)) (w : Wire (bytes C)) : Data (fm R w) :=
  let b : (bytes C).Body := ⟨default, default, default, default, fun _ => ⟨zero 32, zero_len _⟩, default⟩
  (b, b, none, (([], 0, 0), [], []), 0, [])
variable (sy p Yy) in
/-- The kit and the ledger hash by the sponge over the block proof's permutation; the six words of the ports are read at fixed symbols. -/
structure Base (Z : Reads ((fm R D.w).heads (framed_is R D.w)) V.par) where
  hR : R.h = hB sy p
  hV : V.fill = D.fill ∧ ∀ s, V.H s = hB sy p (31, s)
  π : B →ₗ[F2] K
  lo : Low sy π
  sg : (Fin 5 × Yy → F2) ≃+ St B K (Fin 68) (Fin 4)
  k : Seal.Kp Yy
  hp : ∀ v, p (sg v) = sg (k.perm 3 v)
  nO : ℕ
  spot : Fin 6 → Fin 32 → ℕ
  ports : ∀ s : Str, s.length = 2 * nO → ∀ j o, hshB sy (six (Z.port s) j) o = rdS sy s (spot j o)
variable {Z : Reads ((fm R D.w).heads (framed_is R D.w)) V.par} (a : Base Yy p sy Z)
  {J I A1 A2 T2 E σ Q : Type} [Fintype B] [Fintype J] [Fintype I] [Fintype A1] [Fintype A2] [Fintype T2] [Fintype E]
  (M : NodeRounds.Sys F2 B K J I A1 A2 T2 E σ Q)
/-- The types of item, on the byte layouts of leaves and nodes: a head with six names, or with four when p = 0; a group alone or with its approval;
a top on shared calls, with cl ≤ 8 steps a climb. -/
inductive Cut : Type 1
  | head {id} (N : LeafFmt sy D R id) (hN : N.nO = a.nO) (r0 : R.sys.Rec)
  | low {id} (N : LeafFmt sy D R id) (hN : N.nO = a.nO) (r0 : R.sys.Rec)
  | full {id} {o : Option C.Ty} {Φ} (c : Kin (bytesB sy p D R a.hR) M (id :: o.toList) Φ)
      (fmt : ∀ j, ∃ N : LeafFmt sy D R _, c.lay j = N.lay a.hR) (pt : ℕ → (c.lay ⟨0, Nat.succ_pos _⟩).X ⊕ B)
      (hpt : ∀ r d, let s := ((c.lay ⟨0, Nat.succ_pos _⟩).port r d).1; s.length = 2 * a.nO ∧ ∀ m, rdS sy s m = (pt m).elim d _root_.id)
      (phi : ∀ l y, Φ l y → ∀ j, Z.pc (y ⟨0, Nat.succ_pos _⟩) = Z.pc (y j))
  | top {id Φ} {Ca Sc : Type} [Fintype Ca] [Fintype Sc] (c : Kin (bytesB sy p D R a.hR) M [id] Φ)
      (fmt : ∃ N : NodeFmt sy D R id, ∃ cl ≤ 8, c.lay ⟨0, one_pos⟩ = N.upto a.hR cl) {T : Tab B K _ _ _ Ca Sc} {ub} (m : T.Has ub c.all)
variable {a}
/-- Open and Tie on the symbols of a head. -/
noncomputable def headHL {id} (N : LeafFmt sy D R id) (hN : N.nO = a.nO) (r0 : R.sys.Rec) :=
  (tie a.lo a.hV (N.opens (gates M) a.hR) (fun _ j o => (N.pt (a.spot j o)).elim N.ht .inr) (fun r => (Z.stm r.hd).f)
    (fun r => Z.no r.hd (grp (S := (framed R D.w).sys) r)) (fun η => Z.port η.2.1.2.1)
    fun r d j o => (a.ports _ (hN ▸ N.by_len _ 0 2) _ _).trans ((N.pt_eq _ _).trans (by cases N.pt _ <;> rfl))).comap fun l : List _ => l.getD 0 r0
/-- The same with four names, for p = 0. -/
noncomputable def lowHL {id} (N : LeafFmt sy D R id) (hN : N.nO = a.nO) (r0 : R.sys.Rec) :=
  (tieLow a.lo a.hV (N.opens (gates M) a.hR) (fun _ j o => (N.pt (a.spot j o)).elim N.ht .inr) (fun r => (Z.stm r.hd).f)
    (fun r => Z.no r.hd (grp (S := (framed R D.w).sys) r)) (fun η => Z.port η.2.1.2.1)
    fun r d j o => (a.ports _ (hN ▸ N.by_len _ 0 2) _ _).trans ((N.pt_eq _ _).trans (by cases N.pt _ <;> rfl))).comap fun l : List _ => l.getD 0 r0
variable {M}
/-- Check, the test on a pair and Tie on the symbols of the bodies. -/
noncomputable def fullHL {id} {o : Option C.Ty} {Φ} (c : Kin (bytesB sy p D R a.hR) M (id :: o.toList) Φ) (pt : ℕ → (c.lay ⟨0, Nat.succ_pos _⟩).X ⊕ B)
    (hpt : ∀ r d, let s := ((c.lay ⟨0, Nat.succ_pos _⟩).port r d).1; s.length = 2 * a.nO ∧ ∀ m, rdS sy s m = (pt m).elim d _root_.id) :=
  tie a.lo a.hV c.all (fun _ j o => (pt (a.spot j o)).map (fun x => ⟨_, .inl (.inl x)⟩) _root_.id) (fun l => (Z.stm (l.getD 0 c.r0).hd).f)
    (fun l => Z.no (l.getD 0 c.r0).hd (grp (S := (framed R D.w).sys) (l.getD 0 c.r0))) (fun b => Z.port (b ⟨0, Nat.succ_pos _⟩).y.1)
    fun r d j o => have h := hpt (r.getD 0 c.r0) fun x => d ⟨_, .inl (.inl x)⟩
      (a.ports _ h.1 _ _).trans ((h.2 _).trans (by cases pt _ <;> rfl))
namespace Cut
/-- Calls, test and reader of a type. -/
noncomputable def net : Cut a M → Net B (List R.sys.Rec) (Data (fm R D.w))
  | head N hN r0 => (headHL M N hN r0).net fun _ η => ((blank R D.w).1, (blank R D.w).2.1, η)
  | low N hN r0 => (lowHL M N hN r0).net fun _ η => ((blank R D.w).1, (blank R D.w).2.1, η)
  | full c _ pt hpt _ => (fullHL c pt hpt).net fun _ b => (b ⟨0, Nat.succ_pos _⟩, b (Fin.last _), (blank R D.w).2.2)
  | top (m := m) .. =>
    m.net fun _ b => (b ⟨0, one_pos⟩, (blank R D.w).2)
/-- The items that a type takes. -/
def kind : Cut a M → Shown (framed R D.w).sys → Prop
  | head (id := id) .., y => ∃ r, y = .inr (.inl r) ∧ r.id = id
  | low (id := id) .., y => ∃ r, y = .inr (.inl r) ∧ r.id = id ∧ V.par.pb (Z.stm r.hd).f.l = false
  | full (id := id) (o := o) .., y => y.isLeft ∧ (recs y).map (·.id) = id :: o.toList
  | top (id := id) .., y => ∃ o, y = .inr (.inr o) ∧ o.rc.id = id
/-- The type is a top of w rounds with cl steps a climb. -/
def Climbs (w cl : ℕ) : Cut a M → Prop
  | top (id := id) (c := c) (m := _) .. => R.sys.last id + 1 = w ∧ ∃ N : NodeFmt sy D R id, c.lay ⟨0, one_pos⟩ = N.upto a.hR cl
  | head .. | low .. | full .. => False
/-- The type is a head with four names. -/
def Four : Cut a M → Prop
  | low .. => True
  | head .. | full .. | top (m := _) .. => False
/-- **(EQ) for these types**: if the calls run, the data that their blocks spell pass the item's tests. -/
theorem passes (i : Cut a M) {y bl st} (k : i.kind y) (h : i.net.Runs p (recs y) bl st) : Z.Passes (y.fill (i.net.read (recs y) bl)) := by
  rcases i with ⟨N, hN, r0⟩ | ⟨N, hN, r0⟩ | @⟨id, o, Φ, c, _, pt, hpt, phi⟩ | ⟨c, _, m⟩
  · obtain ⟨r, rfl, rfl⟩ := k
    exact (headHL M N hN r0).net_good _ (r := [r]) rfl h
  · obtain ⟨r, rfl, rfl, u⟩ := k
    exact (lowHL M N hN r0).net_good _ (r := [r]) ⟨rfl, u⟩ h
  · obtain ⟨o1, o'⟩ | _ := y
    swap; · cases k.1
    obtain ⟨⟨u, f⟩, t⟩ := (fullHL c pt hpt).net_good _ (ids c.r0 k.2) h
    refine ⟨(u ⟨0, _⟩).2, t, Option.forall_mem_map.2 ?_⟩
    rintro o' rfl
    obtain _ | o := o
    · cases k.2
    exact ⟨(u (Fin.last _)).2, phi _ _ f _⟩
  · obtain ⟨o, rfl, e⟩ := k
    exact ((m.net_good _ (ids c.r0 (l := [o.rc]) (congrArg ([·]) e)) h).1 ⟨0, one_pos⟩).2
variable (deg : ∀ j, (M.gate j).totalDegree ≤ 4) {κ : Fin 8 → K} (hκ : LinearIndependent B κ)
/-- The test of a type, as conditions with their weights; κ packs the ties of a table. -/
noncomputable def test : (i : Cut a M) → HLin (fun j v => MvPolynomial.eval v (M.gate j)) i.net.test
  | head N hN r0 => (headHL M N hN r0).netTest _
  | low N hN r0 => (lowHL M N hN r0).netTest _
  | full c _ pt hpt _ => (fullHL c pt hpt).netTest _
  | top (T := T) (ub := ub) .. => T.hlin _ ub hκ
/-- **The program of a type**, thin or stacked (bat), for the records in on. -/
noncomputable def prog (i : Cut a M) (bat : Bool) (on : List R.sys.Rec → Prop := fun _ => True) : i.net.Laid p a.sg a.k :=
  Net.prog deg a.hp (i.test hκ) bat on
theorem sound (i : Cut a M) (l : i.net.Laid p a.sg a.k) {y v} (k : i.kind y) (o : l.on (recs y)) (h : l.Meets (recs y) v) :
    Z.Passes (y.fill (l.dec (recs y) v)) :=
  (l.rows _ v o h).elim fun _ r => by rw [Net.Laid.dec, r.block]; exact i.passes k r
end Cut
variable (a M) (Bs K' Jb Bk : Type) [Field Bs] [Fintype Bs] [Algebra Bs K] [Field K'] [Fintype K'] [Algebra F2 K'] [CharP K' 2] [Fintype Jb]
/-- The block proof of a branch with these types: Types, less its decoders and its hypothesis eq. -/
structure Cells where
  (Ty Ex : Type)
  cut : Ty → Cut a M
  laid : ∀ τ, (cut τ).net.Laid p a.sg a.k
  ord : ∀ x, GroupPlan.Ord (fun τ => (laid τ).g) x
  ι : K ≃+* K'
  em : Stages K' a.k
  sb : Fin 5 × Yy ↪ Fin 200 × Fin 8
  jb : Fin 16 × Fin 8 ↪ Jb
  e : Basis Jb F2 K
  es : Jb → K
  dual : ∀ j j', Algebra.trace F2 K (es j * e j') = if j' = j then 1 else 0
  cards : Fintype.card Bs = 2 ^ 32 ∧ Fintype.card K = 2 ^ 128
  Y : {E // E ∈ Seal.ents} → Type
  [fY : ∀ E, Fintype (Y E)]
  Sg : ∀ E, (ℕ → NNReal) → BlockRowFolds.Stage K (Y E) × Seal.IStage ℕ (List Bk) K (Y E)
  built : ∀ E, Seal.Built Bs E.1.top E.1.ins (Y E) (Sg E)
  κ : ∀ E, Fin E.1.lv0.w × Fin E.1.lv0.k ↪ Y E
variable {a M Bs K' Jb Bk} (t : Cells a M Bs K' Jb Bk)
/-- Items are keyed by their records, go under a type that takes them and serves their records, are decoded from their cells, and eq is proved. -/
noncomputable def Cells.types : Types K Bs K' Yy Jb ℕ (List Bk) Z :=
  {t with It := List R.sys.Rec, pr := fun τ => (t.laid τ).g, p := a.k, key := recs, kind := fun τ y => (t.cut τ).kind y ∧ (t.laid τ).on (recs y)
          dec := fun τ => (t.laid τ).dec, eq := fun τ _ _ k h => (t.cut τ).sound (t.laid τ) k.1 k.2 h}
/-- The programs are those of the types. -/
def Cells.Named (deg : ∀ j, (M.gate j).totalDegree ≤ 4) {κ : Fin 8 → K} (hκ : LinearIndependent B κ) (bat : t.Ty → Bool) : Prop :=
  ∀ τ, t.laid τ = (t.cut τ).prog deg hκ (bat τ) (t.laid τ).on
/-- The calls of the block proof to the oracle: the rest of Closer. -/
structure Cells.Calls (G : Spec (framed R D.w).sys) where
  (Lb Wd : Type)
  tm : t.types.Sh → Tm3 Lb
  it : Function.Injective tm
  role : Sq Lb Wd Bk C.Link ↪ G.Lb
  fmt : (t.types.lists (blank R D.w)).ver.Format (Option t.types.Sh × List Wd) G.A
  grinds : ∀ x, Grinds G.μ _ (fmt.2 x) ((t.types.lists (blank R D.w)).bits x)
variable {t} {G : Spec (framed R D.w).sys} (u : t.Calls G)
noncomputable def Cells.Calls.closer : Closer Bs K K' Yy Jb Z G Bk := {u with toTypes := t.types, d0 := blank R D.w}
/-- The data that the log ts spells for the records l at place z of the run o: the table under the first root, the inputs at the sites of z,
their blocks, and the type's reader. -/
noncomputable def Cells.Calls.data (ts : u.closer.seals.V.Tab) (o : (t.types.lists (blank R D.w)).O) (roots : List u.closer.seals.V.Lab)
    (z : Fin o.1.1.1.length × ℕ) (l : List R.sys.Rec) : Data (fm R D.w) := let τ := o.1.1.1[z.1].1
  (t.cut τ).net.read l ((t.cut τ).net.block p fun x => a.sg (a.k.In 3 ((t.types.lists (blank R D.w)).table o (roots.map (u.closer.seals.V.desc ts))
    (GroupPlan.site _ (t.ord _) z.1 z.2 ((t.laid τ).cell x)))))
/-- **What the reader returns** for an item on an accepted block proof: it stands at a place z of the proof's list, under a type that takes it,
and its data are those that the log spells there. -/
theorem Cells.Calls.read_cells {ts e} (h : u.closer.seals.V9 ts e.bare) : ∃ o roots, u.closer.seals.V.Holds _ u.fmt ts o roots ∧
    ∃ z, t.types.At o.1 e.bare z ∧ u.closer.seals.read ts e = e.bare.fill (u.data ts o roots z (recs e.bare)) :=
  ⟨_, _, h.choose_spec.1, _, h.choose_spec.2.2.choose_spec, (dif_pos h).trans (congrArg _ ((dif_pos h.choose_spec.2.2).trans rfl))⟩
/-- The log holds an accepted block proof with an item whose data, as the log spells them, fail its tests. -/
def Cells.Calls.Misreads (ts : u.closer.seals.V.Tab) : Prop := ∃ o roots y z, u.closer.seals.V.Holds _ u.fmt ts o roots ∧ o.2.1 ∧
  t.types.At o.1 y z ∧ ¬ Z.Passes (y.fill (u.data ts o roots z (recs y)))
/-- **Theorem S4.3(a) for these types.** A is any program with at most T calls; em places the calls of G' among them, and the other calls are
answered by any laws. -/
theorem Cells.Calls.reader (lab : 2 ^ 256 ≤ Fintype.card C.Link) {W O : Type} (μ : W → Law G.A) (em : u.closer.seals.V.W ↪ W)
    (law : ∀ w, μ (em w) = G.μ) (A : Wp W G.A O) {c T m} (costs : A.Costs c T m) :
    A.val μ (fun tr _ => ind (u.Misreads (tr ∘ em))) (fun _ => none) ≤
      A.val μ (fun tr _ => u.closer.seals.V.asked (tr ∘ em)) (fun _ => none) / 2 ^ 133 + 2 * (T + 1) ^ 2 / 2 ^ 256 := by
  have lk : (2 : ℝ) ^ 256 ≤ Fintype.card u.closer.seals.V.Lab := by exact_mod_cast lab
  have h := Wires.log_bound (V := u.closer.seals.V) μ em law (by positivity)
    ((t.types.lists (blank R D.w)).rows_safe _ u.fmt u.grinds (good := fun o => o.1.2.1 →
      ((t.types.lists (blank R D.w)).T o.1.1).Rows ((t.types.lists (blank R D.w)).table o.1 o.2)) fun _ _ => _root_.id) A costs
  refine (A.val_le_val μ (fun tr _ => ind_mono ?_) _).trans (h.trans (add_le_add (le_of_eq (by ring)) (by gcongr)))
  rintro ⟨o, rs, y, z, ho, acc, at', n⟩
  exact ⟨o, rs, ho, fun r => n (t.types.eq _ y (fun m => a.k.In 3 ((t.types.lists (blank R D.w)).table o (rs.map (u.closer.seals.V.desc (tr ∘ em)))
    (GroupPlan.site _ (t.ord _) z.1 z.2 m))) at'.2.1 (at'.2.2 ▸ (GroupPlan.plan_rows _ _ _ _ _ _ _).1 (r acc) _ _ at'.1))⟩
end Frame
end LoggedLedger
