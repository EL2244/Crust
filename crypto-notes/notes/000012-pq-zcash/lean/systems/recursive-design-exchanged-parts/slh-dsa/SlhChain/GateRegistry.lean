import RecursiveGate.Ends
import SlhRegistry.WideBlocks
/-! The SLH-DSA registry under the gate test: the named tables give SlhRegistry.Tree and the relation of the region. z.b 0 = the region's words. -/
set_option linter.deprecated false
set_option synthInstance.maxSize 2048
namespace RecursiveGate
instance : DecidableEq TowerField.Lc := inferInstanceAs (DecidableEq (List (ℕ × TowerField.T)))
open CompiledCircuits SlhRegistry LedgerRules.BackendDecider LedgerRules.RecursiveRows RecursiveGate.RootCheck List
theorem mv_back {d v} {r : RowChecker.Row} (h : (RegionReader.mv d r).Holds (RegionReader.nar d v)) : r.Holds v := by
  replace h := (RowChecker.holds_norm ..).1 h; unfold RowChecker.Row.Holds at h ⊢; rw [RegionReader.lcv_mv] at h; rw [← h]; generalize r.ps = p; induction p with | nil => rfl | cons _ _ i => simp only [List.map, TowerField.dotv, RegionReader.lcv_mv, i]
variable [S : SlhRegistry.Shp] (c : CompiledCircuits.Cfg) (z : SlhRegistry.Fs) (ct : ℕ → CarryBlocks.Ct) (a : ℕ → RecursiveVerifier.NodeText.S → _root_.GenericNodeText.AdC) (key : LedgerRules.ChainCircuits.W4)
/-- the region follows the circuit file of sl -/
def regS : Array Sp := (ids.map (sp fun i => if i = 14 then z.b i ++ z.b 0 else z.b i)).toArray
def gtS : Gt := ⟨key, z.k, regS z, kids, { fxH c with lo := rk, hi := rk, dom := fun i => (shape i)[6]! / 2 ^ 32, tp := fun i => (shape i)[3]! % 2 = 1 }, z.d.xb, ct, fun i => pc (z.d.f i), a⟩
def fitS : Bool := let d := z.b 0; (ids.all fun i => decide ((shape i)[8]! = 7) = SlhRegistry.wide i ∧ capE (shape i) - zbE (shape i) = cap i ∧ ((sp z.b i).ib = 0 ↔ i = 14)) &&
  (rx (z.b 14 ++ d) = d ∧ RegionReader.b0 d = 1 ∧ RegionReader.b1 d = 511 ∧ (pc (z.d.f 14)).length = 4 ∧ tableC (z.b 14 ++ d) = tableC (z.b 14) ∧ RegionReader.s d = 9 ∧ (glueC (z.b 14 ++ d)).mul = (glueC (z.b 14)).mul ∧ (glueC (z.b 14 ++ d)).lin = (glueC (z.b 14)).lin ∧ (glueC (z.b 14 ++ d)).dot = (glueC (z.b 14)).dot)
/-- sl as the recursive node's tests read it -/
def rdS (x : ℕ × Asg) : ℕ × Asg := (x.1, if x.1 = 14 then rdM fun y => x.2 (y + 2 ^ 28) else x.2)
/-- Tree less its head; G holds the calls of each file of pay's size -/
def TrS (G : CompiledCircuits.Cfg.Lg) (l : List (ℕ × Asg)) : Prop := (∀ x ∈ l, (x.1 ∈ ids ∧ RowsS z.b z.d.xb x.1 x.2) ∧ (x.1 ≠ 14 → cap x.1 = cap 5 → Logs G x.2)) ∧ FrameRows.Links (l.map (ob c z.b z.d.f true))
variable {c z ct a key}
theorem TrS.tree {G v L} (h : TrS c z G ((65, v) :: L)) : Tree c z ((65, v) :: L) G (Leaf.d4 v 169) := ⟨fun x m => (h.1 x m).imp_right fun u j => u (by omega) (by rcases j with j | j <;> rw [j]; exact S.ok.2.1), h.2, _, .head _, rfl⟩
omit S in
theorem rx_add {d x} (h : (RecursiveVerifier.Sx.s x).rg = false) (r : (RecursiveVerifier.Sx.s (addR d x)).rg = true) : (RecursiveVerifier.Sx.s (addR d x)).rx = d := by
  unfold addR at r ⊢; split at r; exact nomatch r.symm.trans h
  rw [if_neg ‹_›]; cases x; exacts [rfl, nomatch r.symm.trans h]
theorem fit_sp (f : fitS z = true) : (∀ i ∈ ids, decide ((shape i)[8]! = 7) = SlhRegistry.wide i ∧ capE (shape i) - zbE (shape i) = cap i ∧ ((sp z.b i).ib = 0 ↔ i = 14)) ∧
    rx (z.b 14 ++ z.b 0) = z.b 0 ∧ RegionReader.b0 (z.b 0) = 1 ∧ RegionReader.b1 (z.b 0) = 511 ∧ (pc (z.d.f 14)).length = 4 ∧ tableC (z.b 14 ++ z.b 0) = tableC (z.b 14) ∧ RegionReader.s (z.b 0) = 9 ∧ (glueC (z.b 14 ++ z.b 0)).mul = (glueC (z.b 14)).mul ∧ (glueC (z.b 14 ++ z.b 0)).lin = (glueC (z.b 14)).lin ∧ (glueC (z.b 14 ++ z.b 0)).dot = (glueC (z.b 14)).dot := by simpa only [fitS, Bool.and_eq_true, all_eq_true, decide_eq_true_eq] using f
attribute [local irreducible] rx shOf addR Gt.ok fitS files spec Rg.rg RecursiveVerifier.Shp.rg in
theorem rowS (f : fitS z = true) (t : (gtS c z ct a key).ok = true) {i} (u : i ∈ ids) : let g := gtS c z ct a key
    (g.wd i = SlhRegistry.wide i ∧ g.cap i = cap i ∧ g.R.C i = if i = 14 then z.b i ++ z.b 0 else z.b i) ∧ (g.R.rg i = true ↔ i = 14) ∧ (i = 14 → (g.R.s i).rx = z.b 0) := by
  intro g; have o := okR_b (Gt.sp t).1; have u' : sp _ i ∈ g.S := mem_toArray.2 (mem_map_of_mem u); have e : spec g.S i = _ := spec_mem (regOk_sp (okB_sp o).1).2.2.2 u'; have q := (fit_sp f).1 i u
  have r : g.R.rg i = true ↔ i = 14 := (okR_rg (Gt.sp t).1 u').trans q.2.2
  refine ⟨⟨by rw [Gt.wd, e]; exact q.1, by rw [Gt.cap, e]; exact q.2.1, (okB_id o u').1.1⟩, r, fun j => ?_⟩
  replace r := r.2 j; have v : g.R.sh i = addR (z.b 0) (shOf (shape i)) := (okB_id o u').1.2.1.trans (congrArg (addR · _) ((congrArg rx (if_pos j)).trans (j ▸ (fit_sp f).2.1)))
  unfold Rg.rg at r; rw [Rg.s, v] at r ⊢; exact rx_add (shOf_rg _) r
omit S in
theorem nar_up (d v) : (fun y => RegionReader.nar d v (y + 2 ^ 28)) = v := funext fun y => (if_pos (Nat.le_add_left ..)).trans (by rw [Nat.add_sub_cancel])
theorem nar_lo (f : fitS z = true) (v) {y} (p : y < 2 ^ 22) (q : ¬ SlhRegistry.reg (y / 256) = true) : RegionReader.nar (z.b 0) v y = v y :=
  (if_neg (by omega)).trans (if_neg (by simp only [SlhRegistry.reg, RegionReader.inC, (fit_sp f).2.2.1, (fit_sp f).2.2.2.1, (fit_sp f).2.2.2.2.2.2.1, decide_eq_true_eq, Bool.and_eq_true] at q ⊢; omega))
attribute [local irreducible] tableC glueC RegionReader.Holds RegionReader.nar Leaf.BK in
theorem rowsSl (f : fitS z = true) {v} : let d := z.b 0; let w := RegionReader.nar d v; w 168 = 1#64 → (∀ j < cap 14, Leaf.BK Leaf.RealLg (RowChecker.blk w j)) → (∀ r ∈ tableC (z.b 14), (RegionReader.mv d r).Holds w) → (glueC (z.b 14 ++ d)).Sat v → RegionReader.HoldsC d v → RowsS z.b z.d.xb 14 (rdM v) := fun a b r g x => by
  have h := S.ok.2.2.2.2.2.2.1; obtain ⟨s9, g1, g2, g3⟩ := (fit_sp f).2.2.2.2.2.2; have e : up (rdM v) = v := funext fun y => by rw [up, rdM, if_pos (by omega), Nat.add_sub_cancel]
  unfold TowerField.Glue.Sat at g; rw [g1, g2, g3] at g
  refine (if_pos rfl).mpr ⟨⟨(nar_lo f v (y := 168) (by omega) (by decide)).symm.trans a, fun j p => bk_lo (b (if SlhRegistry.reg j then 511 else j) (by split <;> omega)) fun x y => ?_, fun _ p => by obtain ⟨q, u, rfl⟩ := Array.mem_map.1 p; exact mv_holds (mv_back (r q u))⟩,
    e.symm ▸ ⟨(nar_lo f v (y := 168) (by omega) (by decide)).symm.trans a, g, fun q l => by have := x q (by omega); rw [s9] at this; simpa only [Nat.add_comm] using this⟩, fun y l => by rw [e, rdM, if_neg (by omega), show (256 * 1023 + y) / 256 = 1023 by omega]; rfl⟩
  unfold RowChecker.blk rdM; rw [if_neg (by omega), show (256 * j + x) / 256 = j by omega, show (256 * j + x) % 256 = x by omega]
  split <;> refine (nar_lo f _ (by omega) ?_).symm; exacts [by rw [show (256 * 511 + x) / 256 = 511 by omega]; nofun, by rwa [show (256 * j + x) / 256 = j by omega]]
theorem lkS (e : (pc (z.d.f 14)).length = 4) {T : Rd} (h : T.F = fun i => pc (z.d.f i)) : ∀ {l}, (∀ x ∈ l, ∀ j < 256, (rdS x).2 j = x.2 j) → T.Lk l → FrameRows.Links ((l.map rdS).map (ob c z.b z.d.f true))
  | [], _, _ => trivial
  | (i, w) :: l, p, k => ⟨fun _ s m => by
    by_cases q : i = 14; subst q; exact nomatch (congrArg (fun u => s ∈ FrameRows.ten u) (drop_of_length_le (by rw [length_map]; exact e.le))).mp m
    rw [show rdS (i, w) = (i, w) from congrArg _ (if_neg q)] at m; obtain ⟨x, u, e⟩ := k.1 s (by rw [h]; exact m)
    exact ⟨_, mem_map_of_mem (mem_map_of_mem u), by simp (disch := omega) only [SlhRegistry.ob, Leaf.d4, p x (.tail _ u)]; exact e⟩, lkS e h (fun x m => p x (.tail _ m)) k.2⟩
attribute [local irreducible] tableC glueC RegionReader.HoldsC RegionReader.nar Gt.ok fitS Rg.rg Rg.s Gt.wd Gt.cap Leaf.BK Logs Rg.Acc Rg.Named rdM in
theorem endS (f : fitS z = true) (t : (gtS c z ct a key).ok = true) {G B X Ex b l} : let g := gtS c z ct a key; b.1 ≠ 14 → (∀ i w, g.cap i = cap 5 → Ex i w → Logs G w) → (g.rd Ex).Lk l → (∀ y ∈ l, g.R.In (g.rd Ex) B X b y) → TrS c z G (l.map rdS) := by
  intro g n lg k y; have s := @rowS _ c z ct a key f t; have I : g.R.ids = ids := rfl; have F : (g.rd Ex).F = fun i => pc (z.d.f i) := rfl; have xb : g.xb = z.d.xb := rfl; dsimp only at s; change ∀ {i}, _ → (g.wd i = _ ∧ g.cap i = _ ∧ g.R.C i = _) ∧ (g.R.rg i = _ ↔ _) ∧ (_ → (g.R.s i).rx = _) at s; clear_value g
  have nv : ∀ w, (14, w) ∈ l → ∃ v, w = RegionReader.nar (z.b 0) v := fun w m => by
    obtain e | ⟨_, -, u, -, e, -⟩ := (y _ m).1.cases_tail; exact (n (e ▸ rfl)).elim
    obtain ⟨j, rfl⟩ := Prod.mk.inj e; obtain ⟨p, q, r⟩ := @s 14 (by decide); rw [← j]; exact ⟨_, (if_neg (by rw [p.1]; nofun)).trans ((if_pos (q.2 rfl)).trans (by rw [r rfl]))⟩
  refine ⟨forall_mem_map.2 fun ⟨i, w⟩ m => ?_, lkS (fit_sp f).2.2.2.2.1 F (fun ⟨i, w⟩ m j p => ?_) k⟩ <;> unfold rdS <;> dsimp only
  · obtain ⟨-, u, r, -, x⟩ := y _ m; rw [I] at u; obtain ⟨⟨p1, p2, p3⟩, q, v⟩ := s u; replace r : g.Rows i w := r; unfold Gt.Rows at r; rw [p1, p2, p3, xb] at r
    by_cases j : i = 14; swap
    · rw [if_neg j, if_neg (mt q.1 j)] at r; rw [if_neg j]; exact ⟨⟨u, (if_neg j).mpr r⟩, fun _ h => lg _ _ (p2.trans h) x.ex⟩
    subst j; obtain ⟨w, rfl⟩ := nv w m; rw [if_neg nofun, if_pos (q.2 rfl), if_pos rfl, (fit_sp f).2.2.2.2.2.1, v rfl, nar_up] at r; rw [if_pos rfl, nar_up]
    exact ⟨⟨u, rowsSl f r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2⟩, fun j => (j rfl).elim⟩
  split; swap; rfl
  subst i; obtain ⟨v, rfl⟩ := nv w m; have : j / 256 = 0 := by omega
  rw [nar_up, nar_lo f _ (by omega) (by rw [this]; nofun), rdM, if_neg (by omega), this]; rfl
/-- the SLH-DSA registry in the recursive node: Tree at the node's digest; G = the children's view of the calls Cs -/
theorem treeS {r o P p e j B Cs G} (u : fitS z = true) (t : (gtS c z ct a key).ok = true) (s : Same Cs G) : let g := gtS c z ct a key; let n := g.nm r o P p e; let Ex := g.Blocks Cs
    r.top = 65 → topB key g.S r 65 j = true → nodeR o P r true e g.Vf p = true → g.Loc Ex B n.2 n.1 → ∃ l, (Tree c z (l.map rdS) G (digest o r true (anc o p) (opens o P p) e) ∧ TrS c z G (l.map rdS)) ∧ g.Lists Ex B n.1 l := by
  intro g n Ex q f k h; obtain ⟨i, b, l, w⟩ := Gt.nodeK t (q ▸ f) k h; obtain ⟨v, X, L, rfl, x, y, m⟩ := id w
  have y := endS (G := G) u t (by rw [i, q]; nofun) (fun _ _ e b => s.logs (e ▸ b)) y fun _ u => (m _ u).1
  refine ⟨_, ⟨?_, y⟩, w⟩; rw [i, q] at y ⊢; rw [← b, ← x.2.1.d]; exact y.tree
#print axioms endS
#print axioms treeS
end RecursiveGate
