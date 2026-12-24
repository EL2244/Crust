import Proof.GivenTables
import Validator.StepUnits
/-! For the recursive design without upgrades: if all listed messages lie in a set G with no collision and no zero hash, the chain has its witnesses. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.Cfg
attribute [-instance] CompiledCircuits.DerivationTables.shpBuilt
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits.FrameRows CompiledCircuits.DerivationTables
variable {c : Cfg} (h : ∀ _ : ℕ, c.next c = true)
abbrev dR (R : ℕ) : DialOk c.P fun _ => { c.dial with R := R } := ⟨(dials (cs := fun _ => c) h).base, (dials (cs := fun _ => c) h).each⟩
abbrev FR (R : ℕ) := famQ c.nt c.chid c.chid QuadByteHash.p12 c.d (dR h R)
def early (n : ℕ) : Ub W4 → Bool | .inl (_, .inr (_, .v _ w)) => w.e.toNat ≤ n | _ => true
theorem lift_unit {us l} (m : l ∈ lifts us) : liftC (I1 h).o [l] ⊆ us.flatMap (unitG h) := fun a v => by
  obtain ⟨s, u, m⟩ := mem_flatMap.1 m; refine mem_flatMap.2 ⟨s, u, ?_⟩
  cases s; cases m; cases m; exact fm _ (cons_subset.2 ⟨mem_append_left _ m, nil_subset _⟩) v
theorem rowsN_mono {o d m f a b} (l : a ≤ b) : rowsN o d m f a ⊆ rowsN o d m f b := append_subset_append_left' (append_subset_append_left' (fm _ (range_subset.2 l)))
where append_subset_append_left' {α} {x y z : List α} (s : y ⊆ z) : x ++ y ⊆ x ++ z := append_subset.2 ⟨subset_append_left .., subset_append_of_subset_right _ s⟩
variable [S : Shp] {z : Fs} {key : W4} {sv : AdQ} {ch : List (Blk W4 × List (Mt W4))} {Q : List (ℕ × Pack W4 × LedgerRules.Bytes)} {g : Rgy} {X : ℕ × Pack W4 × LedgerRules.Bytes → List (ℕ × Asg)} {tb : ℕ → Asg → ℕ → ℕ → UInt64} {ts : Asg → ℕ → ℕ → UInt64}
  {G : LedgerRules.Safe.Call W4 → Prop} {V : W4 × W4 → Prop} {B : Cs W4}
set_option maxHeartbeats 800000 in
open Classical in
attribute [local irreducible] LostP LostC FrameRows.GoodFrame Files TwoLoose kA LedgerRules.RecursiveRows.RecursiveSoundness.Tied recOk Given Ver sgs Links digest hdr rt cE checkSv Chains CachedHistory.Kid WitClean rowsN calC calP DerivationTables.stp nodeR Owed tabSv ChildRows.Tab.calls in
theorem floor (t : recOk c z key = true) (k : svOk c z sv = true) (rr : 2 ^ c.d ≤ c.r ∧ c.C ≤ c.m ∧ c.room ≤ wideQuad c.P false c.dQuad) (gn : 16 < g.n ∧ g.ka = kA) {Ln s Vf} : let I := I1 h; let o := I.o; let P := c.P
    let vs := viewsM o P (ch.map (mb o)); let f := setOf P false vs; let n := P.x vs.length
    NodeO o P (H0 fun _ => c) (schC fun _ => c) Ln ch s → LedgerRules.Safe.Fresh ch → (∀ b ∈ bodies (ch.map (·.1)), b.x.toNat ≤ P.x ch.length + 1) → (∀ l r, l :: r <:+ ch → ∀ p ∈ l.1, ∃ e, (r.length, p, e) ∈ Q) →
    (∀ q ∈ Q, ((∃ l r, l :: r <:+ ch ∧ q.1 = r.length ∧ q.2.1 ∈ l.1) ∧ nodeR o P g true q.2.2.tail Vf q.2.1 = true) ∧ let a := anc o q.2.1; let w := opens o P q.2.1
      Given c z (next_el (cs := fun _ => c) h 0).2.1 tb (X q) (digest o g true a w q.2.2.tail) ∧ ¬ LostC c z (X q) ∧ ¬ LostP c.nt c.chid (g.n, hdr o g true a w q.2.2.tail) (DerivationTables.pool c z I (X q)) ∧ ∀ x ∈ X q, (∀ σ ∈ sgs c z.d x.1 x.2, ∀ u, c.Ver σ u → V u) ∧
      (x.1 = 3 → Chains I.x.o ((hR true).port (val I.x.o) (wit (z.e.fi 3).2 decW x.2)) (c.tabSv (ts x.2)) ∧ ∀ a ∈ (c.tabSv (ts x.2)).calls I.x.o, G a) ∧
      ∀ a ∈ (DerivationTables.stp c z I x).flatMap (stM h) ++ if x.1 < 5 ∨ x.1 = 10 then calC c z.e I (tb x.1 x.2) x.1 x.2 else calP c z.d o (tb x.1 x.2) x.1 x.2, G a) →
    (∀ a ∈ ((range 8).map fun j => ca (emp o j) (emp o j)) ++ clear1 (F1 h) ch ++ (filesCQuad o false f n ++ rowsN o c.dQuad c.m f (n + 1)) ++ Q.flatMap fun q => (evH o P q.2.1 [] []).own o P 4094 q.2.1, G a) →
    (∀ D, (∀ a ∈ D, domD a ∧ G a) → NC o.H (zero o) D ∧ NC I.x.o.H (zero o) (rt I.x.o (cE c 9) D)) → Tg B → (∀ a ∈ B, G a) → ∃ R D D2, B ⊆ D ∧ WitClean (FR h R) (CompiledCircuits.SgT o P ch D fun _ => SgQ o c.d 1 V D) ch D D2 := by
  intro I o P vs f n nd fr ep al e cl nc tg gb
  have el := (next_el (cs := fun _ => c) h 0).2.2; have p : upP c.P c.dial.par = c.P := el.1; have dk := dials (cs := fun _ => c) h
  obtain ⟨-, e2, e3, -⟩ := of_decide_eq_true (Bool.and_eq_true_iff.1 k).2
  simp only [forall_mem_append] at cl; obtain ⟨⟨⟨c1, c2⟩, c3, c4⟩, c5⟩ := cl
  let as := (archS o P (H0 fun _ => c) (F1 h).sch (ch.map (mb o))).ancs; let sp := fun y => (DerivationTables.pool c z I (X y)).flatMap (·.2.2); let sg := fun (_ : ℕ) a u => decide (V (a, u))
  let Ds := Q.flatMap fun y => ((X y).filter (·.1 = 3)).flatMap fun x => rt I.x.o ChildRows.KA0 ((c.tabSv (ts x.2)).calls I.x.o)
  let D := ((range (3 + 5)).map fun j => ca (emp o j) (emp o j)) ++ (ancsC o P as ++ filesCQuad o false f n) ++ (Q.flatMap (fun y => (evH o P y.2.1 (sp y) []).own o P 4094 y.2.1 ++ (sp y).flatMap (·.calls o c.d 1)) ++ (Q.flatMap (fun y => cal c z I tb (X y)) ++ Ds))
  have gd := fun y u => goodG t (e y u).2.1
  have st : ∀ y ∈ Q, ∀ s ∈ sp y, (∀ a ∈ s.calls o c.d 1, G a) ∧ ∀ a ∈ s.base.flatMap (unitG h), G a := fun y u s v => by
    obtain ⟨_, m, v⟩ := mem_flatMap.1 v; obtain ⟨x, j, rfl⟩ := mem_map.1 m; have := forall_mem_flatMap.1 (forall_mem_append.1 ((e y u).2.2.2.2 x (mem_filter.1 j).1).2.2).1 s v
    simp only [stM, StStep.calls, forall_mem_append, forall_mem_flatMap] at this ⊢; exact ⟨⟨this.1, fun b i => (this.2 b i).1⟩, fun b i => (this.2 b i).2⟩
  have un : ∀ y ∈ Q, ∀ a ∈ ((sp y).flatMap (·.base)).flatMap (unitG h), G a := fun y u a v => by rw [flatMap_assoc] at v; obtain ⟨s, i, v⟩ := mem_flatMap.1 v; exact (st y u s i).2 a v
  have gD : ∀ a ∈ D, G a := forall_mem_append.2 ⟨forall_mem_append.2 ⟨c1, forall_mem_append.2 ⟨fun a v => c2 a (mem_append_left _ (mem_append_left _ (mem_append_left _ (mem_append_left _ v)))), c3⟩⟩,
    forall_mem_append.2 ⟨forall_mem_flatMap.2 fun y u => forall_mem_append.2 ⟨forall_mem_flatMap.1 c5 y u, forall_mem_flatMap.2 fun s v => (st y u s v).1⟩, forall_mem_append.2 ⟨forall_mem_flatMap.2 fun y u => forall_mem_append.2
      ⟨fun a v => have ⟨_, i, v⟩ := mem_flatMap.1 v; un y u a (lift_unit h i (mem_append_left _ v)), forall_mem_flatMap.2 fun x m => (forall_mem_append.1 ((e y u).2.2.2.2 x m).2.2).2⟩,
      forall_mem_flatMap.2 fun y u => forall_mem_flatMap.2 fun x m a v => (((e y u).2.2.2.2 x (mem_filter.1 m).1).2.1 (of_decide_eq_true (mem_filter.1 m).2)).2 a (rt_sub v)⟩⟩⟩
  obtain ⟨n1, n2⟩ := nc D fun a v => ⟨dom_all (k := dk) (a := c.d) nd (forall_mem_append.2 ⟨forall_mem_flatMap.2 fun y u a v => ((gd y u).1.1 a v).elim (fun _ => .inl (by omega)) fun w => (w a (.head _)).imp_left (by omega),
    forall_mem_flatMap.2 fun _ _ => forall_mem_flatMap.2 fun x _ a v => (svL_wf _ _ a v).imp_left fun ⟨_, _, _, q⟩ => q ▸ ⟨.inr (by decide : 68 < 1044), (by decide : 1044 < 2 ^ 64)⟩⟩) a v, gD a v⟩
  have nx := node_ctx (k := dk) (a := c.d) nd 0; dsimp only at nx; rw [p] at nx
  have cx : Ctx o P c.dQuad c.m 5 D vs as := ⟨dk.base.1, nx.1, fun _ u => mem_append_left _ (mem_append_right _ (mem_append_left _ u)), fun _ u => mem_append_left _ (mem_append_right _ (mem_append_right _ u)),
    fun j u => mem_append_left _ (mem_append_left _ (mem_map_of_mem (mem_range.2 u))), fitD (k := dk) (a := c.d) nd fun _ => rr.2.2, rr.2.1, dk.base.2⟩
  obtain ⟨R, hx⟩ := heldX (P := P) (v0 := fun _ => c.dial) (a := c.d) (sg := sg) (dp := 5) (D := D) (vs := vs) (as := as) (Q := Q) (fun y => (sp y).flatMap (·.base)) (fun _ => n1) fun x u => by
    dsimp only; rw [p]; obtain ⟨⟨⟨l, r, s2, -, s3⟩, s1⟩, -, nl, np, w⟩ := e x u
    exact ⟨cx, fun b p => nx.2 l r s2 b (mem_flatten.2 ⟨_, s3, p⟩), owed_of (cv := I.cv) (re := I.real) (lk := fun _ _ => false) (rr := fun _ _ => false) dk.base.1 (Nat.lt_two_pow_self.trans_le ((rr.1.trans el.2.2.2.2.2.1.le).trans (by decide))) ⟨rr.1, (dk.each 0).2⟩ gn.1 gn.2 tied s1 n1
      (gn.2 ▸ ((gd x u).2 D vs as _ _ _ n1 n2 (fun _ v => mem_append_right _ (mem_append_right _ (mem_append_left _ (mem_flatMap.2 ⟨x, u, v⟩)))) cx (fun y v => by
        rw [Svc, e2, e3]; exact kid_rt ((w _ v).2.1 rfl).1 fun _ q => mem_append_right _ (mem_append_right _ (mem_append_right _ (mem_flatMap.2 ⟨x, u, mem_flatMap.2 ⟨_, mem_filter.2 ⟨v, rfl⟩, q⟩⟩))))
        fun y a v i j q => decide_eq_true ((w y a).1 v i j q)).resolve_left nl) (fun _ n => mem_append_right _ (mem_append_left _ (mem_flatMap.2 ⟨x, u, n⟩))) np⟩
  obtain ⟨Y, y, bk⟩ := hx R le_rfl (fun _ => R) (dR h R) fun _ _ => rfl
  have nR := node_R (k := dk) (a := c.d) nd R; let Z := Y.filter (early (n + 1)); have zs := fun u (m : u ∈ Z) => y u (mem_filter.1 m).1
  have tY : LedgerRules.Safe.AllTrue (FR h R) (fun _ => True) Z := fun t y m x i => ((zs _ m).1 t y (.head _) x i).imp fun _ z => ⟨z.1, fun _ _ => trivial⟩
  have kz : ∀ v ∈ Z, (∀ a ∈ cl1 c.d (FR h R) v, G a) ∧ ∀ a ∈ cl2 (FR h R) v, G a := fun v m => by
    obtain ⟨q, j, ⟨z, i, rfl⟩ | ⟨z, w, rs, ⟨i, g⟩, rfl⟩ | ⟨z, w, hd, rs, i, g1, g2, rfl⟩⟩ := (zs v m).2
    · exact ⟨fun a v => un q j a (lift_unit h i v), nofun⟩
    · exact ⟨forall_mem_flatMap.1 (un q j) _ i, fun a v => c4 a (rowsN_mono (of_decide_eq_true (mem_filter.1 m).2) (build_sub g v))⟩
    · exact ⟨forall_mem_append.2 ⟨(forall_mem_append.1 (forall_mem_flatMap.1 (un q j) _ i)).1, forall_mem_append.2 ⟨forall_mem_cons.2 ⟨gD _ g2, fun a v => gD a (g1 v)⟩, nofun⟩⟩, nofun⟩
  have w : ∀ l, archS o P (Dial.h { c.dial with R := R } P) (FR h R).sch l = archS o P (H0 fun _ => c) (F1 h).sch l := (arch_re (o := o) (P := P) (Hs := H0 fun _ => c) (G := Dial.h { c.dial with R := R } P) (c := (F1 h).sch) (c' := (FR h R).sch) (fun _ => rfl) :)
  have v : clear1 (FR h R) ch = clear1 (F1 h) ch := by unfold clear1 clear; erw [w]; rfl
  have ct : ∀ {a : LedgerRules.Safe.Call W4}, ledgerTag a.1 → domD a := fun u => .inl (by unfold ledgerTag at u; omega)
  refine ⟨R, _, _, fun _ q => mem_append_left _ (mem_append_right _ q), (((node_end_two_lists (F := FR h R) (X := Z) dk.base.1 (opsQuad_num _ _ _ _) B (cl1 c.d (FR h R)) (cl2 (FR h R)) nR fun ne => ⟨fr, fun l t e b my w mw => ?_⟩).of_nc
    (nc _ (forall_mem_append.2 ⟨fun a v => ⟨.inr (filesQuad _ nR a v), have ⟨_, _, v⟩ := mem_flatMap.1 (mem_eraseDups.1 v); c3 a v⟩, forall_mem_flatMap.2 fun x m a v => ⟨.inr (rowsWf _ tY x m a v), (kz x m).2 a v⟩⟩)).1).of_nc
    (nc _ (forall_mem_append.2 ⟨forall_mem_append.2 ⟨fun a u => ⟨ct (clear_tg (fun _ _ => Tg_nil) _ a u), c2 a (v ▸ u)⟩, fun a u => ⟨ct (tg a u), gb a u⟩⟩, forall_mem_flatMap.2 fun x m a v => ⟨ct (tgCl _ x a v), (kz x m).1 a v⟩⟩)).1)⟩
  obtain ⟨p', j, m'⟩ := mem_flatten.1 my; obtain ⟨_, j⟩ := al l t e p' j
  refine blkY (sg := sg) (V := fun _ => V) (dR h R) ne (fun x m => (zs x m).1) (fun _ => of_decide_eq_true) (subset_append_right ..) (subset_append_right ..) e my mw ?_
  obtain ⟨u, x, m, i, r⟩ := bk _ j w (mem_flatMap.2 ⟨b, m', mw⟩)
  refine ⟨u, x, mem_filter.2 ⟨m, ?_⟩, i, r.imp_right fun ⟨x, b, ls, p, q, r, u⟩ => ⟨x, b, ls, p, q, r, fun l i => mem_filter.2 ⟨u l i, rfl⟩⟩⟩
  obtain ⟨a, ⟨_, _⟩, -, ⟨_, -, ⟨⟩⟩ | ⟨x', w', rs, -, ⟨⟩⟩ | ⟨_, _, _, _, -, -, -, ⟨⟩⟩⟩ := y _ m; swap; rfl
  cases mem_singleton.1 i; obtain ⟨_, a, -⟩ := a _ _ (.head _) _ (.head _)
  simp only [LedgerRules.ChainCircuits.R, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Bool.and_eq_true] at a
  obtain ⟨_, -, ⟨-, a⟩, -⟩ := a; have a : w'.e = x'.x := (V_ok ((FR h R).ok _).on a).2.xe
  have : x'.x = b.1.x := by
    obtain ⟨_, -, u⟩ := mem_flatMap.1 mw
    simp only [((FR h R).ok t.length).on, Bool.false_eq_true, ite_false, cons_append, nil_append, mem_cons, not_mem_nil, or_false] at u
    obtain rfl | rfl := u <;> obtain ⟨⟨⟩⟩ | ⟨_, _, _, ⟨⟩, ⟨⟩, -⟩ := r <;> rfl
  exact decide_eq_true (by rw [a, this, show n = P.x ch.length by simp [n, vs, viewsM]]; exact ep _ (mem_flatMap.2 ⟨_, mem_reverse.2 (mem_map_of_mem (e.subset (.head _))), mem_map_of_mem my⟩))
end CompiledCircuits.Cfg
