import SeedRecovery.SpendableBalance
/-! Several versions: readers keep each, devices press any. The main theorems again, with versions. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Safe.SeedWalletLaws
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet LedgerRules.ChainCircuits.SeedWallet.Ver List
variable {W β γ : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (Xs : List (Ver W))
def rowsM (ch : List (List (Body W))) : List (Ver W × Rw W) := ch.zipIdx.flatMap fun B => B.1.zipIdx.flatMap fun y => Xs.flatMap fun X => (X.rowsB o B.2 y.2 y.1).map (X, ·)
def runM (au vr : W) (s : List (ChainCircuits.SeedWallet.Ev W)) (l : List (Ver W × Rw W)) : List (ChainCircuits.SeedWallet.Ev W) := l.foldl (fun s ρ => s ++ ρ.1.evs o P Hs au vr s ρ.2) s
def RecM (au vr : W) (ch : List (List (Body W))) : List (ChainCircuits.SeedWallet.Ev W) := runM o P Hs au vr [] (rowsM o Xs ch)
structure Laws : Prop where
  law : ∀ X ∈ Xs, Law o P X
  par : (Xs.map (·.par)).Nodup
def H1M (B : Bs W β γ) (D : List (Call W)) (bc : BC W β γ) (nfC : W → U → List (Call W)) (Sg : W × W → Prop) (au vr : W) : Prop :=
  ∀ m, Sg (au, m) → ∃ X ∈ Xs, ∃ q ev ls, Press o P Hs X B D bc nfC au vr q ev ls ∧ q.tau = none ∧ q.msg o P = m
variable {o P Hs Xs} {X Y : Ver W} {B : Bs W β γ} {D : List (Call W)} {bc : BC W β γ}
  {nfC : W → U → List (Call W)} {Sg : W × W → Prop} {ch : List (List (Body W))} {ins : Nat → Nat → List (Note W)} {rt : Nat → W}
  {au vr au' vr' : W} {q : SReq W} {ev : Evd W β γ} {ls : List (Line W)} {t i j : Nat} {b : Body W} {a : Line W} {x y : Cr W}
theorem RecM_one : RecM o P Hs [X] au vr ch = X.Rec o P Hs au vr ch := by
  simp only [RecM, rowsM, runM, flatMap_singleton, ← map_flatMap, foldl_map]; rfl
theorem runM_app {s a b} : runM o P Hs au vr s (a ++ b) = runM o P Hs au vr (runM o P Hs au vr s a) b := foldl_append
theorem runM_pre : ∀ {l s}, s <+: runM o P Hs au vr s l
  | [], _ => prefix_rfl
  | _ :: l, _ => (prefix_append ..).trans (runM_pre (l := l))
theorem runM_mono {s a b} (h : a <+: b) : runM o P Hs au vr s a <+: runM o P Hs au vr s b := by obtain ⟨t, rfl⟩ := h; rw [runM_app]; exact runM_pre
theorem RecM_mono {a b} (h : a <+: b) : RecM o P Hs Xs au vr a <+: RecM o P Hs Xs au vr b := by
  obtain ⟨t, rfl⟩ := h; refine runM_mono ?_; simp only [rowsM, zipIdx_append, flatMap_append]; exact prefix_append ..
theorem insideM (mx : X ∈ Xs) (h : At ch t i b) (s : Shp o X b) {r} (lr : r < b.As.length) : ∃ S, RecM o P Hs Xs au vr (ch.take t) ⊆ S ∧
    X.evs o P Hs au vr S (X.row o t i b r) ⊆ RecM o P Hs Xs au vr (ch.take (t + 1)) := by
  obtain ⟨l, a, e⟩ := h
  have lt := (List.getElem?_eq_some_iff.1 a).1
  obtain ⟨u, v, f⟩ := append_of_mem (show (X, X.row o t i b r) ∈ l.zipIdx.flatMap fun y => Xs.flatMap fun X => (X.rowsB o t y.2 y.1).map (X, ·) from
    mem_flatMap.2 ⟨(b, i), mem_zipIdx_iff_getElem?.2 e, mem_flatMap.2 ⟨X, mx, mem_map_of_mem (s.rows ▸ mem_map_of_mem (mem_range.2 lr))⟩⟩)
  have g : rowsM o Xs (ch.take (t + 1)) = (rowsM o Xs (ch.take t) ++ u ++ [(X, X.row o t i b r)]) ++ v := by
    rw [take_add_one, a]; simp [rowsM, zipIdx_append, Nat.min_eq_left (Nat.le_of_lt lt), f]
  refine ⟨runM o P Hs au vr [] (rowsM o Xs (ch.take t) ++ u), (runM_mono (prefix_append ..)).subset, fun _ m => ?_⟩
  rw [RecM, g]; exact (runM_mono (prefix_append ..)).subset (by rw [runM_app]; exact mem_append_right _ m)
theorem mem_rowsM {ρ} (h : ρ ∈ rowsM o Xs ch) : ρ.1 ∈ Xs ∧ ∃ t i b r, At ch t i b ∧ Shp o ρ.1 b ∧ r < b.As.length ∧ ρ.2 = ρ.1.row o t i b r := by
  simp only [rowsM, mem_flatMap, mem_map] at h
  obtain ⟨B, a, y, b, X, m, ρ, u, rfl⟩ := h
  exact ⟨m, mem_rows.1 (mem_flatMap.2 ⟨B, a, mem_flatMap.2 ⟨y, b, u⟩⟩)⟩
theorem runM_src {e} : ∀ {l s}, e ∈ runM o P Hs au vr s l → e ∈ s ∨ ∃ ρ ∈ l, ∃ u, u ⊆ runM o P Hs au vr s l ∧ e ∈ ρ.1.evs o P Hs au vr u ρ.2
  | [], _, h => .inl h
  | ρ :: l, s, h => (runM_src (l := l) h).elim (fun h => (mem_append.1 h).imp_right fun h => ⟨ρ, .head _, s, runM_pre.subset, h⟩)
      fun ⟨ρ, m, u⟩ => .inr ⟨ρ, .tail _ m, u⟩
theorem runM_ind {Q : List (ChainCircuits.SeedWallet.Ev W) → Prop} (z : Q []) {l} (st : ∀ a ρ, a ++ [ρ] <+: l → Q (runM o P Hs au vr [] a) →
    Q (runM o P Hs au vr [] a ++ ρ.1.evs o P Hs au vr (runM o P Hs au vr [] a) ρ.2)) : Q (runM o P Hs au vr [] l) := by
  induction l using reverseRecOn with
  | nil => exact z
  | append_singleton a ρ ih => rw [runM_app]; exact st a ρ prefix_rfl (ih fun a ρ p => st a ρ (p.trans (prefix_append ..)))
variable (o P Xs au vr) in
/-- a credit is on an index of the account; on a link it carries the fingerprint of that index under some version -/
structure MineM (x : Cr W) : Prop where
  pk : x.nt.pk = pkJ o P au vr x.j
  fp : x.ch.isSome = true → ∃ X ∈ Xs, X.shw o P au vr x.j = some x.fp
  nt : ∀ k, x.ch = some k → ∃ X ∈ Xs, x.nt = X.note o x.nt.pk x.fp k x.nt.psi x.nt.v (X.ht o x.text)
  fee : x.ch = none → x.j < 2 ^ 256 ∧ x.fp = zero o ∧ x.text = []
variable (c : Cx o P D) (L : Laws o P Xs) (F : Facts o P Hs D Sg nfC ch ins)
include L
theorem Laws.eq (a : X ∈ Xs) (b : Y ∈ Xs) (e : X.par = Y.par) : X = Y := inj_on_of_nodup_map L.par a b e
theorem RecM_from (h : .cr x ∈ RecM o P Hs Xs au vr ch) : ∃ X ∈ Xs, ∃ i b r, At ch x.t i b ∧ From o (X.row o x.t i b r) x := by
  obtain ⟨ρ, m, _, _, e⟩ := (runM_src h).resolve_left nofun
  obtain ⟨mx, t, i, b, r, a, _, _, f⟩ := mem_rowsM m; have := (evs_sound (L.law _ mx) (mem_crs.2 e)).2
  rw [f] at this; cases (this.1 : x.t = t); exact ⟨_, mx, i, b, r, a, this⟩
theorem RecM_sound (h : .cr x ∈ RecM o P Hs Xs au vr ch) : MineM o P Xs au vr x := by
  refine runM_ind (Q := fun s => ∀ y ∈ crs s, MineM o P Xs au vr y) nofun (fun _ ρ p f y m => ?_) x (mem_crs.2 h)
  have mx := (mem_rowsM (p.subset (mem_append_right _ (.head _)))).1; have l := L.law _ mx
  have g : Mine o P ρ.1 au vr y → MineM o P Xs au vr y := fun g => ⟨g.pk, fun e => let ⟨k, e⟩ := Option.isSome_iff_exists.1 e; ⟨_, mx, (g.pay k e).1⟩,
    fun k e => ⟨_, mx, (g.pay k e).2.1⟩, fun e => (g.fee e).2⟩
  rw [crs, filterMap_append] at m; refine (mem_append.1 m).elim (f y) fun m => ?_
  replace m : y ∈ crs _ := m
  simp only [crs_evs, mem_append, mem_ite_nil_right] at m
  obtain (h | h) | h := m
  · exact g (fat_sound l h).1
  · simp only [thin, listed, mem_eraseDups, mem_flatMap, mem_filter, mem_map, mem_filterMap, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨_, ⟨⟨y, my, _, k, ek, rfl⟩, _⟩, n, ⟨g, mg, eg⟩, rfl⟩ := h
    have u := (opn_some l eg).1; have p := congrArg Note.pk u
    exact ⟨p.trans (f y my).pk, fun _ => (f y my).fp (by rw [ek]; rfl), by rintro _ ⟨⟩; exact ⟨_, mx, by rw [p]; exact u⟩, nofun⟩
  · exact g ((fee_sound l).2 y h.2).1
theorem RecM_low (h : .cr x ∈ RecM o P Hs Xs au vr ch) (l : x.t < t) : .cr x ∈ RecM o P Hs Xs au vr (ch.take t) := by
  rcases Nat.le_total ch.length t with g | g; · rwa [take_of_length_le g]
  rw [← take_append_drop t ch, RecM, rowsM, zipIdx_append, flatMap_append, runM_app] at h
  refine (runM_src h).resolve_right fun ⟨ρ, m, _, _, e⟩ => ?_
  obtain ⟨B, mB, m⟩ := mem_flatMap.1 m; obtain ⟨_, _, m⟩ := mem_flatMap.1 m; obtain ⟨Z, mz, m⟩ := mem_flatMap.1 m; obtain ⟨_, m', rfl⟩ := mem_map.1 m
  have := le_snd_of_mem_zipIdx mB; have := (rowsB_pl m').1; have := (evs_sound (L.law _ mz) (mem_crs.2 e)).2.1
  simp only [length_take] at *; omega
theorem rowsM_nodup : (rowsM o Xs ch).Nodup := by
  refine pairwise_flatMap.2 ⟨fun B _ => pairwise_flatMap.2 ⟨fun y _ => pairwise_flatMap.2 ⟨fun X _ => ?_, (Nodup.of_map _ L.par).imp fun n u a v b e => n ?_⟩,
    (zip_pw ..).imp fun n u a v b e => n ?_⟩, (zip_pw ..).imp fun n u a v b e => n ?_⟩
  · refine pairwise_map.2 ?_; unfold rowsB; split; exact pairwise_map.2 (nodup_range.imp fun n e => n (congrArg (·.2.r) e)); exact .nil
  all_goals simp only [mem_flatMap, mem_map] at a b
  · obtain ⟨_, _, rfl⟩ := a; obtain ⟨_, _, rfl⟩ := b; exact congrArg Prod.fst e
  · obtain ⟨_, _, _, a, rfl⟩ := a; obtain ⟨_, _, _, b, rfl⟩ := b; rw [← (rowsB_pl a).2, (Prod.mk.inj e).2, (rowsB_pl b).2]
  · obtain ⟨_, _, _, _, _, a, rfl⟩ := a; obtain ⟨_, _, _, _, _, b, rfl⟩ := b; rw [← (rowsB_pl a).1, (Prod.mk.inj e).2, (rowsB_pl b).1]
include c F
theorem RecM_distinct (k : ∀ x, .cr x ∈ RecM o P Hs Xs au vr ch → ∀ X ∈ Xs, crC o X au vr x ⊆ D) : ((crs (RecM o P Hs Xs au vr ch)).map (·.nt.cm o)).Nodup := by
  have nd : ∀ {t i b}, At ch t i b → b.pairs.Nodup := fun a => .of_map _ (nodup_append.1 (F.len a).2).1
  refine Nodup.map_on (fun x a y b e => ?_) (runM_ind (Q := fun s => (crs s).Nodup) .nil fun a ρ p n => ?_)
  · replace a := mem_crs.1 a; replace b := mem_crs.1 b
    obtain ⟨Z, mz, _, _, _, a2, a3⟩ := RecM_from L a; obtain ⟨_, _, _, _, _, b2, b3⟩ := RecM_from L b
    have a1 := RecM_sound L a; have b1 := RecM_sound L b; have u := k x a Z mz; have v := k y b Z mz
    have n := c.note (crC_note u) (crC_note v) e
    obtain ⟨et, rfl⟩ := F.once a2 b2 (crC_note u) a3.leaf.2 (e ▸ b3.leaf.2)
    cases a2.uniq (et ▸ b2)
    have lt : ∀ {x}, MineM o P Xs au vr x → x.j < 2 ^ 256 := fun {x} a => by
      cases e : x.ch with
      | none => exact (a.fee e).1
      | some k => obtain ⟨_, _, g⟩ := a.fp (by rw [e]; rfl); have := (Option.ite_none_right_eq_some.1 g).1; omega
    have p := a1.pk.symm.trans (n ▸ b1.pk)
    simp only [pkJ, PK.pk, u_on c.ok.on] at p
    simp only [crC, openC, cons_subset, append_subset] at u v
    have g := (c.nc.args u.1 v.1 (cons.inj (c.nc.args u.2.2.1.1.2.2.2.1 v.2.2.1.1.2.2.2.1 (c.two u.2.2.1.1.2.2.1 v.2.2.1.1.2.2.1 p).2).2).1).2
    have ej := c.num _ _ (lt a1) (lt b1) (by simpa using g)
    have nf := fun m => (nodup_append.1 (F.len a2).2).2.2 _ m _ (.head _) rfl
    have u := a3.leaf.1; have v := b3.leaf.1
    cases ex : x.ch <;> cases ey : y.ch <;> simp only [ex, ey, Option.isSome_none, Option.isSome_some, ite_true, ite_false, Bool.false_eq_true] at u v
    · have := a1.fee ex; have := b1.fee ey; cases x; cases y; simp_all
    · exact (nf (u ▸ e ▸ v)).elim
    · exact (nf (v ▸ e ▸ u)).elim
    · obtain ⟨X, mx, f1⟩ := a1.nt _ ex; obtain ⟨Y, my, f2⟩ := b1.nt _ ey
      have u := k x a X mx; have v := k y b Y my; have w := f1.symm.trans (n.trans f2)
      simp only [crC, ex, ey, Option.toList_some, flatMap_singleton, cons_subset, append_subset] at u v
      obtain rfl : X = Y := L.eq mx my (by
        have x := u.2.2.2; have y := v.2.2.2; simp only [lnkC, append_subset, cons_subset] at x y
        exact (cons.inj (c.nc.args x.2.2.1 y.2.2.1 (c.two x.2.1 y.2.1 (congrArg Note.rcm w)).1).2).1)
      obtain ⟨g1, g2, g3⟩ := lnk_inj c (L.law X mx) u.2.2.2 v.2.2.2 w
      have := (cons.inj (c.nc.args u.2.1 v.2.1 g3).2).2
      have ec : x.ch = y.ch := by rw [ex, ey, g2]
      clear * - n ej g1 this ec et; cases x; cases y; simp_all
  obtain ⟨X, ρ⟩ := ρ
  obtain ⟨mx, t, i, b, r, a1, s1, _, eρ⟩ := mem_rowsM (p.subset (mem_append_right _ (.head _)))
  dsimp only at mx s1 eρ ⊢; subst eρ
  rw [crs, filterMap_append]
  refine nodup_append.2 ⟨n, evs_nodup (ρ := X.row o t i b r) (L.law X mx) ((nd a1).sublist ((take_sublist ..).trans (drop_sublist ..))), fun x u _ v e' => ?_⟩
  subst e'
  obtain ⟨⟨Y, ρ⟩, m, _, _, w⟩ := (runM_src (mem_crs.1 u)).resolve_left nofun
  obtain ⟨my, t', i', b', r', a2, s2, _, eρ⟩ := mem_rowsM (p.subset (mem_append_left _ m))
  dsimp only at my s2 eρ w; subst eρ
  have f1 := (evs_sound (L.law X mx) v).2; have f2 := (evs_sound (L.law Y my) (mem_crs.2 w)).2
  obtain ⟨rfl, rfl⟩ := F.once a1 a2 (crC_note (k x ((runM_mono ((prefix_append ..).trans p)).subset (mem_crs.1 u)) X mx)) f1.leaf.2 f2.leaf.2
  cases a1.uniq a2
  obtain rfl : X = Y := L.eq mx my (by
    have a := s1.2; have b := s2.2; simp only [shape, Bool.and_eq_true, beq_iff_eq] at a b; exact Option.some.inj (a.1.symm.trans b.1))
  refine (nodup_append.1 ((rowsM_nodup L).sublist p.sublist)).2.2 _ m _ (.head _) (congrArg _ (congrArg _ ?_))
  replace f1 := f1.2; replace f2 := f2.2
  split at f1 <;> simp only [*, ite_true, ite_false, Bool.false_eq_true, row] at f1 f2
  swap; · omega
  obtain ⟨k1, l1, e1⟩ := getElem_of_mem f1; obtain ⟨k2, l2, e2⟩ := getElem_of_mem f2
  simp only [getElem_take, getElem_drop, length_take] at l1 l2 e1 e2
  have := (nd a1).getElem_inj_iff.1 (e1.trans e2.symm)
  rcases Nat.lt_trichotomy r r' with g | g | g
  · have := Nat.mul_le_mul_right X.C g; rw [Nat.succ_mul] at this; omega
  · exact g.symm
  · have := Nat.mul_le_mul_right X.C g; rw [Nat.succ_mul] at this; omega
theorem foundM_fee (mx : X ∈ Xs) (m : Mn o P Hs X B D bc nfC ch au vr q ev ls t i b) : ∃ n, q.chg o P = some n ∧
    .cr ⟨atFee n b.fee.toNat, X.jF o (X.chg o vr) ev.z, zero o, [], none, t⟩ ∈ RecM o P Hs Xs au vr (ch.take (t + 1)) := by
  have l := L.law X mx; obtain ⟨n, r, e1, e2, e3⟩ := m.fee c l F
  obtain ⟨S, _, s⟩ := insideM (P := P) (Hs := Hs) (au := au) (vr := vr) mx m.at' (m.shp c l F) (show r < _ by omega)
  exact ⟨n, e1, s (by simp [Ver.evs, m.oOk c l F (show r < _ by omega), Ver.own, e3])⟩
variable (G : H1M o P Hs Xs B D bc nfC Sg au vr)
include G
theorem pressedM {k : PK W} {n e} (h : At ch t i b) (ka : k.au = au) (x : mkC o k n ⊆ D) (y : nfC (k.mkk o P n) e ⊆ D) (s : Hs.Nf (val o) (k.mkk o P n) e ∈ fsts b) :
    ∃ X ∈ Xs, ∃ q ev ls, Mn o P Hs X B D bc nfC ch au vr q ev ls t i b :=
  let ⟨_, u, v⟩ := F.sig h x y s; let ⟨X, mx, q, ev, ls, p, r, w⟩ := G _ (ka ▸ u); ⟨X, mx, q, ev, ls, p, h, congrArg _ (v _ q p.run r w)⟩
/-- every spend of a credit is seen, whatever the two versions -/
theorem seenM (h : .cr x ∈ RecM o P Hs Xs au vr ch) (k : crC o X au vr x ⊆ D) (a : At ch t i b) (n : x.nt ∈ ins t i) :
    .sp t i x.nt ∈ RecM o P Hs Xs au vr (ch.take (t + 1)) := by
  obtain ⟨u, v⟩ := F.shows a n (crC_open k).1 (RecM_sound L h).pk
  obtain ⟨Y, my, _, _, _, m⟩ := pressedM c L F G a rfl (crC_open k).2 v u
  have l := L.law Y my; obtain ⟨_, _, _, _, _, a', f⟩ := RecM_from L h
  obtain ⟨g, mg, e⟩ := mem_map.1 u
  rw [← take_length (l := b.pairs), (m.shp c l F).1.1, Nat.mul_comm, ← slices] at mg
  obtain ⟨r, lr, mg⟩ := mem_flatMap.1 mg; replace lr := mem_range.1 lr
  obtain ⟨S, s1, s2⟩ := insideM (P := P) (Hs := Hs) (au := au) (vr := vr) my a (m.shp c l F) lr
  exact s2 (sp_evs.2 ⟨m.oOk c l F lr, x, mem_filter.2 ⟨mem_crs.2 (s1 (RecM_low L h (F.born a n a' f.leaf.2))),
    Bool.and_eq_true_iff.2 ⟨decide_eq_true (F.born a n a' f.leaf.2), contains_iff_mem.2 (mem_map.2 ⟨g, mg, e⟩)⟩⟩, rfl, rfl, rfl⟩)
/-- found, with versions: the address was shown under any version Y; the error is at a pressed and mined opening of the link -/
theorem foundM (A : Base o B D bc ch rt) (mx : X ∈ Xs) (my : Y ∈ Xs) (m : Mn o P Hs X B D bc nfC ch au vr q ev ls t i b) (h : a ∈ ls)
    (sh : Y.shw o P au' vr' j = some (lfp o X a)) (sc : shwC o P Y au' vr' j ⊆ D) :
    .cr (lcr o X a j t) ∈ RecM o P Hs Xs au' vr' (ch.take (t + 1)) ∨ ∃ t' ≤ t, ∃ q' ev' ls' i' b', Mn o P Hs X B D bc nfC ch au vr q' ev' ls' t' i' b' ∧
      ∃ a' ∈ ls', a'.fat = true ∧ lfp o X a' = lfp o X a ∧ a'.ch = a.ch ∧ ErrsAt o X vr vr' j a' a'.nt.psi := by
  have l := L.law X mx
  obtain rfl : Y = X := L.eq my mx (cons.inj (c.nc.args (sc (.head _)) (m.line c l F h).2.choose_spec.cs.1
    (Option.some.inj (Option.ite_none_right_eq_some.1 sh).2)).2).1
  induction t using Nat.strongRecOn generalizing q ev ls i b a with | _ t ih =>
  obtain ⟨lr, p, k⟩ := m.line c l F h
  obtain ⟨S, s1, s2⟩ := insideM (P := P) (Hs := Hs) (au := au') (vr := vr') mx m.at' (m.shp c l F) lr
  cases p with
  | fat =>
    exact (k.recv' c l sh sc).imp (fun g => s2 (mem_append_left _ (mem_map_of_mem (mem_append_left _ g))))
      fun g => ⟨t, Nat.le_refl _, _, _, _, _, _, m, a, h, by rw [k.fat, k.e]; rfl, rfl, rfl, g⟩
  | thin pk hr kk y tx =>
    obtain ⟨rfl, rfl, rfl, _⟩ : pk = a.nt.pk ∧ hr = a.hr ∧ kk = a.ch ∧ _ := by simpa only [Pay.face, Prod.mk.injEq] using k.face
    obtain ⟨t', s, e⟩ := k.ok.thin _ _ _ _ _ rfl
    have cs := k.calls; simp only [payC, cons_append, cons_subset, append_subset] at cs
    obtain ⟨u, lu, eu⟩ := A.bind m.at' m.pr.run (m.hd c l F) (m.chk c l F).lo (m.len c l F) (m.chk c l F).opn (append_subset.1 m.pr.calls).1
    obtain ⟨lt, i', b', a1, a2, a3⟩ := A.climb (eu ▸ s) cs.2.2.2
    obtain ⟨Z, mz, q', ev', ls', m'⟩ := pressedM c L F G a1 rfl cs.2.2.1.1.2 cs.2.2.1.2 a3
    have l' := L.law Z mz
    obtain ⟨a', ma, ea⟩ := m'.lined c l' F (F.all a1 m'.pr.run (m'.hd c l' F) (m'.chk c l' F).lo (m'.len c l' F) (append_subset.1 cs.2.2.1.1.1).1 a2)
      (by simp [isVoid, note, k.ok.pk])
    obtain ⟨_, p', k'⟩ := m'.line c l' F ma
    obtain rfl : Z = Y := L.eq mz mx (by
      have x := k'.cs.2; have y := cs.2.2.1.1.1; simp only [lnkC, append_subset, cons_subset] at x y
      exact (cons.inj (c.nc.args x.2.2.1 y.2.2.1 (c.two x.2.1 y.2.1 (congrArg Note.rcm (k'.ok.nt.symm.trans ea))).1).2).1)
    obtain ⟨f1, f2, _⟩ := lnk_inj c l k'.cs.2 cs.2.2.1.1.1 (k'.ok.nt.symm.trans ea)
    have e1 := (fp_inj c k'.cs.1 k.cs.1 f1).1; have f1 : lfp o Z a' = lfp o Z a := f1
    have le := F.life m.at' m.pr.run (m.hd c l F) e; have lt : t' < t := by omega
    refine (ih t' lt ma m' (f1 ▸ sh)).imp (fun g => ?_) fun ⟨u, lu, g⟩ => ⟨u, by omega, f1 ▸ f2 ▸ g⟩
    refine s2 (mem_append_left _ (mem_map_of_mem (mem_append_right _ (mem_eraseDups.2 (mem_flatMap.2 ⟨(lcr o Z a' j t', a.ch), mem_filter.2 ⟨mem_filterMap.2
      ⟨_, mem_crs.2 (s1 ((RecM_mono (take_prefix_take_left lt)).subset g)), by simp [lcr, row, lt, le, f2]⟩, by simp [nOk, k.e, payE]⟩, ?_⟩)))))
    simp only [lcr, f1, e1]; exact mem_map.2 ⟨_, k.opn, rfl⟩
end LedgerRules.Safe.SeedWalletLaws
#print axioms LedgerRules.Safe.SeedWalletLaws.foundM
#print axioms LedgerRules.Safe.SeedWalletLaws.seenM
#print axioms LedgerRules.Safe.SeedWalletLaws.RecM_distinct
#print axioms LedgerRules.Safe.SeedWalletLaws.foundM_fee
