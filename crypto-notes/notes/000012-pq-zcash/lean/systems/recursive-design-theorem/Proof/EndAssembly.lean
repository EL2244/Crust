import Proof.RunParts
import Proof.RowFloor
import Proof.NodeLists
/-! The end from its parts. -/
set_option maxRecDepth 20000
set_option linter.deprecated false
namespace ReadStatement
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory CompiledCircuits CompiledCircuits.Cfg CompiledCircuits.DerivationTables CompiledCircuits.FrameRows List
attribute [-instance] shpBuilt
attribute [local instance] shpR
variable {A : Adv}
theorem heads_sub {F : Fl} {X : List (ℕ × Asg)} {G : ℕ × Asg → Prop} (h : ∀ x ∈ X, ∀ y ∈ headsN F A x.1 x.2, G y) : (∀ y ∈ heads2 (DerivationTables.pool (dial c0) (A.fs F) I0R X), G y) ∧
    (∀ w, (10, w) ∈ X → G (145, (DerivationTables.ob (dial c0) F.b A.d.f false (10, w)).σ 1000)) ∧ ∀ y ∈ heads (cach (dial c0) (A.fs F) X), G (145, y) := by
  refine ⟨forall_mem_flatMap.2 (forall_mem_map.2 fun x m y v => h x (mem_filter.1 m).1 y (mem_append_left _ v)), fun w m => h _ m _ (.tail _ (.head _)), forall_mem_flatMap.2 (forall_mem_map.2 fun ⟨i, w⟩ m => ?_)⟩
  have := h _ (mem_filter.1 m).1; have l : i < 5 := of_decide_eq_true (mem_filter.1 m).2
  interval_cases i <;> exact fun y v => this _ (mem_map_of_mem (f := (145, ·)) v)
set_option maxHeartbeats 800000 in
attribute [local irreducible] Li dec adv DerivationTables.Rows capR Owed recOk svOk okN okI okE keyOf rootOk callsN hdC msgs kA kT trap FrameRows.kh real dk digest hdr Trap Ext Pair verify ReadStatement.Cfg.chid shOk txOk frOk appOk DerivationTables.rowsOk FrameRows.Pre spell calC calP Chains in
theorem endOf : EndOf := by
  intro pk re ke he ro uo ti ih is mo nl wr tm so c fl ad bs r hr
  obtain ⟨cut, A, hA, ld, s, ran, ⟨fr, ps, ml, ep⟩, rt, zp, u1, u2⟩ := ro pk c fl ad bs r hr
  simp only [ldB, par_all, forall_mem_cons, Thunk.get, recWide, Bool.and_eq_true, decide_eq_true_eq] at ld
  obtain ⟨⟨t, -⟩, sv, on, oi, oe, ⟨⟨si, c1, c2, p1, p2, k1, k2, kt, rm⟩, -⟩, -⟩ := ld
  obtain rfl : c0 = c := by cases c; cases c1; cases c2; rfl
  refine ⟨of_decide_eq_true cut, _, ps, fun L N fit x ow => ?_⟩; intro T X loss; rw [zp] at ow
  refine by_contra fun n => ?_; obtain ⟨n, nt⟩ := not_or.1 n; have cl := cl_of n; have ka := k1.symm.trans (congrArg toD k2); have p := p2.trans (congrArg toW p1.symm)
  generalize eS : {u | u ∈ T ++ N.calls c0 (toChain s.ch) ++ X.flatMap (·.1)} = S at n cl; generalize eL : X.flatMap (·.2) = Λ at n
  have ⟨⟨s1, s2⟩, s3, sM⟩ : ((∀ u ∈ T, u ∈ S) ∧ ∀ u ∈ N.calls c0 (toChain s.ch), u ∈ S) ∧ (∀ u ∈ r.2.1, u ∈ S) ∧ ∀ u ∈ L.flatMap fun e => (mkR pk).more fl ad e.kind e.v, u ∈ S := by
    simp only [← forall_mem_append, ← eS, X, flatMap_cons, flatMap_map]; exact fun _ => id
  have ⟨sl, l2⟩ : lanes0 pk ++ L.flatMap (mkR pk).ins ⊆ Λ ∧ (spell c0 (msgs c0 s)).2 ⊆ Λ := by simp only [← eL, X, flatMap_cons, flatMap_map, u2]; constructor <;> intro _ <;> simp only [mem_append] <;> tauto
  have lc := fun a m => have m := uo _ _ h0 _ _ ran m; li_spell (S := S) (fun u v => s3 u (u1 v)) l2 (x := a) m (ml a m).1 fun e => ((ml a m).2 e).elim
  choose! Y y using fun q (m : q ∈ s.Q) => (ti fl ad A L r.2.1 _ (dial c0) hA on x (rt q m).1 (rt q m).2.1 (by unfold Owed at ow ⊢; exact forall_mem_singleton.2 (ow _ (mem_map_of_mem m)))).resolve_left
    fun ⟨a, b, d, l, g, e, z⟩ => d (head_inj k2 cl (by omega) (re ▸ e) (re ▸ fun n m u v => (mem_append.1 (z n m u v)).elim (s1 _) (s3 _)))
  choose! tb' z using fun i w (h : ∃ e, Fine (mkR pk) fl ad A L e ∧ tb A e = (i, w)) => h.elim fun e ⟨f, q⟩ => by have := inner hA sM f oi p2 x sl t sv ih is; rw [q] at this; exact this
  replace z := fun q m i w (v : (i, w) ∈ (Y q).map (tb A)) => z i w (have ⟨e, a, b⟩ := mem_map.1 v; ⟨e, (y q m).1 e a, b⟩)
  refine (floor h0 (g := gyR (keyOf fl)) (Vf := fun _ _ _ _ => true) (X := fun q => (Y q).map (tb A)) (tb := tb') (ts := tb' 3) (G := Li S Λ) (V := fun y => ∃ g, On real {u | u ∈ T} (verify c0 · (ofW y.1) (ofW y.2) g)) (B := (N.msgs c0 (toChain s.ch)).map toC)
    t sv ⟨by decide, by decide, rm⟩ ⟨(by decide : 16 < 175), rfl⟩ ran.node fr ep ran.all (fun q m => ?_) (fun a m => lc a (.tail _ m)) (nc_li re ke he p n (lc _ (.head _))) (forall_mem_map.2 fun a m => (mo _ _ _ a m).1)
    (forall_mem_map.2 fun a m => by
      obtain ⟨a1, a2, a3⟩ := mo _ _ _ a m; unfold Li ledgerTag toC at *; dsimp only; rw [if_neg (by omega), map_map]; erw [map_id]
      exact ⟨by simpa [length_pos_iff, a2] using a3.trans (by decide), fun u v => s2 u (mem_flatMap.2 ⟨a, m, v⟩), by omega⟩)).elim fun R ⟨D, D2, b, nc2, w⟩ => have v := wr c0 (F1 h0) h0 p (fun _ => rfl) rfl
    nl c0 _ _ _ ((FR h0 R).split D2 nc2) _ _ D _ N ⟨v.H, v.num, v.E, v.C, v.nf⟩ (tm _ _ _ h0 ran.node) fit b w (fun _ ⟨_, _, _, _, _, _, _, _, _, s⟩ => s) loss
  obtain ⟨f, lk, w0, top⟩ := y q m; have nd := fun e a => node_li (Λ := Λ) hA sM (f e a)
  obtain ⟨h1, h2, h3⟩ := heads_sub (X := (Y q).map (tb A)) (forall_mem_map.2 fun e a => (nd e a).2)
  have tp := fun e a b h => nt ((pre_trap re (q := b) oe kt (f e a).2.1 ((parts t).2.2 _ (f e a).2.1) (f e a).2.2.1 (f e a).2.2.2.1 h).imp fun _ => .imp_left fun v => mem_flatMap.2 ⟨e, (f e a).1, v⟩)
  refine ⟨ran.each q m, ⟨forall_mem_map.2 fun e a => ⟨(f e a).2.1, (f e a).2.2.1⟩, lk, ⟨w0, top⟩, fun w v => (z q m _ _ v).1 rfl, fun w v => (z q m _ _ v).2.1 rfl⟩, ?_, ?_, forall_mem_map.2 fun e a => ⟨fun σ v u j => ?_, fun j => ?_,
    forall_mem_append.2 ⟨(forall_mem_append.1 (nd e a).1).1, (z q m _ _ (mem_map_of_mem a)).2.2.2⟩⟩⟩
  · rintro ⟨w, v, ⟨a, i, b, j, e, k, l, d⟩ | ⟨_, i, j⟩⟩
    · have g := fun y (u : y ∈ _ :: _) => (mem_cons.1 u).elim (· ▸ h2 w v) (h3 y); exact d (hd_same re cl ka (a := (145, a)) (b := (145, b)) (forall_mem_cons.2 ⟨g a i, forall_mem_singleton.2 (g b j)⟩) e ⟨l, l⟩)
    · obtain ⟨_, i, rfl⟩ := mem_map.1 i; obtain ⟨e, a, rfl⟩ := mem_map.1 (mem_filter.1 ‹_›).1; exact tp e a _ j
  · rintro (⟨a, i, b, j, e, k, l, l', d⟩ | ⟨_, i, j⟩)
    · have g := (forall_mem_cons (a := (175, _))).2 ⟨⟨(by decide : 128 < 175 ∧ 175 ≤ 256), fun u v => s3 u ((rt q m).2.2 v)⟩, h1⟩; have i := g a i; have j := g b j
      rw [kx, kx, if_neg (by omega), if_neg (by omega)] at e; exact d (hd_same re cl ka (forall_mem_cons.2 ⟨i, forall_mem_singleton.2 j⟩) e ⟨l, l'⟩)
    · obtain ⟨_, i, rfl⟩ := mem_map.1 i; obtain ⟨e, a, rfl⟩ := mem_map.1 (mem_filter.1 ‹_›).1; exact tp e a _ j
  · have o := (parts t).2.2 _ (f e a).2.1
    have i : wide (tb A e).1 = false ∧ ¬ ((tb A e).1 < 5 ∨ (tb A e).1 = 10) := by unfold sgs os at v; split_ifs at v <;> first | (cases v; done) | simp [wide, *]
    simp only [oneOk, i, Bool.false_eq_true, ite_false, Bool.and_eq_true] at o
    refine so c0 (A.fs (dec fl)) _ _ _ _ _ si i.1 o.2.2.2 (f e a).2.2.1 (fun u v => ?_) σ v j.1
    obtain ⟨j, l, v⟩ := mem_filterMap.1 v; obtain ⟨o, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 v
    exact mem_flatMap.2 ⟨e, (f e a).1, on_call hA (f e a) (mem_range.1 l) o⟩
  · exact (z q m 3 (tb A e).2 (by rw [← j]; exact mem_map_of_mem a)).2.2.1 rfl
#print axioms endOf
end ReadStatement
