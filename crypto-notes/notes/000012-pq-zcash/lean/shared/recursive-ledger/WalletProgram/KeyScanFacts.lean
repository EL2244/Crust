import WalletProgram.AcceptedChain
/-! A key's findings on the recursive net: Tidy and Tie. -/
namespace LedgerRules.HushGames.OnceLinks
open List LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe LedgerRules.Safe.Fam _root_.Lane
variable (S : Setup)
def raw (k : Key) (n : Nat) (x : Tx) : List (Got W4) := let P := (br S n).par
  let a := x.body.toList.flatMap fun b => ((DefaultFormat.all S.T.tab).flatMap (·.scan S.o P k.au k.vr b)).eraseDups.filter fun y => y.nt.pk == (pakV S.o k.au k.vr y.j).pk S.o P && b.leaves.contains (y.nt.cm S.o)
  let m := (x.rows S).filterMap fun y => ((k.mint S y.1 y.2).filter fun _ => isMint y.2).map ({ · with fp := lfp S y.2 })
  (a ++ m).filter (·.nt.v != 0)
def hnK (k : Key) (y : Got W4) : HN W4 := (pakV S.o k.au k.vr y.j, y.nt)
def mkG (k : Key) (y : Got W4) : W4 := (hnK S k y).1.mkk S.o S.b0.par y.nt
def nI (k : Key) (y : Got W4) : Item W4 × (W4 ⊕ Nat) := (⟨y.nt.cm S.o, (y.fp, y.nt.v.toNat, if y.j < 2 ^ 127 then y.text else []), 0⟩, .inl (mkG S k y))
def cI (x : Tx) (y : Nat × Lane.Out Nat) : Item W4 × (W4 ⊕ Nat) := (⟨.ofNat y.1, toL S y.2, if x.sec.any (·.2.1) then 2 else 1⟩, .inr y.1)
def fK (k : Key) (a : Ev (net S)) := (notes S k a.1.length a.2.2).map (nI S k) ++ ((a.2.2.rows S).filter (k.coin S ·.2)).map (cI S a.2.2)
def shows (mk : W4) (t : Body W4) : Bool := t.pairs.any (·.1 == S.Hs.Nf (val S.o) mk t.x)
def hX (a : Ev (net S)) : W4 ⊕ Nat → Bool | .inl w => a.2.2.body.any (shows S w) | .inr i => a.2.2.ins.contains i
def top (c : List Blk) : Nat := ((c.flatMap (bodies S)).map (·.x.toNat + 1)).foldr max 0
/-- the calls of key k on chain c -/
def heldCs (F : Fam S.o S.b0.par S.Hs) (k : Key) (c : List Blk) : Cs := let L := evs (N := net S) c
  { D := L.flatMap fun e => (raw S k e.1.length e.2.2).flatMap fun y => (hnK S k y).calls (F.N 0).sc (top S c)
    B := k.z.toList.flatMap fun z => let v := view S.net S.o z k.vr; L.flatMap fun e => (e.2.2.rows S).map fun m => (1, [v.rho, v.t S.net m.2.d]) }
def Apart (k k' : Key) : Prop := k.au ≠ k'.au ∧ ∀ z ∈ k.z, ∀ z' ∈ k'.z, W4.ofNat (view S.net S.o z k.vr).rho ≠ .ofNat (view S.net S.o z' k'.vr).rho
variable {S} {F : Fam S.o S.b0.par S.Hs} {a : Cs} {c : List Blk} {k k' : Key}
theorem ded_nd {α} {f : α → W4} : ∀ l, ((ded f l).map f).Nodup ∧ ∀ x ∈ l, ∃ y ∈ ded f l, f y = f x
  | [] => ⟨.nil, nofun⟩
  | z :: l => ⟨nodup_cons.2 ⟨by simp, (filter_sublist.map _).nodup (ded_nd l).1⟩, forall_mem_cons.2 ⟨⟨z, .head _, rfl⟩, fun x m => by
      obtain ⟨y, u, e⟩ := (ded_nd (f := f) l).2 x m; by_cases h : f y = f z; exact ⟨z, .head _, h ▸ e⟩; exact ⟨y, .tail _ (mem_filter.2 ⟨u, by simpa using h⟩), e⟩⟩⟩
theorem fm_sub {α β} {f g : α → List β} (h : ∀ a, f a <+ g a) : ∀ {l : List α}, l.flatMap f <+ l.flatMap g | [] => .slnil | a :: _ => (h a).append (fm_sub h)
theorem nt_raw {n x y} (u : y ∈ notes S k n x) : y ∈ raw S k n x := ded_sub (l := raw S k n x) u
theorem nfIn_eq {y l} : nfIn S k y l = l.any (shows S (mkG S k y)) := by
  simp only [nfIn, hitK, flatten_cons, flatten_nil, append_nil, any_map]; refine congrArg _ (funext fun t => ?_); simp only [Function.comp, shows]; cases t.pairs <;> rfl
theorem mints_eq {P : Lane.Par Nat Bytes} {mu} : ∀ l j, mintsOf P mu j l = (idsOf P mu j l).filter (·.2.kind != 0)
  | [], _ => rfl | q :: l, j => by rw [mintsOf, idsOf, filter_append, mints_eq l]; congr 1; cases P.h tId _ <;> split <;> simp_all
theorem mt_eq {x : Tx} : x.mt S = ((x.rows S).filter fun m => isMint m.2).map fun m => (m.1, S.c.dn m.2.w, .ofNat m.2.v) := by
  unfold Tx.mt Tx.rows Tx.secT; cases x.sec; rfl
  simp only [Option.toList_some, map_cons, map_nil, flatMap_singleton, TransparentLane.reads, conv, itemMints, idsX, itemIds, mints_eq, ← filter_flatMap, filter_filter]
  exact congrArg _ (filter_congr fun m _ => by simp [isMint])
theorem coin_own {q} (h : k.coin S q = true) : q.kind = 0 ∧ ∃ z ∈ k.z, let v := view S.net S.o z k.vr; q.w = hN S.net 1 [v.rho, v.t S.net q.d] :=
  let ⟨z, u, v⟩ := (Option.any_eq_true ..).1 h; ⟨congrArg (·.kind) (eq_of_beq v), z, u, congrArg (·.w) (eq_of_beq v)⟩
theorem coin_sub {x : Tx} : ((x.rows S).filter (k.coin S ·.2)) <+ (x.rows S).filter fun m => !isMint m.2 := by
  rw [← filter_congr (p := fun m => k.coin S m.2 && !isMint m.2), ← filter_filter]; exact filter_sublist
  intro m u; cases h : k.coin S m.2; rfl; simp [isMint, (coin_own h).1]
theorem ev_ht {e l} (s : e :: l <:+ evs (N := net S) c) : ∀ u ∈ e :: l, u.1.length ≤ e.1.length := fun u m => by
  obtain ⟨_, _, -, -, rfl⟩ := ev_split s; simp only [mem_cons, mem_append, mem_reverse, mem_map] at m
  rcases m with rfl | ⟨_, -, rfl⟩ | m; exact Nat.le_refl _; exact Nat.le_refl _; exact Nat.le_of_lt (mem_evs.1 m).1.length_le
theorem fnd_eq {X} {f : _ → List (Item W4 × X)} : ∀ l : List (Ev (net S)), fnd (N := net S) f l ~ l.flatMap f
  | [] => .refl _ | e :: l => by rw [fnd, flatMap_cons]; exact perm_append_comm.trans ((fnd_eq l).append_left _)
theorem fnd_cases {x l} (m : x ∈ fnd (N := net S) (fK S k) l) : (∃ e ∈ l, ∃ y ∈ notes S k e.1.length e.2.2, x = nI S k y) ∨ ∃ i, x.2 = .inr i ∧ x.1.id = .ofNat i ∧ x.1.kind ≠ 0 ∧
    ∃ e ∈ l, ∃ m ∈ e.2.2.rows S, k.coin S m.2 = true ∧ m.1 = i := by
  obtain ⟨e, u, m⟩ := mem_fnd.1 m
  refine (mem_append.1 m).imp (fun m => let ⟨y, p, q⟩ := mem_map.1 m; ⟨e, u, y, p, q.symm⟩) fun m => ?_
  obtain ⟨y, p, rfl⟩ := mem_map.1 m; exact ⟨_, rfl, rfl, by simp only [cI]; split <;> nofun, e, u, y, (mem_filter.1 p).1, (mem_filter.1 p).2, rfl⟩
theorem coin_in {i} {l : List (Ev (net S))} (h : ∃ e ∈ l, ∃ m ∈ e.2.2.rows S, k.coin S m.2 = true ∧ m.1 = i) : i ∈ l.flatMap (·.2.2.c0 S) :=
  let ⟨e, u, _, p, q, r⟩ := h; mem_flatMap.2 ⟨e, u, c0_rows ▸ r ▸ mem_map_of_mem (coin_sub.subset (mem_filter.2 ⟨p, q⟩))⟩
variable (dn : S.c.dn = W4.ofNat) (L : Led S F a c) (kc : (heldCs S F k c).Sub a) (kc' : (heldCs S F k' c).Sub a)
include dn L kc
theorem raw_ok {e y} (m : e ∈ evs (N := net S) c) (u : y ∈ raw S k e.1.length e.2.2) : y.nt.pk = (hnK S k y).1.pk S.o S.b0.par ∧ (hnK S k y).calls (F.N 0).sc (top S c) ⊆ a.D ∧ Tag S.o a.D DomainTagNumber.cm (y.nt.cm S.o) ∧
    ∃ v ∈ un S e, v.1 = e.1.length ∧ y.nt.cm S.o ∈ v.2.2 := by
  have q : (hnK S k y).calls (F.N 0).sc (top S c) ⊆ a.D := fun _ t => kc.D (mem_flatMap.2 ⟨e, m, mem_flatMap.2 ⟨y, u, t⟩⟩)
  rcases mem_append.1 (mem_filter.1 u).1 with u | u
  · obtain ⟨t, p, u⟩ := mem_flatMap.1 u; have := (mem_filter.1 u).2; simp only [Bool.and_eq_true, beq_iff_eq, contains_iff_mem, (L.blk (mem_evs.1 m).1).2.2] at this
    exact ⟨this.1, q, ⟨_, q (.head _), rfl⟩, _, mem_append_left _ (mem_map_of_mem p), rfl, this.2⟩
  · obtain ⟨r, p, u⟩ := mem_filterMap.1 u; obtain ⟨g, n, rfl⟩ := Option.map_eq_some_iff.1 u; simp only [Key.mint, PS.minted, Option.filter_eq_some_iff, L.cx.ok.on, Bool.false_or, beq_iff_eq, Option.some.injEq] at n
    obtain ⟨⟨⟨rfl, n⟩, -⟩, h⟩ := n
    exact ⟨rfl, q, ⟨_, q (.head _), rfl⟩, _, mem_append_right _ (mem_map_of_mem (mt_eq ▸ mem_map_of_mem (mem_filter.2 ⟨p, h⟩))), rfl, mem_singleton.2 (by rw [mintCm, dn, ← n]; rfl)⟩
omit dn kc in
theorem hit_un {e y} (m : e ∈ evs (N := net S) c) (h : hX S e (.inl (mkG S k y)) = true) : ∃ v ∈ un S e, v.1 = e.1.length ∧ v.hit S.o S.b0.par S.Hs (top S c) (hnK S k y) := by
  obtain ⟨t, p, h⟩ := (Option.any_eq_true ..).1 h; obtain ⟨g, q, h⟩ := any_eq_true.1 h; have m := mem_evs.1 m
  refine ⟨_, mem_append_left _ (mem_map_of_mem (Option.mem_toList.2 p)), rfl, t, rfl, g, q, any_eq_true.2 ⟨t.x.toNat, mem_range.2 ?_, by simp [HN.nf, eq_of_beq h, mkG, hnK]⟩⟩
  have : t ∈ c.flatMap (bodies S) := mem_flatMap.2 ⟨_, m.1.subset (.head _), ((L.blk m.1).2.1 t).2 ⟨_, m.2, p⟩⟩
  unfold top; generalize c.flatMap _ = l at this; induction this <;> simp only [map_cons, foldr_cons] <;> omega
theorem clean : Tidy (N := net S) (fK S k) (hX S) (evs (N := net S) c) := by
  have R {e : Ev (net S)} {y} m (u : y ∈ notes S k e.1.length e.2.2) := raw_ok dn L kc (e := e) m (nt_raw u)
  refine ⟨?_, fun {e l} s x m u v => Bool.eq_false_iff.2 fun h => ?_, fun {e l} s x m h u v => Bool.eq_false_iff.2 fun g => ?_⟩
  · let cs := (evs (N := net S) c).flatMap (fun e => ((e.2.2.rows S).filter (k.coin S ·.2)).map (·.1))
    have sb : cs <+ (evs (N := net S) c).flatMap (·.2.2.c0 S) := fm_sub fun (e : Ev (net S)) => (c0_rows (S := S) (x := e.2.2)).symm ▸ (coin_sub (k := k) (x := e.2.2)).map Prod.fst
    refine (show _ ~ (evs (N := net S) c).flatMap (fun e => (notes S k e.1.length e.2.2).map (·.nt.cm S.o)) ++ cs.map W4.ofNat from ((fnd_eq _).map _).trans ?_).symm.nodup (nodup_append.2 ⟨?_, ?_, fun x p y q e => ?_⟩)
    · simp only [cs, map_append, map_flatMap, fK, map_map]; exact (flatMap_append_perm ..).symm
    · refine pairwise_flatMap.2 ⟨fun e _ => (ded_nd _).1, (pairwise_flatMap.1 L.leaf).2.imp_of_mem fun p q h => forall_mem_map.2 fun y u => forall_mem_map.2 fun y' u' e => ?_⟩
      obtain ⟨-, -, t, _, v, -, w⟩ := R p u; obtain ⟨-, -, -, _, v', -, w'⟩ := R q u'; exact h _ v _ v' _ t w (e ▸ w')
    · exact pairwise_map.2 ((sb.nodup L.ids).imp_of_mem fun p q n e => n (by rw [← (L.tag _ (sb.subset p)).1, e, (L.tag _ (sb.subset q)).1]))
    · obtain ⟨_, m, p⟩ := mem_flatMap.1 p; obtain ⟨_, p', rfl⟩ := mem_map.1 p; obtain ⟨i, q', rfl⟩ := mem_map.1 q; exact (L.tag _ (sb.subset q')).2 _ (e ▸ (R m p').2.2.1)
  · have me := s.subset (.head _); rcases mem_append.1 m with m | m <;> obtain ⟨y, p, rfl⟩ := mem_map.1 m
    · obtain ⟨r1, r2, -, w, r3, r4, r5⟩ := R me p; obtain ⟨z, z1, z2, z3⟩ := hit_un L (s.subset v) h
      have := (L.hit _ _ r1 r2 w (mem_flatMap.2 ⟨_, me, r3⟩) r5).1 z (mem_flatMap.2 ⟨_, s.subset v, z1⟩) z3; have := ev_ht s u v; omega
    · exact L.late s _ (c0_rows ▸ mem_map_of_mem (coin_sub.subset p)) u v (contains_iff_mem.1 h)
  · rcases fnd_cases m with ⟨d, p, y, q, rfl⟩ | ⟨i, p, -⟩
    · have p := s.subset (.tail _ p); obtain ⟨r1, r2, -, w, r3, -, r5⟩ := R p q; obtain ⟨z, z1, -, z3⟩ := hit_un L (s.subset (.head _)) h; obtain ⟨z', y1, -, y3⟩ := hit_un L (s.subset (.tail _ v)) g
      exact rel_of_pairwise_cons ((pairwise_flatMap.1 (L.hit _ _ r1 r2 w (mem_flatMap.2 ⟨_, p, r3⟩) r5).2).2.sublist s.sublist) v _ z1 _ y1 ⟨z3, y3⟩
    · rw [p] at h g; exact rel_of_pairwise_cons ((pairwise_flatMap.1 L.ins).2.sublist s.sublist) v _ (contains_iff_mem.1 h) _ (contains_iff_mem.1 g) rfl
theorem tie : HushGames.Tie (N := net S) (fK S k) (hX S) k (evs (N := net S) c) := by
  have C := clean dn L kc
  refine ⟨fun e m => ?_, fun {e l} s x m => ?_⟩
  · simp only [fK, map_append, map_map]; refine congrArg (· ++ _) (congrArg _ (filter_eq_self.2 fun y u => ?_)); obtain ⟨l, s⟩ := split_mem m; obtain ⟨_, _, s', -, rfl⟩ := ev_split s
    rw [nfIn_eq, Bool.not_eq_true', any_eq_false]; intro t v h; obtain ⟨b, v, w⟩ := mem_flatMap.1 v; obtain ⟨r, v⟩ := split_mem v
    obtain ⟨x, p, q⟩ := ((L.blk (v.trans ((suffix_cons ..).trans s'))).2.1 t).1 w
    have := C.late s _ (mem_append_left _ (mem_map_of_mem u)) (r, b, x) (.tail _ (mem_append_right _ (mem_evs.2 ⟨v, p⟩))); simp [hX, nI, show x.body = _ from q, h] at this
  · have s1 := (suffix_cons ..).trans s; obtain ⟨_, _, s', t', el⟩ := ev_split s; show hit S k _ _ _ _ = _; unfold hit
    rcases fnd_cases m with ⟨d, p, y, q, rfl⟩ | ⟨i, p, q, r, t⟩
    · refine (if_neg (by simp [nI])).trans (congrArg (Option.any · e.2.2.body) (funext fun t => Bool.eq_iff_iff.2 ?_)); simp only [any_eq_true, nfIn_eq, Bool.and_eq_true, beq_iff_eq, mem_singleton, exists_eq_left]
      refine ⟨fun ⟨b, v, x, w, y', u, e1, e2⟩ => ?_, fun h => ⟨d.2.1, ?_, d.2.2, (mem_evs.1 (s1.subset p)).2, y, (L.blk (mem_evs.1 (s1.subset p)).1).1 ▸ q, rfl, h⟩⟩
      · obtain ⟨r, v⟩ := split_mem v; have v := v.trans s'; rw [(L.blk v).1] at u
        have := nd_inj C.nd (mem_fnd.2 ⟨(r, b, x), mem_evs.2 ⟨v, w⟩, mem_append_left _ (mem_map_of_mem u)⟩) (fnd_mono s1.subset m) e1
        exact Sum.inl.inj (congrArg (·.2) this) ▸ e2
      · subst el; rcases mem_append.1 p with p | p; obtain ⟨_, -, rfl⟩ := mem_map.1 (mem_reverse.1 p); exact .head _; exact .tail _ ((mem_evs.1 p).1.subset (.head _))
    · rw [if_pos (by simpa using r), p, q, (L.tag _ (coin_in (t.imp fun _ ⟨u, v⟩ => ⟨s1.subset u, v⟩))).1]; rfl
include kc'
theorem bind {e e' y y'} (m : e ∈ evs (N := net S) c) (u : y ∈ raw S k e.1.length e.2.2) (m' : e' ∈ evs (N := net S) c) (u' : y' ∈ raw S k' e'.1.length e'.2.2) (h : y.nt.cm S.o = y'.nt.cm S.o) :
    k.au = k'.au ∧ mkG S k y = mkG S k' y' ∧ y.nt.v = y'.nt.v := by
  obtain ⟨p, q, -⟩ := raw_ok dn L kc m u; obtain ⟨p', q', -⟩ := raw_ok dn L kc' m' u'; simp only [HN.calls, openC, keyC, append_subset, cons_subset] at q q'; have n := @NC.args _ _ _ _ L.cx.nc
  obtain ⟨e1, e2, e3⟩ := L.cx.cm q.1.1.1 q'.1.1.1 h; have e4 := (n q.1.1.2.1 q'.1.1.2.1 e1).2; simp only [cons.injEq, and_true] at e4
  have e5 := p.symm.trans (e4.2.trans p'); simp only [PK.pk, LedgerRules.ChainCircuits.u, L.cx.ok.on] at e5; have e5 := (n q.1.1.2.2.1 q'.1.1.2.2.1 e5).2; simp only [cons.injEq, and_true] at e5
  have e6 := (cons.inj (n q.1.2.2.1 q'.1.2.2.1 e5.2).2).1
  exact ⟨(cons.inj (n q.1.2.1 q'.1.2.1 e5.1).2).1, by rw [mkG, mkG, PK.mkk, PK.mkk, e5.1, e6, show y.nt.rcm = _ from e4.1, show y.nt.psi = _ from e2]; rfl, e3⟩
theorem apart (nl : NC S.net.H (zero S.o) (a.B.map toW)) (A : Apart S k k') {x x'} (m : x ∈ fnd (N := net S) (fK S k) (evs (N := net S) c)) (m' : x' ∈ fnd (N := net S) (fK S k') (evs (N := net S) c)) : x.1.id ≠ x'.1.id := fun h => by
  rcases fnd_cases m with ⟨d, p, y, q, rfl⟩ | ⟨i, -, q, -, t⟩ <;> rcases fnd_cases m' with ⟨d', p', y', q', rfl⟩ | ⟨i', -, q', -, t'⟩
  · exact A.1 (bind dn L kc kc' p (nt_raw q) p' (nt_raw q') h).1
  · exact (L.tag _ (coin_in t')).2 _ ((show y.nt.cm S.o = _ from h.trans q') ▸ (raw_ok dn L kc p (nt_raw q)).2.2.1)
  · exact (L.tag _ (coin_in t)).2 _ ((show y'.nt.cm S.o = _ from h.symm.trans q) ▸ (raw_ok dn L kc' p' (nt_raw q')).2.2.1)
  · have : i = i' := by rw [← (L.tag _ (coin_in t)).1, ← q, h, q', (L.tag _ (coin_in t')).1]
    subst this; have n := L.ids
    obtain ⟨e, e1, r, e2, e3, rfl⟩ := t; obtain ⟨f, f1, s, f2, f3, f4⟩ := t'
    simp only [c0_rows, ← map_flatMap] at n
    cases nd_inj n (mem_flatMap.2 ⟨f, f1, coin_sub.subset (mem_filter.2 ⟨f2, f3⟩)⟩) (mem_flatMap.2 ⟨e, e1, coin_sub.subset (mem_filter.2 ⟨e2, e3⟩)⟩) f4
    obtain ⟨-, z, z1, z2⟩ := coin_own e3; obtain ⟨-, w, w1, w2⟩ := coin_own f3
    exact A.2 z z1 w w1 (cons.inj (nl.args (mem_map_of_mem (kc.B (mem_flatMap.2 ⟨z, Option.mem_toList.2 z1, mem_flatMap.2 ⟨e, e1, mem_map_of_mem e2⟩⟩)))
      (mem_map_of_mem (kc'.B (mem_flatMap.2 ⟨w, Option.mem_toList.2 w1, mem_flatMap.2 ⟨e, e1, mem_map_of_mem e2⟩⟩))) (W4.toNat_inj (z2.symm.trans w2))).2).1
end LedgerRules.HushGames.OnceLinks
