import ClearCoins.Proofs.GrabParts
import ClearCoins.Proofs.ClearSideTests
/-! Coins, routes and balance along a chain that V takes. -/
set_option linter.deprecated false
namespace ByteValidator.ClearSideFacts
open LedgerBytes ExecLedger
def all (ch : Chain) : List ((Str × ℕ) × Str) := ch.moves.flatMap fun u => (u.2.coins u.1).zip u.2.out
def Of (ch : Chain) (i : Str) (v : ℕ) (a : Str) : Prop := ∃ k ∈ all ch, k.1 = (i, v) ∧ k.2.drop 20 = a
variable {c : Cfg} {ch ch' : Chain} {bs bs' : List Str} {l l' : List (ℕ × Str)} {X : Type} {M : Mods X} {nf : Nets X} {g : Log} {r : Coin}
variable (c ch bs l) in
def Fact (z : Form × Signed) (u : Move) : Prop := ∃ y, Took c (Of ch) y ∧ (y.1.f.n, y.2.ev) ∈ l ∧ ∃ b ∈ bs, Seen b y (z, u)
theorem Of.mono (h : ch.moves ⊆ ch'.moves) {i v a} : Of ch i v a → Of ch' i v a := .imp fun _ => .imp_left fun m =>
  List.mem_flatMap.2 ((List.mem_flatMap.1 m).imp fun _ => .imp_left (@h _))
theorem Fact.mono (h : ch.moves ⊆ ch'.moves) (p : bs ⊆ bs') (q : l ⊆ l') {z u} : Fact c ch bs l z u → Fact c ch' bs' l' z u := .imp fun _ => .imp
  (.imp_right (.imp_right (.imp_right (.imp fun _ => .imp_left (.imp fun _ _ => .mono h))))) (.imp (@q _) (.imp fun _ => .imp_left (@p _)))
theorem made_of {y} {u : Move} (h : (y, u) ∈ ch.moves) : Made (Of ch) (h32 (u.calls.headD [])) (if u.ids = [] then y else 0) u.out := fun o m => by
  refine ⟨(_, o.1), List.mem_flatMap.2 ⟨_, h, ?_⟩, rfl, rfl⟩
  show _ ∈ (u.coins y).zip u.out
  rw [← List.zipIdx_map_fst 0 u.out, Move.coins, List.zip_map']
  exact List.mem_map_of_mem m
attribute [local irreducible] H frame Made in
theorem own (cs : ColsI) (bs) : ∀ {v ch}, after M c nf g r bs = some v → parse c bs = some ch → (v.s.len = bs.length ∧ ch.len = bs.length) ∧ In (Of ch) v.m.coins ∧
    ∃ l ∈ evs c bs, (∀ u ∈ ch.moves, u.2.ids = [] ∨ ∃ z ∈ ch.txs, Fact c ch bs l z u.2) ∧ ∀ z ∈ ch.txs, ∃ u ∈ ch.moves, Fact c ch bs l z u.2 := by
  have B := @Option.bind_eq_some_iff
  induction bs using List.reverseRecOn with
  | nil =>
    rintro v _ a ⟨⟩
    rw [after_nil, VS.init, Option.ite_none_right_eq_some] at a
    obtain ⟨_, e, rfl⟩ := Option.map_eq_some_iff.1 a.2
    exact ⟨⟨(init_ok e).2.len, rfl⟩, fun _ _ h => by simp [MS.init] at h, [], rfl, nofun, nofun⟩
  | append_singleton bs b ih =>
    intro v' ch' a p
    rw [after_snoc] at a
    obtain ⟨v, a, e⟩ := B.1 a
    rw [parse, List.foldlM_append] at p
    obtain ⟨ch, p, q⟩ := B.1 p
    obtain ⟨⟨n1, n2⟩, i, l, el, f1, f2⟩ := ih a p
    replace e : v.step M c nf g b = .ok v' := by revert e; cases v.step M c nf g b <;> rintro ⟨⟩; rfl
    simp only [VS.step, bind_ok, orE_ok, pure_ok] at e
    obtain ⟨⟨s, k⟩, e, -, -, m, x, _, -, -, -, rfl⟩ := e
    obtain ⟨x1, x2⟩ := more_own _ _ _ _ _ _ _ _ _ _ x
    obtain ⟨tx, ms, c1, c2, c3, c4⟩ := cs _ _ _ _ _ _ _ e x1
    obtain ⟨_, q, ⟨⟩⟩ := B.1 q
    obtain ⟨_, -, q1⟩ := B.1 q; obtain ⟨_, -, q2⟩ := B.1 q1; obtain ⟨_, q3, ⟨⟩⟩ := B.1 q2
    cases (n2.trans n1.symm ▸ q3).symm.trans c1
    clear q q1 q2
    generalize hc : Chain.mk .. = ch'
    have t : ch'.txs = ch.txs ++ tx := hc ▸ rfl
    have w : ch'.moves = ch.moves ++ _ := (congrArg Chain.moves hc).symm
    have sb : ch.moves ⊆ ch'.moves := w ▸ List.subset_append_left _ _
    have nw : ∀ u ∈ ms ++ [_], (_, u) ∈ ch'.moves := fun u h => w ▸ List.mem_append_right _ (List.mem_map_of_mem h)
    obtain ⟨j, tk⟩ := x2 (Of ch') (fun a z h => (i a z h).mono sb) (fun y h => by
      obtain ⟨z, h, ⟨-, -, o, -⟩, -, -, -, u⟩ := f2l c4 y h
      have := made_of (nw _ (List.mem_append_left _ (List.of_mem_zip h).2))
      rw [u] at this
      simp only [← o, List.length_eq_zero_iff]; exact this) (by have := made_of (nw _ (List.mem_append_right _ (.head _))); rwa [if_pos rfl] at this)
    have f : ∀ z ∈ tx.zip ms, Fact c ch' (bs ++ [b]) (l ++ _) z.1 z.2 := fun z h => (f2r c4 z h).imp fun y u =>
      ⟨tk y u.1, List.mem_append_right _ (List.mem_map_of_mem (f := fun y : Mined × Ext => (y.1.f.n, y.2.ev)) u.1), b, by simp, u.2⟩
    have o := fun z u => Fact.mono (c := c) (z := z) (u := u) sb (List.subset_append_left bs [b]) (List.subset_append_left l ((k.ys.zip k.xs).map fun y => (y.1.f.n, y.2.ev)))
    refine ⟨⟨?_, by rw [← hc, List.length_append, ← n2]; rfl⟩, j, l ++ (k.ys.zip k.xs).map fun y => (y.1.f.n, y.2.ev), ?_, fun u h => ?_, fun z h => ?_⟩
    · simp only [LS.step, bind, B, pure, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl, -⟩ := e
      exact (congrArg (· + 1) n1).trans (by simp)
    · obtain ⟨L, e1, rfl⟩ := Option.map_eq_some_iff.1 el
      rw [n1] at c3
      simp only [Option.mem_def, evs, List.zipIdx_append, Nat.zero_add, List.mapM_append, e1, List.zipIdx_singleton, List.mapM_cons, List.mapM_nil, c3]
      simp
    · rcases List.mem_append.1 (w ▸ h) with h | h
      · exact (f1 u h).imp_right (.imp fun _ => .imp (t ▸ List.mem_append_left _) (o _ _))
      obtain ⟨u, h', rfl⟩ := List.mem_map.1 h
      rcases List.mem_append.1 h' with h | h
      · obtain ⟨z, y, rfl⟩ := List.mem_map.1 ((List.map_snd_zip c2.ge).symm ▸ h : u ∈ (tx.zip ms).map Prod.snd)
        exact .inr ⟨_, t ▸ List.mem_append_right _ (List.of_mem_zip y).1, f z y⟩
      · exact .inl (List.mem_singleton.1 h ▸ rfl)
    · rcases List.mem_append.1 (t ▸ h) with h | h
      · exact (f2 z h).imp fun _ => .imp (@sb _) (o _ _)
      obtain ⟨z, y, rfl⟩ := List.mem_map.1 ((List.map_fst_zip c2.le).symm ▸ h : z ∈ (tx.zip ms).map Prod.fst)
      exact ⟨_, nw _ (List.mem_append_left _ (List.of_mem_zip y).2), f z y⟩
theorem chunks_len (w) : ∀ n s, (chunks w n s).length = n
  | 0, _ => rfl
  | n + 1, _ => congrArg (· + 1) (chunks_len w n _)
theorem chunks_mem {w} : ∀ {n s e}, e ∈ chunks w n s → ∃ j < n, e = (s.drop (w * j)).take w
  | _ + 1, _, _, .head _ => ⟨0, by omega, rfl⟩
  | _ + 1, _, _, .tail _ h => let ⟨j, l, e⟩ := chunks_mem h; ⟨j + 1, by omega, by rw [e, List.drop_drop, Nat.mul_succ, Nat.add_comm]⟩
theorem even (h : ∀ z ∈ ch.txs, ∃ u ∈ ch.moves, Fact c ch bs l z u.2) : ch.Even := fun z m => by
  obtain ⟨u, m, y, ⟨-, -, -, vs, a, e⟩, -, -, -, ⟨-, v, -⟩, -, -, -, w⟩ := h z m
  have n := a.length_eq
  rw [List.length_zip, chunks_len, min_self] at n
  refine ⟨u, m, by rw [show u.2 = _ from w]; rfl, y.1.ids.zip vs, fun p x => ?_, by rw [show u.2 = _ from w, List.map_fst_zip n.le], ?_⟩
  · obtain ⟨i, l, rfl⟩ := List.getElem_of_mem x
    rw [List.length_zip] at l
    obtain ⟨k, x, e, -⟩ := a.get (i := i) (by simp [chunks_len]; omega) (by omega)
    obtain ⟨u, m, x⟩ := List.mem_flatMap.1 x
    exact List.mem_flatMap.2 ⟨u, m, by simpa [e] using (List.of_mem_zip x).1⟩
  · rw [List.map_snd_zip n.ge, show z.2.vbal = _ from v, ← e, show u.2 = _ from w, Move.coins, List.map_map]
    nth_rw 1 [← List.zipIdx_map_fst 0 (outs y), List.map_map]; rfl
variable {K1 : Str → Prop} (s1 : No nmf K1)
include s1
theorem tq_inj {i i'} {d d' : Str} (a : K1 (tqc i d)) (b : K1 (tqc i' d')) (e : h32 (tqc i d) = h32 (tqc i' d')) (h : i < 8 ∧ i' < 8 := by decide)
    (l : d.length < 2 ^ 40 ∧ d'.length < 2 ^ 40 := by simp [h32]; omega) : i = i' ∧ d = d' :=
  let ⟨x, y⟩ := frame_inj (by omega) (by omega) (s1.c32 a b e); ⟨by omega, y (by omega)⟩
/-- A robbed coin went by the ring of its account. -/
theorem rob {N : Claims} {C} (ok : c.Ok) (ft : N.Fits) (nd : (made ch.moves).Nodup) (el : l ∈ evs c bs) (f : ∀ u ∈ ch.moves, u.2.ids = [] ∨ ∃ z ∈ ch.txs, Fact c ch bs l z u.2)
    (k1 : ∀ s, N.Clear c bs s → K1 s) : N.Grab c bs ch C → ∃ a ∈ N.accts, ∃ z ∈ ch.txs, ∃ hd D2 : Str, hd.length = 44 ∧ D2.length = 64 ∧
      let D := two 14 3 D2 (H a.po); let B := two 13 z.1.n hd (H D); (∀ s ∈ [D, B, two 12 0 (H B) []], N.Clear c bs s) ∧ z.1.as[0]? = some (name (H B)) ∧
      ∃ dirty : List ℕ, dirty.length < a.t ∧ ∀ p < 16, p ∈ dirty ∨ a.pl p = .pad ∨ ∃ Y r, a.pl p = .key Y r ∧ C Y z.2.m := by
  rintro ⟨a, o, x, sy, op, u, um, k, km, aw, v, vm, id, ns, dd⟩
  obtain ⟨z, zm, y, ⟨t1, t2, t3, vs, t4, -⟩, ev, b, bm, ⟨f1, -, f2, f3⟩, ⟨n1, n2⟩, sg, ln, w⟩ := (f v vm).resolve_left (List.ne_nil_of_mem id)
  dsimp only at f1 f2 w
  rw [w] at id ns dd
  dsimp only at id
  have n0 := List.length_pos_of_mem id
  rw [← List.map_fst_zip (chunks_len 64 y.1.ids.length (y.2.ev.drop (y.2.ev.length - 64 * y.1.ids.length))).ge] at id
  obtain ⟨⟨i, e⟩, m, ei⟩ := List.mem_map.1 id
  obtain ⟨_, -, k', km', e1, e2⟩ := f2l t4 _ m
  obtain rfl : k' = k := List.inj_on_of_nodup_map (f := (·.1.1)) (l := all ch) (by
    rwa [all, List.map_flatMap, List.flatMap_congr (g := fun u => (u.2.coins u.1).map (·.1)) fun u _ => by
      rw [show (fun k : (Str × ℕ) × Str => k.1.1) = Prod.fst ∘ Prod.fst from rfl, ← List.map_map, List.map_fst_zip (by simp [Move.coins])]])
    km' (List.mem_flatMap.2 ⟨u, um, km⟩) ((congrArg Prod.fst e1).trans ei)
  obtain ⟨j, jl, rfl⟩ := chunks_mem (List.of_mem_zip m).2
  have E : ∀ s ∈ evc c y.1.f.n y.2.ev (y.1.ids.length - j), N.Clear c bs s := fun s h => .inl ⟨l, el, _, ev, _, by omega, h⟩
  have A := fun s h => k1 s (.inr ⟨a, o, x, sy, op, h⟩)
  obtain ⟨am, om⟩ := List.of_mem_zip op.1
  obtain ⟨o1, o2, -⟩ := ft.1 o om
  have a1 := (ft.2.2.2 a am).2.2.1
  have p1 := ok.1
  replace aw := e2.symm.trans aw
  simp only [List.drop_drop, List.take_take, List.drop_take, show y.2.ev.length - 64 * y.1.ids.length + 64 * j = y.2.ev.length - 64 * (y.1.ids.length - j) by omega] at aw
  simp only [evc, List.forall_mem_cons, List.drop_zero] at E A
  obtain ⟨E1, E2, E3, E4, E5, E6, E7, E8, -⟩ := E
  obtain ⟨r | r | r, q⟩ := t1 (mt n2 n0.ne')
  · exact absurd (q.1 r) n0.ne'
  · rw [if_pos r] at aw ln
    have h := (List.append_inj (tq_inj s1 (k1 _ E7) A.2.2.2.1 aw).2 (by simp [h32])).1
    have d : x ≠ tqc 5 a.bl := by rintro rfl; exact absurd (tq_inj s1 (k1 _ E4) A.1 h).1 (by decide)
    obtain rfl : x = _ := (List.mem_pair.1 op.2.1).resolve_right d
    have kd := (List.append_inj' (tq_inj s1 (k1 _ E4) A.1 h).2 (by simp; omega)).2
    refine ⟨a, am, z, zm, _, _, ?_, ?_, by rw [← kd, f1]; simp only [List.forall_mem_cons]; exact ⟨E1, E2, E3, nofun⟩, by rw [← kd, f1, f3, ← t2 r]; rfl, dd.resolve_left d⟩ <;>
      simp <;> omega
  · rw [if_neg (by omega), if_pos r] at aw
    have h0 := (List.append_inj' (tq_inj s1 (k1 _ E8) A.2.2.2.1 aw).2 (by simp [h32])).2
    have d : sy ≠ tqc 5 o.nk := by rintro rfl; exact absurd (tq_inj s1 (k1 _ E5) A.2.1 h0).1 (by decide)
    obtain rfl : sy = _ := (List.mem_pair.1 op.2.2).resolve_right d
    have h := (List.append_inj' (tq_inj s1 (k1 _ E5) A.2.1 h0).2 (by simp [h32])).2
    have t := t3 r
    rw [if_pos r, ← f2, show y.2.ev.take 32 = (y.2.ev.take 64).take 32 by rw [List.take_take]; rfl, (List.cons.inj (tq_inj s1 (k1 _ E6) A.2.2.1 h).2).2] at t
    obtain ⟨s, m, i, e⟩ := sg r
    exact (ns.resolve_left d b bm s m i (e ▸ t :)).elim
end ByteValidator.ClearSideFacts
#print axioms ByteValidator.ClearSideFacts.rob
#print axioms ByteValidator.ClearSideFacts.own
