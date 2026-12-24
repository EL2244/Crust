import Proofs.WireCompleteness
import Proofs.SharedCompleteness
import LedgerSpec.PrunedValidator
/-! The frontier gives the tree; the two ticks agree; block reads a view through four things. -/
set_option linter.deprecated false
namespace PrimeDesign.PrunedValidator
variable {c : Cfg} {E : Env} {acc : W → W → Str → Bool} {C : Ev → Prop}
abbrev A : Ev → Prop := fun _ => True
theorem okh {t l} : Ok E A (h t l) (E.H (t, l)) := ok_h.mpr ⟨trivial, rfl⟩
/-- p is the frontier of l, not yet full. -/
def Rp (E : Env) (C : Ev → Prop) : Nat → List W → List (Option W) → Prop
  | _, l, [] => l = []
  | 0, _, _ => False
  | n + 1, l, none :: p => l ≠ [] ∧ Rp E C n l p
  | n + 1, l, some w :: p => ∃ a b, l = a ++ b ∧ a.length = 2 ^ n ∧ Ok E C (SparseTrees.sparse .ys n a) w ∧ Rp E C n b p
def Rep (E : Env) (C : Ev → Prop) (n : Nat) (l : List W) : Fr → Prop | .inl p => Rp E C n l p | .inr w => 2 ^ n ≤ l.length ∧ Ok E C (SparseTrees.sparse .ys n l) w
theorem Rp.lt : ∀ {n l p}, Rp E C n l p → l.length < 2 ^ n ∧ p.length ≤ n
  | n, _, [], h => by rw [Rp] at h; subst h; exact ⟨Nat.two_pow_pos _, Nat.zero_le _⟩
  | n + 1, _, none :: _, h => by have := h.2.lt; simp only [List.length_cons]; omega
  | n + 1, _, some _ :: _, ⟨_, _, e, h1, _, h⟩ => by have := h.lt; simp only [e, List.length_cons, List.length_append]; omega
theorem node {n} {a b : List W} {x y w} (h0 : a ≠ []) (h1 : a.length = 2 ^ n ∨ a.length ≤ 2 ^ n ∧ b = []) (h2 : Ok E C (SparseTrees.sparse .ys n a) x)
    (h3 : Ok E C (SparseTrees.sparse .ys n b) y) (h4 : Ok E C (h .ys [x, y]) w) : Ok E C (SparseTrees.sparse .ys (n + 1) (a ++ b)) w := by
  have e : (a ++ b).take (2 ^ n) = a ∧ (a ++ b).drop (2 ^ n) = b := by
    rcases h1 with h | ⟨h, rfl⟩
    · exact ⟨List.take_left' h, List.drop_left' h⟩
    · rw [List.append_nil]; exact ⟨List.take_of_length_le h, List.drop_of_length_le h⟩
  obtain ⟨z, a, rfl⟩ := List.exists_cons_of_ne_nil h0
  rw [List.cons_append] at e ⊢; simp only [SparseTrees.sparse]; rw [e.1, e.2]
  exact ok_bind.mpr ⟨x, h2, ok_bind.mpr ⟨y, h3, h4⟩⟩
theorem pos {n} {a : List W} (h1 : a.length = 2 ^ n) : a ≠ [] := List.length_pos_iff.mp (h1 ▸ Nat.two_pow_pos _)
theorem push_ok {x} : ∀ {n l p}, Rp E A n l p → ∃ f, Ok E A (push x n p) f ∧ Rep E A n (l ++ [x]) f
  | 0, l, p, h => by
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by have := h.lt.1; omega)
    exact ⟨_, ok_pure.mpr rfl, Nat.le_refl _, ok_pure.mpr rfl⟩
  | n + 1, l, p, h => by
    have key : p.headD none = none → Rp E A n l p.tail → ∃ f, Ok E A (push x (n + 1) p) f ∧ Rep E A (n + 1) (l ++ [x]) f := fun e k => by
      obtain ⟨r | u, h1, h2⟩ := push_ok (x := x) k
      · exact ⟨.inl (none :: r), ok_bind.mpr ⟨_, h1, by rw [e]; exact ok_pure.mpr rfl⟩, by simp, h2⟩
      · have := k.lt.1; have := h2.1
        exact ⟨.inl [some u], ok_bind.mpr ⟨_, h1, by rw [e]; exact ok_pure.mpr rfl⟩, _, [], (List.append_nil _).symm, by simp at *; omega, h2.2, by rw [Rp]⟩
    match p, h with
    | [], h => exact key rfl (by rw [List.tail_nil, Rp]; exact h)
    | none :: p, h => exact key rfl h.2
    | some w :: p, ⟨a, b, e, k1, k2, k⟩ =>
      obtain ⟨r | u, h1, h2⟩ := push_ok (x := x) k <;> rw [e, List.append_assoc]
      · exact ⟨_, ok_bind.mpr ⟨_, h1, ok_pure.mpr rfl⟩, a, _, rfl, k1, k2, h2⟩
      · exact ⟨_, ok_bind.mpr ⟨_, h1, ok_bind.mpr ⟨_, okh, ok_pure.mpr rfl⟩⟩, by have := h2.1; rw [List.length_append]; omega, node (pos k1) (.inl k1) k2 h2.2 okh⟩
theorem sparse_take {t : Tag} : ∀ (d : Nat) (l : List W), SparseTrees.sparse t d (l.take (2 ^ d)) = SparseTrees.sparse t d l
  | d, [] => by rw [List.take_nil]
  | 0, _ :: _ => rfl
  | d + 1, x :: l => by
    obtain ⟨k, hk⟩ : ∃ k, 2 ^ (d + 1) = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (Nat.two_pow_pos _)).symm⟩
    have e : (x :: l).take (2 ^ (d + 1)) = x :: l.take k := by rw [hk]; rfl
    rw [e]; simp only [SparseTrees.sparse]; rw [← e, List.take_take, List.drop_take, Nat.min_eq_left (by omega), show 2 ^ (d + 1) - 2 ^ d = 2 ^ d by omega, sparse_take d (List.drop _ _)]
theorem add_ok {x l} : ∀ {f}, Rep E A c.dj l f → ∃ g, Ok E A (add c x f) (x, g) ∧ Rep E A c.dj (l ++ [x]) g
  | .inl _, h => let ⟨g, a, b⟩ := push_ok h; ⟨g, ok_bind.mpr ⟨g, a, ok_pure.mpr rfl⟩, b⟩
  | .inr _, h => ⟨_, ok_pure.mpr rfl, by have := h.1; rw [List.length_append]; omega,
    by rw [← sparse_take, List.take_append_of_le_length h.1, sparse_take]; exact h.2⟩
theorem fold_ok : ∀ {n l p}, Rp E A n l p → ∃ r, Ok E A (p.foldrM (fun o r => h .ys (o.elim [r, E.H (.em, [])] ([·, r]))) (E.H (.em, []))) r ∧ Ok E A (SparseTrees.sparse .ys n l) r
  | n, _, [], k => by rw [Rp] at k; subst k; exact ⟨_, ok_pure.mpr rfl, SparseTrees.sparse_nil _ _ ▸ okh⟩
  | n + 1, l, none :: _, k => let ⟨r, a, b⟩ := fold_ok k.2
    ⟨_, by rw [List.foldrM_cons]; exact ok_bind.mpr ⟨r, a, okh⟩, List.append_nil l ▸ node k.1 (.inr ⟨Nat.le_of_lt k.2.lt.1, rfl⟩) b (SparseTrees.sparse_nil _ _ ▸ okh) okh⟩
  | n + 1, _, some _ :: _, ⟨_, _, e, k1, k2, k⟩ => let ⟨r, a, b⟩ := fold_ok k
    ⟨_, by rw [List.foldrM_cons]; exact ok_bind.mpr ⟨r, a, okh⟩, e ▸ node (pos k1) (.inl k1) k2 b okh⟩
theorem root_ok {n l} : ∀ {f}, Rep E A n l f → ∃ r, Ok E A (root f) r ∧ Ok E A (SparseTrees.sparse .ys n l) r
  | .inl _, k => let ⟨r, a, b⟩ := fold_ok k; ⟨r, ok_bind.mpr ⟨_, okh, a⟩, b⟩
  | .inr w, k => ⟨w, ok_pure.mpr rfl, k.2⟩
theorem c_push {x} : ∀ {n p}, Cost E (push x n p) n
  | 0, _ => .pure
  | n + 1, _ => c_push.bind fun _ _ => by split; exact Cost.pure.le; exact Cost.h.bind fun _ _ => .pure; exact Cost.pure.le
theorem c_add {x} : ∀ {f}, Cost E (add c x f) c.dj | .inl _ => c_push.bind (m := 0) fun _ _ => .pure | .inr _ => Cost.pure.le
theorem c_fold {e : W} : ∀ {p : List (Option W)}, Cost E (p.foldrM (fun o r => h .ys (o.elim [r, e] ([·, r]))) e) p.length
  | [] => .pure | _ :: _ => by rw [List.foldrM_cons]; exact c_fold.bind fun _ _ => .h
theorem c_root {l} : ∀ {f}, Rep E A c.dj l f → Cost E (root f) (c.dj + 1)
  | .inl _, k => (Cost.h.bind fun _ _ => c_fold).le (by have := k.lt.2; omega) | .inr _, _ => Cost.pure.le
theorem sts_ok {y} : ∀ (l : List (W × List W)) {a q f}, Rep E A c.dj q f → ∃ b r g,
    Ok E A (l.foldlM (fun t x => do let a ← h .st [t.1, num y, x.1]; pure (a, t.2 ++ [a])) (a, q)) (b, r) ∧
    Ok E A (l.foldlM (fun t x => do add c (← h .st [t.1, num y, x.1]) t.2) (a, f)) (b, g) ∧ Rep E A c.dj r g ∧
    Cost E (l.foldlM (fun t x => do add c (← h .st [t.1, num y, x.1]) t.2) (a, f)) (l.length * (c.dj + 1))
  | [], _, _, _, k => ⟨_, _, _, ok_pure.mpr rfl, ok_pure.mpr rfl, k, Cost.pure.le⟩
  | x :: l, a, _, f, k => by
    obtain ⟨g, h1, h2⟩ := add_ok (x := E.H (.st, [a, num y, x.1])) k
    obtain ⟨b, r, g', h3, h4, h5, h6⟩ := sts_ok l h2
    have h7 : Ok E A (h .st [a, num y, x.1] >>= (add c · f)) _ := ok_bind.mpr ⟨_, okh, h1⟩
    refine ⟨b, r, g', ok_foldlM_cons.mpr ⟨_, ok_bind.mpr ⟨_, okh, ok_pure.mpr rfl⟩, h3⟩, ok_foldlM_cons.mpr ⟨_, h7, h4⟩, h5, ?_⟩
    rw [List.foldlM_cons, List.length_cons, Nat.succ_mul]
    exact ((Cost.h.bind fun _ _ => c_add).bind fun _ e => by cases e.symm.trans h7.1; exact h6).le
/-- The two ticks. -/
theorem tick_ok {s : FileHist.St} {f sn ht} (l) (k : Rep E A c.dj s.pos f) : (c.ep ht ≤ c.emax → ∃ z p, Ok E A (FileHist.tick c s ht l) z ∧ Ok E A (tick c ⟨s.a, s.lo, f, s.words, sn⟩ ht l) p ∧
      p.a = z.a ∧ p.lo = z.lo ∧ Rep E A c.dj z.pos p.fr ∧ p.words = l.flatMap (·.2) ∧ z.seen = p.seen ++ s.seen ∧ (∀ x ∈ p.seen, x.1 ≤ c.ep (ht + 1)) ∧
      p.seen.length ≤ 2 ∧ z.words = if c.ep ht < c.ep (ht + 1) then [] else s.words ++ p.words) ∧ ((s.words ++ l.flatMap (·.2)).length ≤ 2 ^ 60 →
    Cost E (tick c ⟨s.a, s.lo, f, s.words, sn⟩ ht l) ((l.length + 3) * (c.dj + 1) + if c.ep ht < c.ep (ht + 1) then 130 * ((s.words ++ l.flatMap (·.2)).length + 2) else 0)) := by
  obtain ⟨b, r, g, h1, h2, h3, h4⟩ := sts_ok (y := c.ep ht) l (a := s.a) k
  obtain ⟨b', r', g', h5, h6, h7⟩ : ∃ b' r' g', Ok E A (if l = [] then pure (b, r) else do let b ← h .zb [← SparseTrees.sparse .ys c.dj r]; pure (b, r ++ [b])) (b', r') ∧
      Ok E A (if l = [] then pure (b, g) else do add c (← h .zb [← root g]) g) (b', g') ∧ Rep E A c.dj r' g' := by
    split
    · exact ⟨_, _, _, ok_pure.mpr rfl, ok_pure.mpr rfl, h3⟩
    · obtain ⟨w, a1, a2⟩ := root_ok h3
      obtain ⟨g', a3, a4⟩ := add_ok h3
      exact ⟨_, _, _, ok_bind.mpr ⟨_, a2, ok_bind.mpr ⟨_, okh, ok_pure.mpr rfl⟩⟩, ok_bind.mpr ⟨_, a1, ok_bind.mpr ⟨_, okh, a3⟩⟩, a4⟩
  have mono : c.ep ht ≤ c.ep (ht + 1) := BuilderHist.ep_mono (Nat.le_succ _)
  refine ⟨fun he => ?_, fun hm => ?_⟩
  · by_cases sm : c.ep ht < c.ep (ht + 1)
    · obtain ⟨fl, a1⟩ := Option.isSome_iff_exists.mp (SparseTrees.file_runs (E := E) (l := s.words ++ l.flatMap (·.2)))
      have a2 : Ok E A (FileHist.shut c b' (c.ep ht) fl s.lo) _ := ok_bind.mpr ⟨(), ok_need.mpr he, okh⟩
      obtain ⟨g, a3, a4⟩ := add_ok (c := c) (E := E) (l := []) (f := .inl []) (by rw [Rep, Rp])
      refine ⟨_, _, ok_bind.mpr ⟨_, h1, ok_bind.mpr ⟨_, h5, ok_ite.mpr (.inl ⟨sm, ok_bind.mpr ⟨_, ok_true.mpr a1, ok_bind.mpr ⟨_, a2, ok_bind.mpr ⟨_, okh, ok_pure.mpr rfl⟩⟩⟩⟩)⟩⟩,
        ok_bind.mpr ⟨_, h2, ok_bind.mpr ⟨_, h6, ok_ite.mpr (.inl ⟨sm, ok_bind.mpr ⟨_, ok_true.mpr a1, ok_bind.mpr ⟨_, a2, ok_bind.mpr ⟨_, okh,
          ok_bind.mpr ⟨_, a3, ok_pure.mpr rfl⟩⟩⟩⟩⟩)⟩⟩, rfl, rfl, a4, rfl, rfl, by simp; omega, Nat.le_refl _, (if_pos sm).symm⟩
    · exact ⟨_, _, ok_bind.mpr ⟨_, h1, ok_bind.mpr ⟨_, h5, ok_ite.mpr (.inr ⟨sm, ok_pure.mpr rfl⟩)⟩⟩,
        ok_bind.mpr ⟨_, h2, ok_bind.mpr ⟨_, h6, ok_ite.mpr (.inr ⟨sm, ok_pure.mpr rfl⟩)⟩⟩, rfl, rfl, h7, rfl, rfl, by simpa using mono, by simp, (if_neg sm).symm⟩
  · refine (h4.bind fun _ e => Cost.bind (n := c.dj + 1 + (1 + c.dj)) (m := c.dj + 1 + if c.ep ht < c.ep (ht + 1) then 130 * ((s.words ++ l.flatMap (·.2)).length + 2) else 0)
      ?_ fun _ _ => ?_).le (by rw [Nat.add_mul]; omega)
    · cases e.symm.trans h2.1; split; exact Cost.pure.le; exact (c_root h3).bind fun _ _ => Cost.h.bind fun _ _ => c_add
    · split
      · exact ((SparseTrees.cost_of (SparseTrees.file_tot hm)).bind fun _ _ => (Cost.need.bind fun _ _ => .h).bind fun _ _ => Cost.h.bind fun _ _ => c_add.bind fun _ _ => .pure).le
      · exact Cost.pure.le
def FrontierChain.ids (ch : Chain) : List W := ch.all.flatMap fun b => b.2.eff.ins.map (·.id)
/-- w refuses no more than v. -/
structure Le (c : Cfg) {H H' : Hist} (v : View H) (w : View H') : Prop where
  len : w.ch.len = v.ch.len
  win : ∀ b ∈ w.ch.bodies, c.ep v.ch.len ≤ c.ep b.1 + 1 → ∀ x ∈ b.2.words, ∃ u ∈ v.ch.bodies, c.ep u.1 = c.ep b.1 ∧ x ∈ u.2.words
  ids : FrontierChain.ids w.ch = FrontierChain.ids v.ch
  seen : ∀ a e, (H.seen v.st).find? (·.2 = a) = some e → c.ep v.ch.len ≤ e.1 + 1 → (H'.seen w.st).find? (·.2 = a) = some e
def next {H : Hist} (v : View H) (st : H.St) (t : List (Nat × Body)) (r : List ((W × W) × W × List W)) : View H :=
  ⟨st, ⟨v.ch.len + 1, v.ch.all ++ t⟩, v.owed ++ r.map (·.1), v.arch ++ [r.map (·.2)]⟩
theorem xfer {H H' : Hist} {v v' : View H} {w : View H'} {s} (L : Le c v w) (h1 : Ok E A (block c H acc v s) v') : c.ep v.ch.len ≤ c.emax ∧ ∃ t r st,
    v' = next v st t r ∧ Ok E A (H.tick v.st v.ch.len (r.map (·.2))) st ∧ ∀ st, Ok E A (H'.tick w.st w.ch.len (r.map (·.2))) st → Ok E A (block c H' acc w s) (next w st t r) := by
  simp only [block, ok_bind, ok_get, ok_need, ok_pure, ok_mapM] at h1 ⊢
  obtain ⟨txs, a0, ids, a1, _, ⟨a2, a3, a4, a5, a6, a7, a8, a9⟩, r, b1, st, b2, rfl⟩ := h1
  refine ⟨a9.1, _, r, st, rfl, b2, fun st' b3 => ⟨txs, a0, ids, a1, (), ?_, r, b1.imp fun x y k => ?_, st', b3, by rw [next, L.len]⟩⟩ <;> rw [L.len]
  · refine ⟨a2, a3, a4, a5, a6, fun b hb k x hx => let ⟨u, hu, e, m⟩ := L.win b hb k x hx; a7 u hu (e ▸ k) x m, ?_, a9⟩
    rw [List.flatMap_append] at a8 ⊢; rwa [show w.ch.all.flatMap _ = _ from L.ids]
  · simp only [stamp, ok_bind, ok_get, ok_need, ok_pure] at k ⊢
    obtain ⟨e, k1, n, k2, l, k3, Y, k4, _, k5, k6⟩ := k
    exact ⟨e, L.seen _ _ k1 (of_decide_eq_true k5.1).1, n, k2, l, k3, Y, k4, (), k5, k6⟩
def bare {H : Hist} (v : View H) : View H := { v with ch := ⟨v.ch.len, v.ch.all.map fun b => (b.1, { b.2 with eff := { b.2.eff with ins := [] } })⟩ }
theorem bare_bod {H : Hist} {v : View H} : (bare v).ch.bodies = v.ch.bodies.map fun b => (b.1, { b.2 with eff := { b.2.eff with ins := [] } }) := List.filter_map
theorem bare_ids {H : Hist} {v : View H} : FrontierChain.ids (bare v).ch = [] := by simp only [FrontierChain.ids, bare, List.flatMap_map]; simp
theorem bare_lite {H : Hist} {v : View H} (h : Lite c E C v v.arch) : Lite c E C (bare v) (bare v).arch := ⟨h.1, h.2.1, fun t x => (h.2.2 t x).trans (bare_bod ▸
  ⟨fun ⟨_, a, b⟩ => ⟨_, List.mem_map_of_mem a, b⟩, fun ⟨_, a, b⟩ => by obtain ⟨u, m, rfl⟩ := List.mem_map.mp a; exact ⟨u, m, b⟩⟩)⟩
def Fg (c : Cfg) (E : Env) (C : Ev → Prop) {H : Hist} (v : View H) : Prop := Lite c E C v v.arch ∧ (∀ t, t < v.arch.length → c.ep t ≤ c.emax) ∧
  ∀ b ∈ v.arch, (Blk.words b).length ≤ c.cap ∧ (b.length + 2) * 2 ^ c.lgE ≤ 2 ^ c.dj
theorem ontos {H : Hist} : ∀ {bs : List Str} {v v' : View H}, Fg c E C v → Ok E C (bs.foldlM (onto c H acc) v) v' → Fg c E C v'
  | [], _, _, I, h1 => ok_foldlM_nil.mp h1 ▸ I
  | _ :: _, v, _, I, h1 => by
    obtain ⟨u, h2, h3⟩ := ok_foldlM_cons.mp h1
    obtain ⟨_, e, k, _⟩ := block_two (v := bare v) h2
    obtain ⟨h4, b, h5, h6⟩ := block_size (v := bare v) h2
    replace h5 : u.arch = v.arch ++ [b] := h5
    refine ontos ⟨e ▸ k (bare_lite I.1), h5 ▸ ⟨fun t ht => ?_, fun x hx => (List.mem_append.mp hx).elim (I.2.2 x) fun m => List.mem_singleton.mp m ▸ h6⟩⟩ h3
    have := I.1.2.1
    rw [List.length_append, List.length_singleton] at ht
    exact (Nat.lt_or_ge t v.arch.length).elim (I.2.1 t) fun m => (by omega : v.ch.len = t) ▸ h4
theorem forget_ok {H : Hist} {bs} {v : View H} (h1 : Ok E C (forget c H acc bs) v) : Fg c E C v :=
  let ⟨_, a, b⟩ := ok_bind.mp h1; ontos ⟨⟨.nil a, rfl, by simp [Filed, Chain.bodies]⟩, by simp, by simp⟩ b
end PrimeDesign.PrunedValidator
