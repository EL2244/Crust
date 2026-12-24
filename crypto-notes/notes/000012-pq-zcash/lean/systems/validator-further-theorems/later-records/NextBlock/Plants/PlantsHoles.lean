import NextBlock.NextBlockStatement
import NextBlock.Plants.Trees
import NextBlock.Plants.GuardedWish
/-! Thaws with the closer as code: plants and holes. -/
open Finset Classical
set_option linter.deprecated false
namespace ByteValidator.PlantedCases
attribute [local irreducible] H parse eb
variable {W : Warden} {Y : Host W}
theorem Lv.chain {α} {E : α → Prop} {a n} {e : Ans → Q α} (h : ∀ y, Lv E (e y)) : ∀ k i f r c p d, Lv E (chainQ a n e k i f r c p d)
  | 0, _, _, _, _, _, _ => .ask h
  | k + 1, _, _, _, _, _, _ => .ask fun _ => chain h k _ _ _ _ _ _
theorem Lv.call {α} {E : α → Prop} {a ro d n} {e : Ans → Q α} (h : ∀ y, Lv E (e y)) : Lv E (callQ a ro d n e) := .chain h ..
theorem Lv.press {α} {E : α → Prop} {D hm z tn Y L} {q : Req 1} {e : List Str → Q α} (h : ∀ y, Lv E (e y)) : Lv E (press D 0 hm z tn Y L q e) := by
  have o : ∀ {a b : Q α}, Lv E a → Lv E (if 0 = 0 then a else b) := fun h => h
  unfold ByteValidator.press
  exact o (.call fun _ => .call fun _ => .call fun _ => .call fun _ => h _)
attribute [local irreducible] press
/-- V takes bs on no call, w may be asked; no block of kind A that V takes next does it; close gives kind A. -/
theorem stuck_case {c fl bs ch} {w : Ask} {k : List (Wd 32 × Wd 32)} (A : Str → Prop) (p : ch ∈ parse c bs) (v : ∀ r, W.run c fl r (fun _ => none) bs ≠ none)
    (g : Asks c ch (k.map (·.1)) (Y.lim c fl (c.br ch.len)) w) (cA : ∀ x y, Lv A (Y.close x y))
    (no : ∀ r g b, A b → W.run c fl r g (bs ++ [b]) ≠ none → ∀ ch' ∈ parse c (bs ++ [b]), ¬ Done c ch ch' w)
    (np : ∀ x ∈ w.getLeft?, (∃ y, Bare (Y.close y []) ∧ ∀ g, Y.pay c fl g bs w = .done (y, [])) ∧ ¬ Pair nmf fun s => ch.Pub c (x.ins.map (·.1)) s ∨ x.Tried c ch s) : ¬ Thaws W Y := fun h => by
  have h := h (.out (c, fl, fun _ => .out ⟨bs, [], w, k⟩)) (choice inferInstance) 0
  dsimp only at h
  rw [Pr_one, Pr_zero] at h
  · norm_num at h
  · rintro ⟨r, ω⟩ ⟨_, _, _, a, ch', b, x, m, s, s', u, u', d⟩
    cases a; cases Option.mem_unique p b
    obtain ⟨⟨y, z', z⟩, n⟩ := np x m
    refine n ⟨s, s', u.imp_right (·.resolve_left fun ⟨n, q, _⟩ => ?_), u'.imp_right (·.resolve_left fun ⟨n, q, _⟩ => ?_), d⟩ <;>
      exact no_mark (by dsimp only [Pg.play, Q.bind]; rw [z]; exact z'.bind fun _ => .done) ω n q
  · rintro ⟨r, ω⟩
    refine ⟨c, fl, _, rfl, ch, p, nofun, v r, g, fun ⟨o, R', en, ch', q, pd⟩ => ?_⟩
    obtain ⟨b, a, rfl⟩ : ∃ b, A b ∧ o = ⟨c, fl, bs ++ [b], ⟨[], [], [], [], []⟩⟩ := by
      refine Lv.out (E := fun o => ∃ b, A b ∧ o = Out.mk c fl (bs ++ [b]) ⟨[], [], [], [], []⟩) (.bind (fun x => ?_) (Y.pay c fl _ bs w)) en.1
      refine List.foldrRecOn (motive := fun f : List (List Str) → Q (Out W.1) => ∀ y, Lv _ (f y)) _ _ (fun y => ?_) (fun _ ih _ _ _ => .press fun _ => ih _) []
      have := cA x.1 y
      generalize Y.close _ _ = t at this
      induction this with
      | done a => exact .done ⟨_, a, rfl⟩
      | ask _ ih => exact .ask ih
    exact no r _ b a (en.2.trans_ne nofun) ch' q pd
theorem Lv.all {α} : ∀ t : Q α, Lv (fun _ => True) t
  | .done _ => .done trivial
  | .ask _ _ k => .ask fun a => all (k a)
/-- FAIL, no premise on H, any host: V takes a chain on no call and halts after it. -/
theorem halts {c fl bs ch} (p : ch ∈ parse c bs) (v : ∀ r, W.run c fl r (fun _ => none) bs ≠ none) (t : ch.len < min (2 ^ 25) c.stop)
    (no : ∀ r g b, W.run c fl r g (bs ++ [b]) = none) : ¬ Thaws W Y :=
  stuck_case (w := .inr none) (k := []) _ p v ⟨t, nofun⟩ (fun _ _ => .all _) (fun r g _ _ a => (a (no r g _)).elim) nofun
/-- The program of Thaws, and its play with host and devices. -/
def tip (Z : Pg 0 (Cfg × W.Files × (Coin → Pg 0 Tip))) (r : Coin) : Q (Cfg × W.Files × Tip) :=
  Z.play (·.u.elim0) fun (c, fl, B) => (B r).play (·.u.elim0) fun o => .done (c, fl, o)
def ply (Y : Host W) (Z : Pg 0 (Cfg × W.Files × (Coin → Pg 0 Tip))) (L : Luck) (r : Coin) : Play W.1 0 := ⟨r, nofun, (tip Z r).bind fun (c, fl, o) =>
  (Y.pay c fl (o.g.lookup ·) o.bs o.w).bind fun x => (x.2.zip o.k).foldr
    (fun (q, z, tn) e l => ByteValidator.press (W.dev (W.hm fl)) 0 (W.hm fl) z tn (vk z) L q fun y => e (l ++ [y]))
    (fun l => (Y.close x.1 l).bind fun b => .done ⟨c, fl, o.bs ++ [b], ⟨[], [], [], [], []⟩⟩) []⟩
/-- FAIL, for a V that calls G, any host: V takes no chain of over n blocks, and a program with no wish reaches, on its log, one of n blocks that V takes. -/
theorem halts_after {Z L T n} (no : ∀ c fl r g bs, n < bs.length → W.run c fl r g bs = none) (z : ∀ r, Lv (fun x => x.2.2.w = .inr none ∧ x.2.2.bs.length = n) (tip Z r))
    (v : ((T + 2 ^ 47 : ℕ) + 1) / 2 ^ 200 + 1 / 2 ^ 113 < Pr fun ((r, ω) : Coin × Tape (T + 2 ^ 47)) => ∃ c fl o,
      ((tip Z r).go ((List.ofFn ω).take T) fun _ => none) = Q.done (c, fl, o) ∧ ∃ ch ∈ parse c o.bs, (∀ y ∈ o.g, (ply Y Z L r).G ω (T + 2 ^ 47) y.1 = y.2) ∧
      W.run c fl r (o.g.lookup ·) o.bs ≠ none ∧ ch.len < min (2 ^ 25) c.stop) : ¬ Thaws W Y := fun h => by
  have h := h Z L T
  dsimp only at h
  rw [Pr_zero (E := fun _ => ∃ _ _ _, _ ∧ ∃ _ ∈ _, ∃ _ ∈ _, Pair _ _), add_zero] at h
  · refine (v.trans_le (mean_le fun ⟨r, ω⟩ => ind_le ?_)).not_ge h
    rintro ⟨c, fl, o, e, ch, p, g, a, t⟩
    have w := ((z r).out e).1
    refine ⟨c, fl, o, e, ch, p, g, a, w ▸ ⟨t, nofun⟩, fun ⟨o', R, en, _⟩ => ?_⟩
    refine en.2.trans_ne (Option.some_ne_none R) (no _ _ _ _ _ (Lv.out (E := fun o : Out W.1 => n < o.bs.length) ((z r).next fun ⟨c, fl, o⟩ k => .bind (fun x => ?_) _) en.1))
    refine List.foldrRecOn (motive := fun f : List (List Str) → Q (Out W.1) => ∀ y, Lv _ (f y)) _ _ (fun y => ?_) (fun _ ih _ _ _ => .press fun _ => ih _) []
    exact .bind (fun _ => .done (by simp [← k.2])) _
  · rintro ⟨r, ω⟩ ⟨_, _, o, e, _, -, x, m, -⟩
    rw [show o.w = _ from ((z r).out e).1] at m; cases m
/-- FAIL: V takes [] on no call, and then no mint (or empty blocks only). -/
theorem nomint {fl} (v : ∀ r, W.run c0 fl r (fun _ => none) [] ≠ none) (no : ∀ r g b, W.run c0 fl r g [b] ≠ none → ∀ ch ∈ parse c0 [b], ch.mints = []) : ¬ Thaws W Y :=
  stuck_case (w := .inr (some ⟨0, 0, zero 64, 10⟩)) (k := []) (ch := ⟨0, [], [], [], []⟩) _ (by unfold parse; rfl) v ⟨by decide, by rintro _ ⟨⟩; decide⟩
    (fun _ _ => .all _) (fun r g b _ a ch q d => let ⟨_, m, _⟩ := d.2 _ rfl; nomatch no r g b a ch q ▸ m) nofun
theorem only_eb {fl} (v : ∀ r, W.run c0 fl r (fun _ => none) [] ≠ none) (no : ∀ r g b, W.run c0 fl r g [b] ≠ none → ∃ s, b = eb s) : ¬ Thaws W Y :=
  nomint v fun r g b a ch q => by
    obtain ⟨s, rfl⟩ := no r g b a
    obtain ⟨y, e⟩ := add_eb c0 ⟨0, [], [], [], []⟩
    have z : ∀ s, parse c0 [eb s] = some y := fun s => by unfold parse; exact congrArg (· >>= _) (e s)
    have : (parse c0 [eb []]).all (·.mints.isEmpty) := by decide +kernel
    rw [z, ← z s, q] at this; exact List.isEmpty_iff.1 this
/-- FAIL, given Fct, whatever lim says: V takes no further form (at once, after a file), or the host idles or pays another fee. No call, no press here. -/
theorem capped {o m fl} (A) (f : Fct o m) (v : ∀ r, W.run c0 fl r (fun _ => none) o.1 ≠ none) (cA : ∀ x y, Lv A (Y.close x y))
    (no : ∀ r g b, A b → W.run c0 fl r g (o.1 ++ [b]) ≠ none → ∀ ch ∈ parse c0 (o.1 ++ [b]), ch.txs.length ≤ m ∨ ∀ z ∈ ch.txs.getLast?, z.1.fee ≠ o.2.fee)
    (y : ∃ y, Bare (Y.close y []) ∧ ∀ g, Y.pay c0 fl g o.1 (.inl o.2) = .done (y, [])) : ¬ Thaws W Y := by
  obtain ⟨ch, p, sm, t, n, ⟨g1, g2, g3, ⟨g4, g5, g6, g7, g8, g9, g0⟩, g⟩, cl⟩ := f
  refine stuck_case (w := .inl o.2) (k := [(⟨zero 32, rfl⟩, ⟨zero 32, rfl⟩)]) A p v ⟨t, g1, g2, g3, ⟨g4, g5, g6, g7, le_max_of_le_left g8, le_max_of_le_left g9, g0⟩, g⟩ cA
    (fun r g x s a ch' q h => ?_) ?_
  · obtain ⟨x', s', e, -, u, -⟩ := h
    rcases no r g x s a ch' q with b | b
    · rw [e, List.length_append, n] at b; simp at b
    · exact b (x', s') (by rw [e]; simp) (congrArg (·.1) u)
  · rintro _ ⟨⟩
    have w : ∀ s, ch.Pub c0 (o.2.ins.map (·.1)) s ∨ o.2.Tried c0 ch s → s ∈ pubs c0 ch (o.2.ins.map (·.1)) ++ tried c0 o.2 ch := fun s h =>
      List.mem_append.mpr (h.imp (pub_mem sm) fun ⟨i, a, f, b, d⟩ => List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le a), List.mem_flatMap.mpr ⟨f, b, d⟩⟩)
    exact ⟨y, fun ⟨_, _, a, b, d, e⟩ => d (List.inj_on_of_nodup_map cl (List.mem_eraseDups.mpr (w _ a)) (List.mem_eraseDups.mpr (w _ b)) (congrArg val e))⟩
/-- A limit of the statement: a validator that refuses everything satisfies Thaws. -/
theorem none_thaws (l : ∀ c f r g bs, W.run c f r g bs = none) : Thaws W Y := fun Z L T => by
  dsimp only
  rw [Pr_zero]
  · exact add_nonneg (by positivity) (Pr_nn _)
  · exact fun _ ⟨_, _, _, _, _, _, _, m, _⟩ => m (l ..)
end ByteValidator.PlantedCases
#print axioms ByteValidator.PlantedCases.halts
#print axioms ByteValidator.PlantedCases.halts_after
#print axioms ByteValidator.PlantedCases.only_eb
#print axioms ByteValidator.PlantedCases.capped
#print axioms ByteValidator.PlantedCases.none_thaws
