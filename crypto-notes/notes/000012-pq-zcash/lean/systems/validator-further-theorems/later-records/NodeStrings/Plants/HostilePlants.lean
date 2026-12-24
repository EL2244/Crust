import NodeStrings.LateClaim.ReplayDraw
/-! Planted validators and nodes. -/
open Classical
namespace ByteValidator
variable (W : Warden) (n : Node) (ι : List ByteArray → W.Files) (δ : ℕ)
theorem firm0 (a : Always W.1) (f) : Firm W default f := by
  have h : ∀ r g bs, W.run default f r g bs = none := fun r g bs => by
    cases e : W.run default f r g bs with
    | none => rfl
    | some R => obtain ⟨_, ch, _, ⟨s, _⟩, _⟩ := a _ _ _ _ _ R e; exact absurd s.1.1 (by decide)
  intro r r'; funext g bs; rw [h, h]
/-- The statement excludes a node that refuses everything, if V takes one empty chain. -/
theorem p_refuse (a : Always W.1) (c f r g) (h : W.run c (ι f) r g [] ≠ none) : ¬ Replay W (fun _ _ _ _ _ _ => none) ι δ := fun R => by
  have := (R g [] (.boot c f, r) (by simp [Node.after]) (fun i => by simpa [ghost] using firm0 W a _) _ (.inl rfl)).2 ⟨trivial, h⟩
  simp [Node.after] at this
/-- The statement excludes a node that starts on anything. -/
theorem p_boot (a : Always W.1) (h : ∀ c f g s c' f' r, n δ c f g s (.boot c' f', r) ≠ none) : ¬ Replay W n ι δ := fun R => by
  let r : Coin := fun _ => 0
  have := ((R (fun _ => none) [] (.boot default [], r) (by simp [Node.after]) (fun i => by simpa [ghost] using firm0 W a _) _ (.inl rfl)).1
    (by simpa [Node.after] using h _ _ _ _ _ _ _)).2
  obtain ⟨R', e⟩ := Option.ne_none_iff_exists'.1 this
  obtain ⟨_, ch, _, ⟨s, _⟩, _⟩ := a _ _ _ _ _ R' e; exact absurd s.1.1 (by decide)
/-- Replay excludes a deeper undo, a branch that starts below the chain's length, a stop at that length, a block from the stop on, and an untested load. -/
theorem p_moves (a : Always W.1) (R : Replay W n ι δ) (g m o) (h : n.after δ g m ≠ none) (F : ∀ i, let y := ghost (m.take i); Firm W y.c (ι y.fl))
    (t : n.after δ g (m ++ [o]) ≠ none) : (∀ k l, o.1 = .go k l → (ghost m).top + k ≤ (ghost m).bs.length + δ) ∧
    (∀ b f s, o.1 = .load b f s → (∀ z ∈ b, (ghost m).len + (ghost m).c.notice ≤ z.t0) ∧ (s ≠ (ghost m).c.stop → (ghost m).len + max 1 (ghost m).c.notice ≤ min s (ghost m).c.stop)) ∧
    let y := ghost (m ++ [o]); y.c.Sane ∧ ∃ ch ∈ parse y.c y.bs, ch.len ≤ y.c.stop := by
  obtain ⟨u, v⟩ := (R g m o h F _ (.inl rfl)).1 t
  obtain ⟨R', e⟩ := Option.ne_none_iff_exists'.1 v
  obtain ⟨_, ch, p, ⟨s, tm, _⟩, _⟩ := a _ _ _ _ _ R' e
  refine ⟨fun k l x => ?_, fun b f s x => ?_, s, ch, p, tm.1⟩
  · rw [x] at u; exact u.2
  · rw [x] at u; exact ⟨u.1, u.2.resolve_left⟩
/-- A limit of the statement: a validator and node that refuse everything satisfy these clauses. -/
theorem q_void (h : ∀ c f r g bs, W.run c f r g bs = none) : let n : Node := fun _ _ _ _ _ _ => none
    Always W.1 ∧ Plain W ∧ Draw W ∧ Replay W n ι δ ∧ Kept n δ ∧ Hand n δ := by
  have A : ∀ g m, m ≠ [] → Node.after (fun _ _ _ _ _ _ => none) δ g m = none := fun g m x => by
    cases m with | nil => exact absurd rfl x | cons a l => simp [Node.after, List.zipIdx_cons]
  refine ⟨fun c f r g bs R e => by simp [h] at e, fun c f r g bs e => absurd (h ..) e, fun c f => by simp only [h, Pr, mean, ne_eq, not_true, exists_false, false_and, if_false, Finset.sum_const_zero, zero_div]; positivity, fun g m o _ _ => ?_, fun g m s e => ?_, fun g m s e x => by simp [A g m x] at e⟩
  · simp [h, A]
  · by_cases x : m = []
    · subst x; simp [Node.after] at e; subst e; simp [ghost, parse, val]
    · simp [A g m x] at e
/-- A validator that the statement excludes: its blocks bind the number of files, so no real load passes. -/
def tv (W : Warden) : Warden := {W with
  Files := List ByteArray, hm _ := [], keep _ _ _ _ _ _ := true
  run c f _ _ bs := if c.stop = 0 ∧ c.E = 1 ∧ ∀ b ∈ bs, b = zero f.length then some ⟨[], [], []⟩ else none}
theorem p_stuck : ¬ Replay (tv W) n id δ := fun R => by
  have F : ∀ c f, Firm (tv W) c f := fun _ _ _ _ => rfl
  let r : Coin := fun _ => 0; let g : Log := fun _ => none; let c : Cfg := {(default : Cfg) with E := 1}
  have s0 : (default : Cfg).stop = 0 := rfl
  have b0 : (default : Cfg).brs = [] := rfl
  have a := (R g [] (.boot c [], r) (by simp [Node.after]) (fun _ => F _ _) _ (.inl rfl)).2 ⟨trivial, by simp [tv, ghost, Ghost.next, c, s0]⟩
  have b := (R g _ (.go 0 [[]], r) a (fun _ => F _ _) _ (.inl rfl)).2 ⟨by simp [ghost, Ghost.next, Ghost.May], by simp [tv, ghost, Ghost.next, c, s0, zero]⟩
  have d := (R g _ (.load [] [.empty] 0, r) b (fun _ => F _ _) [] (.inr ⟨rfl, _, _, _, rfl⟩)).2
    ⟨by simp [ghost, Ghost.next, Ghost.May, c, s0], by simp [tv, ghost, Ghost.next, c, b0]⟩
  have e := ((R g _ (.load [] [.empty] 0, r) b (fun _ => F _ _) _ (.inl rfl)).1 d).2
  simp [tv, ghost, Ghost.next, c, s0, b0, zero] at e
/-- The statement excludes a node that wipes itself, and one whose state exceeds the bound on a chain of empty blocks. -/
theorem p_wipe (k : Kept n δ) (h : Hand n δ) (g m s) (e : s ∈ n.after δ g m) (x : m ≠ []) : 2 < s.length := by
  obtain ⟨_, ch, p, _⟩ := k g m s e
  have := (h g m s e x ch p).2.2.2.2.2.2
  by_contra q
  simp [List.drop_eq_nil_of_le (Nat.le_of_not_lt q)] at this
theorem p_all (k : Kept n δ) (g m s) (e : s ∈ n.after δ g m) (q : ∀ ch ∈ parse (ghost m).c (ghost m).bs, ch.forms = [] ∧ ch.mints = [] ∧ ch.moves.flatMap (·.2.out) = []) :
    (s.map (·.length + 1)).sum ≤ 112 * (ghost m).c.life + 307200 + 4096 * (δ + 1) := by
  obtain ⟨_, ch, p, lo, _, u⟩ := k g m s e
  obtain ⟨a, b, d⟩ := q ch p
  have := u
  simp only [a, b, d, List.filter_nil, List.map_nil, List.sum_nil, List.length_nil, Nat.zero_sub, Nat.zero_div, Nat.mul_zero, Nat.add_zero, Nat.zero_add] at this
  refine this.trans (Nat.add_le_add (Nat.add_le_add_left ?_ _) (Nat.le_refl _))
  exact Nat.mul_le_mul_left 300 (Nat.min_le_right _ 1024)
/-- The statement excludes value above the cap, and a nonzero state digest (zid) in the last block before the stop. -/
theorem p_cap (a : Always W.1) (c f r g bs R) (e : R ∈ W.run c f r g bs) : ∃ ch ∈ parse c bs, ∃ u ∈ ch.purse, u + ch.pool c ≤ c.cap ∧ c.dear < 2 ^ 32 ∧
    (ch.len = c.stop → ∀ b ∈ bs.getLast?, (b.drop 132).take 32 = zero 32) := by
  obtain ⟨_, ch, p, ⟨s, _, u, hu, _, ⟨_, x⟩, _, z, _⟩, _⟩ := a _ _ _ _ _ R e
  exact ⟨ch, p, u, hu, by omega, s.1.2.2.2.2.2.1, z⟩
/-- On firm files Replay fixes every verdict: a node that differs from another in one run fails, as does the node of another depth. -/
theorem agree {n' δ'} (R : Replay W n ι δ) (R' : Replay W n' ι δ') (g m o) (F : ∀ i, let y := ghost (m.take i); Firm W y.c (ι y.fl)) (a : n.after δ g m ≠ none)
    (a' : n'.after δ' g m ≠ none) (t : n.after δ g (m ++ [o]) ≠ none) : n'.after δ' g (m ++ [o]) ≠ none ↔ (ghost m).May δ' o.1 :=
  (R' g m o a' F _ (.inl rfl)).trans (and_iff_left ((R g m o a F _ (.inl rfl)).1 t).2)
theorem p_depth {δ'} (R : Replay W n ι δ') (g m o) (F : ∀ i, let y := ghost (m.take i); Firm W y.c (ι y.fl)) (a : n.after δ' g m ≠ none)
    (t : let y := ghost (m ++ [o]); W.run y.c (ι y.fl) o.2 g y.bs ≠ none) (d : ¬ ((ghost m).May δ o.1 ↔ (ghost m).May δ' o.1)) : ¬ Replay W (fun _ => n δ') ι δ := fun R' =>
  d ((and_congr_left_iff.1 ((R' g m o a F _ (.inl rfl)).symm.trans (R g m o a F _ (.inl rfl)))) t)
/-! Moves inside the guard. -/
def b1 : Br := {(default : Br) with t0 := 3, K := 9}
def c1 : Cfg := {(default : Cfg) with stop := 100, brs := [b1]}
def y1 : Ghost := ⟨c1, [], List.replicate 5 [], 5⟩
/-- A branch that had begun is withdrawn after an undo of 2. -/
theorem begun_withdrawn : (y1.c.br 4).K = 9 ∧ y1.May 2 (.go 2 []) ∧ (y1.next (.go 2 [])).May 2 (.load [] [] 100) ∧
    (((y1.next (.go 2 [])).next (.load [] [] 100)).c.br 4).K = 0 := by
  refine ⟨rfl, ⟨by decide, by decide⟩, ⟨nofun, .inl rfl⟩, rfl⟩
/-- A stop one block ahead is allowed; at the stop no load moves it. -/
theorem stop_now : y1.May 0 (.load [] [] 6) ∧ ∀ b f s, ({y1 with c := {c1 with stop := 5}} : Ghost).May 0 (.load b f s) → s = 5 :=
  ⟨⟨nofun, .inr (by decide)⟩, fun _ _ _ h => h.2.elim id fun x => absurd (le_min_iff.1 x).2 (by decide)⟩
end ByteValidator
#print axioms ByteValidator.p_refuse
#print axioms ByteValidator.p_moves
#print axioms ByteValidator.q_void
#print axioms ByteValidator.p_stuck
#print axioms ByteValidator.p_wipe
#print axioms ByteValidator.p_all
#print axioms ByteValidator.p_cap
#print axioms ByteValidator.p_boot
#print axioms ByteValidator.agree
#print axioms ByteValidator.p_depth
