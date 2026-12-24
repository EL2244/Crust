import ShortCollisions.Sponge.Seen

/-!
# A winning run has a critical edge on one of its walks

Suppose that no bad event occurs and that no critical edge can be followed. Going along a walk, each online edge is then queried
forwards, after the online edges before it, and brings only labels and vertices that are new. So the edges of the two walks have
distinct labels, and all but the last have distinct heads. Two walks with the same last label are therefore equal.
-/

noncomputable section
namespace ShortCollisions.Sponge
open Cryptography

/-! ## One edge at a time -/

section
variable {G V I : Type} [Fintype G] [Fintype V] [Nonempty G] [Nonempty V] {T B : ℕ} (E : Exploration (randomPermutation G V) I)
  (d : ℕ) (n : ℝ) (finder : Finder (Bool × (G × V)) (G × V) V T B) (a : V) (F : Equiv.Perm (G × V))

/-- The answer at time `t`. -/
abbrev reply (t : ℕ) : G × V := bothWays F ((finder.run a).query (bothWays F) t)

/-- The guide notes the trees of all good vertices. For two blocks it needs none of them. -/
abbrev goodGuide : Guide E (Option ((G × V) ⊕ V)) := guide d E (ind (d ≠ 0) * n)

/-- The query at time `t` can be followed and ends at a critical vertex. -/
def CriticalAt (t : ℕ) : Prop :=
  (goodGuide E d n).Follows finder F a t ∧ Critical (graph E F) d n (Seen E d n (finder.run a) a F t) (reply finder a F t).2

/-- An online forward query that can be followed and is not critical. -/
structure Harmless (t : ℕ) : Prop where
  lt : t < T
  online : E.Online (finder.run a) F t
  forward : ((finder.run a).query (bothWays F) t).1 = true
  follows : (goodGuide E d n).Follows finder F a t
  good : Good (graph E F) d n (reply finder a F t).2
  unseen : ∀ m, Shows (graph E F) d (reply finder a F t).2 m → ¬Seen E d n (finder.run a) a F t m

/-- Where a walk can be after `j` edges. -/
def Placed (j : ℕ) (v : V) : Prop :=
  v = a ∨ ∃ t i, Harmless E d n finder a F t ∧ i < j ∧ Reaches (graph E F) (reply finder a F t).2 i v

/-- The label of `e` came with the online query at time `t`. -/
def LabelFrom (e : Edge G V) (t : ℕ) : Prop := t < T ∧ E.Online (finder.run a) F t ∧
  (e = (((finder.run a).query (bothWays F) t).2, reply finder a F t) ∨
    (Harmless E d n finder a F t ∧ Below (graph E F) d (reply finder a F t).2 e))

/-- So did its head. -/
def HeadFrom (e : Edge G V) (t : ℕ) : Prop := Harmless E d n finder a F t ∧
  (e = (((finder.run a).query (bothWays F) t).2, reply finder a F t) ∨ Inner (graph E F) d (reply finder a F t).2 e)

/-- The label or vertex `m` is seen for the first time with the answer at time `t`. -/
def Arrives (m : G ⊕ V) (t : ℕ) : Prop :=
  (E.Online (finder.run a) F t ∧ Brings (graph E F) d n (reply finder a F t) m) ∧ ¬Seen E d n (finder.run a) a F t m

variable {E d n finder a F} {z : ℝ} {e e' : Edge G V} {t t' j : ℕ} {x : G × V}

theorem Arrives.unique {m : G ⊕ V} (h : Arrives E d n finder a F m t) (h' : Arrives E d n finder a F m t') : t = t' :=
  le_antisymm (not_lt.1 fun lt => h.2 (.inr (.inr ⟨t', lt, h'.1⟩))) (not_lt.1 fun lt => h'.2 (.inr (.inr ⟨t, lt, h.1⟩)))

variable (calm : Uneventful E d n (finder.run a) a F T z)
include calm

theorem LabelFrom.arrives (h : LabelFrom E d n finder a F e t) : Arrives E d n finder a F (.inl e.2.1) t := by
  obtain ⟨lt, online, rfl | ⟨harmless, below⟩⟩ := h
  · exact ⟨⟨online, .inl rfl⟩, fun old => calm.fresh t lt online (.inl old)⟩
  · exact ⟨⟨online, .inr (.inr ⟨harmless.good, e, below, rfl⟩)⟩, harmless.unseen _ ⟨e, below, rfl⟩⟩

theorem HeadFrom.arrives (h : HeadFrom E d n finder a F e t) : Arrives E d n finder a F (.inr e.2.2) t := by
  obtain ⟨harmless, rfl | inner⟩ := h
  · exact ⟨⟨harmless.online, .inr (.inl rfl)⟩, fun old => calm.fresh t harmless.lt harmless.online (.inr (.inl old))⟩
  · exact ⟨⟨harmless.online, .inr (.inr ⟨harmless.good, inner.reaches⟩)⟩, harmless.unseen _ inner.reaches⟩

/-- The labels are distinct. -/
theorem LabelFrom.eq (h : LabelFrom E d n finder a F e t) (h' : LabelFrom E d n finder a F e' t') (same : e.2.1 = e'.2.1) :
    e = e' := by
  obtain rfl : t = t' := (h.arrives calm).unique (same ▸ h'.arrives calm)
  obtain ⟨lt, online, rfl | ⟨harmless, below⟩⟩ := h <;> obtain ⟨-, -, rfl | ⟨harmless', below'⟩⟩ := h'
  · rfl
  · exact (calm.fresh t lt online (.inr (.inr ⟨harmless'.good, e', below', same.symm⟩))).elim
  · exact (calm.fresh t lt online (.inr (.inr ⟨harmless.good, e, below, same⟩))).elim
  · exact harmless.good.labels below below' same

/-- The heads are distinct. -/
theorem HeadFrom.eq (h : HeadFrom E d n finder a F e t) (h' : HeadFrom E d n finder a F e' t') (same : e.2.2 = e'.2.2) :
    e = e' := by
  obtain rfl : t = t' := (h.arrives calm).unique (same ▸ h'.arrives calm)
  obtain ⟨harmless, rfl | inner⟩ := h <;> obtain ⟨-, rfl | inner'⟩ := h'
  · rfl
  · exact (harmless.good.acyclic e' inner' same.symm).elim
  · exact (harmless.good.acyclic e inner same).elim
  · exact harmless.good.heads inner inner' same

variable (hn : 0 ≤ n)
include hn

/-- The next online edge of a walk is queried after its tail has been seen, and therefore forwards. -/
theorem Placed.online (placed : Placed E d n finder a F j x.2) (short : j ≤ d + 1)
    (output : (true, x) ∈ (finder.run a).result (bothWays F) T) (new : ¬E.Reveals F (true, x)) :
    ∃ s < T, E.Online (finder.run a) F s ∧ (finder.run a).query (bothWays F) s = (true, x) ∧
      (j ≤ d → (goodGuide E d n).Follows finder F a s) := by
  -- Let `s` be the first query to the edge, from either end.
  obtain ⟨s₀, lt₀, asked⟩ := finder.asks a _ _ output
  obtain ⟨s, le, first, same⟩ := (randomPermutation G V).exists_newAt (finder.run a) F s₀
  replace same : (randomPermutation G V).SameEdge F ((finder.run a).query (bothWays F) s) (true, x) := asked ▸ same
  have lt := le.trans_lt lt₀
  have online : E.Online (finder.run a) F s := ⟨fun ⟨i, h⟩ => new ⟨i, h.trans same⟩, first⟩
  -- Nothing below a harmless head had been seen when it was returned, so `s` comes later.
  have later {t} (harmless : Harmless E d n finder a F t) (inside : Reaches (graph E F) (reply finder a F t).2 d x.2) : t < s := by
    refine not_le.1 fun le => harmless.unseen (.inr x.2) inside (.inr ?_)
    obtain forward | ⟨inverse, answer⟩ := forward_or_inverse same
    · exact .inl ⟨s, le, by rw [forward]⟩
    · exact .inr ⟨s, le.lt_of_ne fun eq => by simp [eq, harmless.forward] at inverse, online, .inr (.inl (by rw [answer]))⟩
  have seen : Seen E d n (finder.run a) a F s (.inr x.2) := by
    obtain salt | ⟨t, i, harmless, _, reaches⟩ := placed
    · exact .inl (by rw [salt])
    · have inside := reaches.of_le (j := d) (by omega)
      exact .inr (.inr ⟨t, later harmless inside, harmless.online, .inr (.inr ⟨harmless.good, inside⟩)⟩)
  -- An inverse query would return the tail, which has been seen. That is a bad event.
  have forward := (forward_or_inverse same).resolve_right fun h => calm.fresh s lt online (.inr (.inl (by rwa [h.2])))
  refine ⟨s, lt, online, forward, fun _ => ?_⟩
  obtain salt | ⟨t, i, harmless, _, reaches⟩ := placed
  · refine .salt lt first (forward.symm ▸ output) (forward.symm ▸ guide_safe d E ?_ (salt ▸ .refl d) new)
    exact (count_eq_zero fun _ h => calm.salt h.first).le.trans (mul_nonneg (ind_nonneg _) hn)
  · have inside := reaches.of_le (j := d) (by omega)
    refine .step harmless.follows (later harmless inside) lt first (forward.symm ▸ output) rfl (forward.symm ▸ ?_)
    exact guide_safe d E (by rw [ind_of (by omega), one_mul]; exact harmless.good.small) inside new

variable (none : ∀ t < T, ¬CriticalAt E d n finder a F t)
include none

/-- One step of a walk. Its label, and its head unless the step is the last, came with some online query. -/
theorem Placed.step (placed : Placed E d n finder a F j x.2) (short : j ≤ d + 1)
    (output : (true, x) ∈ (finder.run a).result (bothWays F) T) :
    ∃ t, LabelFrom E d n finder a F (x, F x) t ∧
      (j ≤ d → HeadFrom E d n finder a F (x, F x) t ∧ Placed E d n finder a F (j + 1) (F x).2) := by
  by_cases offline : E.Reveals F (true, x)
  · have edge : graph E F (x, F x) := ⟨offline, rfl⟩
    obtain ⟨t, i, harmless, lt, reaches⟩ := placed.resolve_left fun salt => calm.salt ⟨_, edge, salt.symm⟩
    exact ⟨t, ⟨harmless.lt, harmless.online, .inr ⟨harmless, edge, reaches.of_le (by omega)⟩⟩, fun _ =>
      ⟨⟨harmless, .inr ⟨edge, i, by omega, reaches⟩⟩, .inr ⟨t, i + 1, harmless, by omega, .step (e := (x, F x)) reaches edge⟩⟩⟩
  · obtain ⟨s, lt, online, forward, follows⟩ := placed.online calm hn short output offline
    have answer : reply finder a F s = F x := by rw [reply, forward]; rfl
    have own : (x, F x) = (((finder.run a).query (bothWays F) s).2, reply finder a F s) := by rw [answer, forward]
    refine ⟨s, ⟨lt, online, .inl own⟩, fun le => ?_⟩
    have harmless : Harmless E d n finder a F s := ⟨lt, online, by rw [forward], follows le,
      not_not.1 fun bad => none s lt ⟨follows le, .inl bad⟩, fun m shows old => none s lt ⟨follows le, .inr ⟨m, shows, old⟩⟩⟩
    exact ⟨⟨harmless, .inl own⟩, .inr ⟨s, 0, harmless, j.succ_pos, answer ▸ .refl 0⟩⟩

end

/-! ## The two walks -/

/-- The sponge, as an iterated hash. -/
abbrev construction (G V : Type) [AddCommGroup G] : Iterated (Bool × (G × V)) (G × V) V G G :=
  ⟨fun a => (0, a), fun r b => (true, (r.1 + b, r.2)), Prod.fst⟩

theorem walk_concat {Q R V Block Digest : Type} (h : Iterated Q R V Block Digest) (O : Q → R) (r : R) (m : List Block) (b : Block) :
    h.walk O r (m ++ [b]) = h.walk O r m ++ [h.ask (h.final O r m) b] := by
  induction m generalizing r with
  | nil => rfl
  | cons c m ih => simp [Iterated.walk, Iterated.final, ih]

variable {G V I : Type} [AddCommGroup G] [Fintype G] [Fintype V] [Nonempty V] {T B d : ℕ} {n z : ℝ}
  {E : Exploration (randomPermutation G V) I} {finder : Finder (Bool × (G × V)) (G × V) V T B} {a : V} {F : Equiv.Perm (G × V)}

/-- **Outside the bad events, a collision needs a critical edge.** The paper has one such lemma for two blocks and one for any
number. -/
theorem exists_critical (calm : Uneventful E d n (finder.run a) a F T z) (hn : 0 ≤ n) (short : B ≤ d + 2)
    (wins : finder.Wins (construction G V) (bothWays F) a) : ∃ t < T, CriticalAt E d n finder a F t := by
  by_contra none
  replace none (t) (lt : t < T) : ¬CriticalAt E d n finder a F t := fun h => none ⟨t, lt, h⟩
  let state (m : List G) : G × V := (construction G V).final (bothWays F) (0, a) m
  let input (m : List G) (b : G) : G × V := ((state m).1 + b, (state m).2)
  let Output (m : List G) : Prop := (construction G V).walk (bothWays F) (0, a) m ⊆ (finder.run a).result (bothWays F) T
  have next (m b) : state (m ++ [b]) = F (input m b) := List.foldl_append
  have split {m b} (h : Output (m ++ [b])) : Output m ∧ (true, input m b) ∈ (finder.run a).result (bothWays F) T := by
    simpa [Output, walk_concat] using h
  -- By induction along a walk, `Placed.step` applies to each of its steps.
  have placed (m) : Output m → m.length ≤ d + 1 → Placed E d n finder a F m.length (state m).2 := by
    induction m using List.reverseRecOn with
    | nil => exact fun _ _ => .inl rfl
    | append_singleton m b ih =>
      rw [List.length_append, List.length_singleton, next]
      intro output le
      obtain ⟨_, -, h⟩ := Placed.step (x := input m b) calm hn none (ih (split output).1 (by omega)) (by omega) (split output).2
      exact (h (by omega)).2
  have step {m b} (output : Output (m ++ [b])) (le : m.length ≤ d + 1) :=
    Placed.step (x := input m b) calm hn none (placed m (split output).1 le) le (split output).2
  have moved {m b} (output : Output (m ++ [b])) (le : m.length ≤ d) : (state (m ++ [b])).2 ≠ a := fun back =>
    (step output (by omega)).elim fun _ h => ((h.2 le).1.arrives calm).2 (.inl (by rw [← next, back]))
  have cancel {m m' b b'} (same : input m b = input m' b') (h : (state m).2 = (state m').2 → m = m') : m ++ [b] = m' ++ [b'] := by
    obtain rfl := h (congrArg Prod.snd same :)
    rw [add_left_cancel (congrArg Prod.fst same : (state m).1 + b = (state m).1 + b')]
  -- Before its last step, a walk is determined by its last vertex.
  have tree (m) : ∀ m', Output m → Output m' → m.length ≤ d + 1 → m'.length ≤ d + 1 → (state m).2 = (state m').2 → m = m' := by
    induction m using List.reverseRecOn with
    | nil =>
      intro m' _ output' _ le' same
      obtain rfl | ⟨m', b', rfl⟩ := m'.eq_nil_or_concat'
      exacts [rfl, (moved output' (by simpa using le') same.symm).elim]
    | append_singleton m b ih =>
      intro m' output output' le le' same
      obtain rfl | ⟨m', b', rfl⟩ := m'.eq_nil_or_concat'
      · exact (moved output (by simpa using le) same).elim
      simp only [List.length_append, List.length_singleton, next] at le le' same
      obtain ⟨_, -, h⟩ := step output (by omega)
      obtain ⟨_, -, h'⟩ := step output' (by omega)
      exact cancel (congrArg Prod.fst (HeadFrom.eq calm (h (by omega)).1 (h' (by omega)).1 same))
        (ih m' (split output).1 (split output').1 (by omega) (by omega))
  -- The last edges have the same label, so they are equal, and then so are the two messages.
  obtain ⟨m, m', ⟨ne, ⟨pos, le⟩, ⟨pos', le'⟩, (same : (state m).1 = (state m').1)⟩, output, output'⟩ := wins
  obtain ⟨m, b, rfl⟩ := m.eq_nil_or_concat'.resolve_left (List.ne_nil_of_length_pos pos)
  obtain ⟨m', b', rfl⟩ := m'.eq_nil_or_concat'.resolve_left (List.ne_nil_of_length_pos pos')
  simp only [List.length_append, List.length_singleton, next] at le le' same
  obtain ⟨_, h, -⟩ := step output (by omega)
  obtain ⟨_, h', -⟩ := step output' (by omega)
  exact ne (cancel (congrArg Prod.fst (LabelFrom.eq calm h h' same))
    (tree m m' (split output).1 (split output').1 (by omega) (by omega)))

end ShortCollisions.Sponge
