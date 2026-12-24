import EvaluationWithoutOT.Dealer.Oracle

/-!
# What a reply reveals

A later word, a higher level and more keys all reveal more. One more level makes up for one tag less (equation 8.1).
-/

noncomputable section
namespace EvaluationWithoutOT.Dealer

variable {d : Dealer} {x y : Session} {J J' : Set Role} {i k k' l l' u v : ℕ} {w : Word} {z z' z'' : Bits}

theorem AgreeBelow.refl (v : ℕ) (z : Bits) : AgreeBelow v z z := fun _ _ _ => rfl

theorem AgreeBelow.symm (h : AgreeBelow v z z') : AgreeBelow v z' z := fun j w hw => (h j w hw).symm

theorem AgreeBelow.trans (h : AgreeBelow v z z') (h' : AgreeBelow v z' z'') : AgreeBelow v z z'' :=
  fun j w hw => (h j w hw).trans (h' j w hw)

theorem AgreeBelow.mono (h : AgreeBelow v z z') (le : u ≤ v) : AgreeBelow u z z' := fun j w hw => h j w (by omega)

/-! ## The clock -/

theorem phase_mono (d : Dealer) (h : k ≤ k') : d.phase k ≤ d.phase k' := Nat.div_le_div_right h

theorem phase_le_succ (d : Dealer) (h : k' ≤ k + (d.levels + 4)) : d.phase k' ≤ d.phase k + 1 :=
  (d.phase_mono h).trans (Nat.add_div_right _ (by omega)).le

theorem phase_length (d : Dealer) : d.phase d.length = d.W := by
  rw [phase, length, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]

theorem phase_le (h : k ≤ d.length) : d.phase k ≤ d.W := (d.phase_mono h).trans d.phase_length.le

theorem W_le_length (d : Dealer) : 4 * d.W ≤ d.length := by
  rw [length, Nat.mul_add]; omega

@[simp] theorem length_tags : (tags x k).length = k := by simp [tags]

theorem tags_succ : tags x (k + 1) = tags x k ++ [x (.tag k)] := by simp [tags, List.range_succ]

theorem tags_eq_iff : tags x k = tags y k ↔ ∀ i < k, x (.tag i) = y (.tag i) := by simp [tags]

theorem take_tags (h : k ≤ k') : (tags x k').take k = tags x k := by
  rw [tags, ← List.map_take, List.take_range, Nat.min_eq_left h, tags]

theorem tags_prefix (h : k ≤ k') : tags x k <+: tags x k' := take_tags (x := x) h ▸ List.take_prefix ..

theorem valid_tags (h : k ≤ d.length) : d.Valid (tags x k) x := by simpa [Valid] using h

theorem Valid.take (h : d.Valid w x) (le : k ≤ w.length) : w.take k = tags x k :=
  (congrArg (List.take k) h.2).trans (take_tags le)

theorem Valid.tags_prefix (h : d.Valid w x) (le : k ≤ w.length) : tags x k <+: w := h.take le ▸ List.take_prefix ..

theorem Valid.congr (h : d.Valid w x) (e : ∀ i < w.length, x (.tag i) = y (.tag i)) : d.Valid w y :=
  ⟨h.1, h.2.trans (tags_eq_iff.2 e)⟩

theorem turn_eq_or (j : Role) (k : ℕ) : turn k = j ∨ turn (k + 1) = j := by
  cases j <;> simp only [turn, decide_eq_true_eq, decide_eq_false_iff_not] <;> omega

theorem le_reach (J : Set Role) (h : k ≤ d.length) : k ≤ d.reach J k := by
  unfold reach; split_ifs <;> omega

theorem reach_le_length (J : Set Role) (h : k ≤ d.length) : d.reach J k ≤ d.length := by
  unfold reach; split_ifs <;> omega

/-- A word cannot be extended past the turn of a role whose key is missing. -/
theorem reach_le (h : k ≤ i) (stop : turn i ∉ J) : d.reach J k ≤ i := by
  have := turn_eq_or (turn i) k
  grind [reach]

/-- A word is extended until it is complete or until a key is missing. -/
theorem reach_stops (d : Dealer) (J : Set Role) (k : ℕ) : d.reach J k = d.length ∨ turn (d.reach J k) ∉ J := by
  grind [reach]

/-- With one key, a party gets at most one tag ahead. -/
theorem reach_le_succ {j : Role} (h : j ∉ J) : d.reach J k ≤ k + 1 := by
  rcases turn_eq_or j k with rfl | rfl
  exacts [(reach_le le_rfl h).trans (Nat.le_succ k), reach_le (Nat.le_succ k) h]

/-! ## Replies -/

/-- The level `l` sees the same leaks in the two sessions. -/
def SameLeaks (d : Dealer) (l k : ℕ) (x y : Session) : Prop :=
  ∀ l' < l, ∀ e < d.groups, min (x (.leak l' e)) (d.horizon l k + 1) = min (y (.leak l' e)) (d.horizon l k + 1)

theorem SameLeaks.leaked_iff (h : d.SameLeaks l k x y) : d.Leaked l k x ↔ d.Leaked l k y := by
  constructor <;> rintro ⟨l', hl, e, he, le⟩ <;> exact ⟨l', hl, e, he, by have := h l' hl e he; omega⟩

/-- A level reveals the published bits, all the bits after a leak, whether `τ` has passed, and the leaks. -/
theorem revealed_eq_iff : d.revealed l k x = d.revealed l k y ↔
    AgreeBelow (d.published l k) (backup x) (backup y) ∧ (d.Leaked l k x → AgreeBelow (d.W + 1) (backup x) (backup y)) ∧
      min (x .time) (d.published l k) = min (y .time) (d.published l k) ∧ d.SameLeaks l k x y := by
  simp only [revealed, Revealed.mk.injEq, funext_iff]
  constructor
  · rintro ⟨bits, time, leaks⟩
    have same : d.SameLeaks l k x y := fun l' hl e he => by simpa only [hl, he, and_self, ite_true] using leaks l' e
    refine ⟨fun j v hv => by simpa [hv] using bits j v, fun h j v hv => ?_, time, same⟩
    simpa [h, same.leaked_iff.1 h, Nat.le_of_lt_succ hv] using bits j v
  · rintro ⟨past, all, time, same⟩
    refine ⟨fun j v => ?_, time, fun l' e => ?_⟩
    · by_cases h : v < d.published l k ∨ d.Leaked l k x ∧ v ≤ d.W
      · rw [ite_eq_left h, ite_eq_left (by rwa [← same.leaked_iff])]
        exact congrArg some (h.elim (past j v) fun h => all h.1 j v (Nat.lt_succ_of_le h.2))
      · rw [ite_eq_right h, ite_eq_right (by rwa [← same.leaked_iff])]
    · split_ifs with h
      exacts [same l' h.1 e h.2, rfl]

/-- **Equation (8.1).** Each further level makes up for one missing tag. -/
theorem revealed_mono (h : d.revealed l k x = d.revealed l k y) (lower : l' ≤ l) (earlier : k' + l' ≤ k + l) :
    d.revealed l' k' x = d.revealed l' k' y := by
  obtain ⟨past, all, time, same⟩ := revealed_eq_iff.1 h
  have published : d.published l' k' ≤ d.published l k := d.phase_mono (by omega)
  have horizon : d.horizon l' k' ≤ d.horizon l k := d.phase_mono (by omega)
  refine revealed_eq_iff.2 ⟨past.mono published, fun ⟨a, ha, e, he, le⟩ => all ⟨a, by omega, e, he, by omega⟩,
    by omega, fun a ha e he => ?_⟩
  have := same a (by omega) e he
  omega

/-- A reply consists of the tags, the holder's own backup bits, and what is revealed to everybody. -/
theorem reply_eq_iff : d.reply J l k x = d.reply J l k y ↔ (∀ i < k, x (.tag i) = y (.tag i)) ∧
    (∀ j ∈ J, ∀ v ≤ d.phase k, backup x j v = backup y j v) ∧ d.revealed l k x = d.revealed l k y := by
  rw [reply, reply, Reply.mk.injEq, tags_eq_iff]
  refine and_congr_right' (and_congr_left' ⟨fun h j hj v hv => ?_, fun h => funext fun j => funext fun v => ?_⟩)
  · simpa [hj, hv] using congrFun (congrFun h j) v
  · split_ifs with c
    exacts [congrArg some (h j c.1 v c.2), rfl]

theorem reply_mono (h : d.reply J l k x = d.reply J l k y) (fewer : J' ⊆ J) (lower : l' ≤ l) (earlier : k' ≤ k) :
    d.reply J' l' k' x = d.reply J' l' k' y := by
  obtain ⟨tag, own, rest⟩ := reply_eq_iff.1 h
  exact reply_eq_iff.2 ⟨fun i hi => tag i (by omega),
    fun j hj v hv => own j (fewer hj) v (hv.trans (d.phase_mono earlier)), revealed_mono rest lower (by omega)⟩

theorem revealed_of_reply (h : d.reply J l k x = d.reply J l k y) : d.revealed l k x = d.revealed l k y :=
  congrArg Reply.revealed h

/-- The reply after `k` tags determines the answer to every request that gets no further. -/
theorem serve_congr {r : Request} (h : d.reply J l k x = d.reply J l k y) (fewer : J' ⊆ J)
    (lower : min r.level d.levels ≤ l) (earlier : d.Valid r.word x ∨ d.Valid r.word y → d.reach J' r.word.length ≤ k) :
    d.serve J' r x = d.serve J' r y := by
  unfold serve
  by_cases valid : d.Valid r.word x ∨ d.Valid r.word y
  · have short := (le_reach J' (valid.elim (·.1) (·.1))).trans (earlier valid)
    have tag (i) (hi : i < r.word.length) := (reply_eq_iff.1 h).1 i (by omega)
    rw [ite_eq_left (valid.elim id (·.congr fun i hi => (tag i hi).symm)), ite_eq_left (valid.elim (·.congr tag) id),
      reply_mono h fewer lower (earlier valid)]
  · rw [ite_eq_right (valid ∘ .inl), ite_eq_right (valid ∘ .inr)]

/-- The cells that requests up to the level `l` can read. -/
def Visible (d : Dealer) (l : ℕ) : Addr → Prop
  | .tag i => i < d.length
  | .outcome | .time => True
  | .coin _ v => v ≤ d.W
  | .leak l' e => l' < l ∧ e < d.groups
  | .referee _ _ => False

theorem agreeBelow_of_visible (h : ∀ a, d.Visible l a → x a = y a) : AgreeBelow (d.W + 1) (backup x) (backup y) :=
  fun j v hv => by simp only [backup, h .time trivial, h .outcome trivial, h (.coin j v) (Nat.le_of_lt_succ hv)]

theorem reply_of_visible (h : ∀ a, d.Visible l a → x a = y a) (J : Set Role) (hl : l ≤ d.levels) (hk : k ≤ d.length) :
    d.reply J l k x = d.reply J l k y := by
  have bits := agreeBelow_of_visible h
  have : d.published l k ≤ d.W := phase_le (by omega)
  exact reply_eq_iff.2 ⟨fun i hi => h (.tag i) (Nat.lt_of_lt_of_le hi hk),
    fun j _ v hv => bits j v (Nat.lt_succ_of_le (hv.trans (phase_le hk))),
    revealed_eq_iff.2 ⟨bits.mono (by omega), fun _ => bits, by rw [h .time trivial],
      fun l' hl e he => by rw [h (.leak l' e) ⟨hl, he⟩]⟩⟩

/-- A request reads only the cells that are visible at its level. -/
theorem serve_of_visible {r : Request} (h : ∀ a, d.Visible l a → x a = y a) (J : Set Role) (hl : l ≤ d.levels)
    (lower : min r.level d.levels ≤ l) : d.serve J r x = d.serve J r y :=
  serve_congr (reply_of_visible h J hl le_rfl) le_rfl lower fun valid =>
    reach_le_length J (valid.elim (·.1) (·.1))

/-! ## How far a set of words has got -/

open Classical in
/-- The length of the longest valid word in the set. -/
def position (d : Dealer) (words : Set Word) (x : Session) : ℕ := Nat.findGreatest (tags x · ∈ words) d.length

variable {words words' : Set Word}

open Classical in
theorem position_le (d : Dealer) (words : Set Word) (x : Session) : d.position words x ≤ d.length :=
  Nat.findGreatest_le _

open Classical in
theorem le_position (le : k ≤ d.length) (h : tags x k ∈ words) : k ≤ d.position words x := Nat.le_findGreatest le h

open Classical in
theorem position_mem (h : d.position words x ≠ 0) : tags x (d.position words x) ∈ words :=
  Nat.findGreatest_of_ne_zero (P := (tags x · ∈ words)) rfl h

theorem position_le_position (sub : words ⊆ words') (tag : ∀ i < d.position words x, x (.tag i) = y (.tag i)) :
    d.position words x ≤ d.position words' y := by
  by_cases h : d.position words x = 0
  · omega
  · exact le_position (d.position_le ..) (tags_eq_iff.2 tag ▸ sub (position_mem h))

theorem position_mono (d : Dealer) (sub : words ⊆ words') (x : Session) : d.position words x ≤ d.position words' x :=
  position_le_position sub fun _ _ => rfl

theorem position_congr (hx : d.position words x ≤ k) (hy : d.position words y ≤ k)
    (tag : ∀ i < k, x (.tag i) = y (.tag i)) : d.position words x = d.position words y :=
  Nat.le_antisymm (position_le_position le_rfl fun i hi => tag i (by omega))
    (position_le_position le_rfl fun i hi => (tag i (by omega)).symm)

end EvaluationWithoutOT.Dealer
