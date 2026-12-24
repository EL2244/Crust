import SixRounds.Birthday.Game
import SixRounds.Birthday.Paths
import SixRounds.Birthday.Words

/-!
# The two moves that add entries

A draw adds one entry, and the filling of a gap adds `2 w`. Both are batches (`batch_draw`, `batch_fill`), so that they can be
analysed together. The rest of the file records what a lucky batch preserves, and that it hardly ever reaches a chain from both
ends at once (`Batch.isolated`).
-/

noncomputable section
namespace SixRounds.Birthday
open Classical Network

variable {r : ℕ} {K Tag W X : Type} {net : Network r K Tag W X} {T B : List (Entry r Tag W)} {d : Bool}
  {σ τ : Vertex r K X} {z z' : Point r Tag W} {e e' : Entry r Tag W} {ys : List W}

namespace State
variable {s : State net} {C : Finset (Point r Tag W)} {c : Link r K X}

theorem Sound.link_end (hs : s.Sound) (hc : c ∈ s.links) (d : Bool) : ahead (!d) (c d) = 0 := by
  have := hs.link_start c hc d; have := ahead_not d (c d); omega

theorem Sound.link_not_open (hs : s.Sound) (hc : c ∈ s.links) : ¬net.Open T (!d) (c d) := fun h =>
  h.1.ne' (hs.link_end hc d)

theorem Sound.link_reach (hs : s.Sound) (hc : c ∈ s.links) (d : Bool) :
    net.reach s.table d (c d) + ahead d (net.tip s.table d (c d)) = r := (net.reach_add ..).trans (hs.link_start c hc d)

/-- Six entries do not complete a chain. -/
theorem Sound.not_joins (hs : s.Sound) (hc : c ∈ s.links) (short : net.reach s.table d (c d) ≤ 6) : ¬net.Joins s.table c := by
  intro joins
  have := joins d ▸ hs.link_reach hc d
  have : ahead d (c !d) = 0 := by simpa using hs.link_end hc !d
  have := net.rounds
  have := net.width
  omega

/-- A complete chain stays complete. -/
theorem Sound.joins_stay (hs : s.Sound) (hc : c ∈ s.links) (h : net.Joins s.table c)
    (hT : net.Valid (s.table ++ B)) : net.Joins (s.table ++ B) c := fun d =>
  (hT.tip_stays (by simpa only [h d, Bool.not_not] using hs.link_not_open (T := B) (d := !d) hc)).trans (h d)

/-! ## Filling a gap -/

/-- The filled gap is a path from one tip to the other. -/
theorem Sound.gapFill_eq (hs : s.Sound) (hc : c ∈ s.links)
    (six : net.reach s.table d (c d) + net.reach s.table (!d) (c !d) = 6) (len : ys.length = net.w) :
    ∃ zs, ys <+: zs ∧ s.gapFill c d ys = net.path d (net.tip s.table d (c d)) zs ∧ zs.length = 2 * net.w ∧
      zs.length ≤ ahead d (net.tip s.table d (c d)) ∧ net.walk d (net.tip s.table d (c d)) zs = net.tip s.table (!d) (c !d) := by
  have := hs.link_reach hc d
  have := hs.link_reach hc !d
  have := ahead_not d (net.tip s.table (!d) (c !d))
  have := net.rounds
  have length (σ x) : (ys ++ net.solve d σ x).length = 2 * net.w := by simp [net.length_solve]; omega
  have le (σ x) : (ys ++ net.solve d σ x).length ≤ ahead d (net.tip s.table d (c d)) := by rw [length]; omega
  refine ⟨_, List.prefix_append .., rfl, length .., le .., vertex_eq (d := d) ?_ (by rw [key_walk]; simp [hs.link_key c hc]) ?_⟩
  · refine Nat.add_right_cancel ((net.ahead_walk (le ..)).trans ?_)
    rw [length]; omega
  · have := net.ahead_walk (d := d) (σ := net.tip s.table d (c d)) (ys := ys) (by omega)
    rw [walk, List.foldl_append]
    exact net.walk_solve (σ := net.walk d _ ys) (by omega) _

/-- Filling the gap completes the chain. -/
theorem Sound.joins_gapFill (hs : s.Sound) (hc : c ∈ s.links)
    (six : net.reach s.table d (c d) + net.reach s.table (!d) (c !d) = 6) (len : ys.length = net.w)
    (hT : net.Valid (s.table ++ s.gapFill c d ys)) : net.Joins (s.table ++ s.gapFill c d ys) c := by
  obtain ⟨zs, -, eq, -, le, arrive⟩ := hs.gapFill_eq hc six len
  have same := hT.tip_walk (fun e h => List.mem_append_right _ (eq ▸ h)) le
  simp only [arrive, hT.tip_append] at same
  refine forall_dir d ?_ ?_
  · rw [← same]; exact tip_of_not_open (by simpa using hs.link_not_open (d := !d) hc)
  · rw [same, Bool.not_not]; exact tip_of_not_open (hs.link_not_open hc)

theorem mem_gapEnds (d : Bool) : z ∈ s.gapEnds c ↔
    z = net.point d (net.tip s.table d (c d)) ∨ z = net.point (!d) (net.tip s.table (!d) (c !d)) := by
  simp only [gapEnds, Finset.mem_image, Finset.mem_univ, true_and, Bool.exists_bool]
  cases d <;> grind

variable [Fintype K] [Fintype X]

/-! ## The two moves are batches -/

/-- A draw at a new point is a batch. -/
theorem batch_draw (hz : z ∉ net.points s.table) (y : W) : s.Batch {z} [(z, y)] := by
  have round {z'} (h : z' ∈ net.points [(z, y)]) : z'.1 = z.1 := by
    rcases mem_both.1 (answer_mem h) with h | h <;> simpa only [net.round_flip] using congrArg (·.1.1) (List.mem_singleton.1 h)
  refine ⟨by simp [points_singleton, hz], by simp, fun _ σ h => ?_, fun w => ⟨z.1, ?_⟩, fun w e he => ?_, fun _ a ha b hb => ?_⟩
  · have := round (h true).2 ▸ net.round_point (h true).1
    have := round (h (!true)).2 ▸ net.round_point (h (!true)).1
    have := before_not true z.1
    have := ahead_not true σ
    omega
  · simp only [points_singleton, net.flip_eq w]; grind
  · have ne : (net.flip (z, y)).1 ≠ z := fun h => by simpa [h] using net.sign_flip w (z, y)
    obtain rfl | rfl : e = (z, y) ∨ e = net.flip (z, y) := by simpa [both] using he
    all_goals simp [ne, net.flip_flip]
  · rw [Finset.mem_singleton.1 ha, round hb]; exact .inl rfl

/-- The filling of a gap is a batch. -/
theorem batch_fill (hs : s.Sound) (hc : c ∈ s.links) (six : net.reach s.table d (c d) + net.reach s.table (!d) (c !d) = 6)
    (len : ys.length = net.w) : s.Batch (s.gapEnds c) (s.gapFill c d ys) := by
  have joins := hs.joins_gapFill hc six len
  have ends z := mem_gapEnds (s := s) (c := c) (z := z) d
  obtain ⟨zs, -, eq, length, le, arrive⟩ := hs.gapFill_eq hc six len
  rw [eq] at joins ⊢
  set a := net.tip s.table d (c d)
  set b := net.tip s.table (!d) (c !d)
  have nodup := nodup_path (net := net) le
  have gap := arrive ▸ net.ahead_walk le
  have w := net.width
  have := ahead_not d a
  have := ahead_not d b
  have same := arrive ▸ (valid_of_nodup nodup).tip_walk (fun _ h => h) le
  have oa := open_of_tip_eq (same d) (by omega)
  have ob := open_of_tip_eq (same !d).symm (by omega)
  have ra := net.round_point oa.1
  have rb := net.round_point ob.1
  have := before_not d (net.point (!d) b).1
  have range {z} (h : z ∈ net.points (net.path d a zs)) := round_of_mem_points_path le h
  -- The chosen points are recognized by their rounds and signs.
  have chosen {z} (h : z ∈ net.points (net.path d a zs)) : z ∈ s.gapEnds c ↔
      before d z.1 + ahead d a = r ∧ (net.w = 1 → net.sign z.2.1 = d) ∨
        before d z.1 + ahead d b + 1 = r ∧ (net.w = 1 → net.sign z.2.1 = !d) := by
    refine (ends z).trans (or_congr ⟨?_, fun h' => ?_⟩ ⟨?_, fun h' => ?_⟩)
    · rintro rfl; exact ⟨ra, fun w => net.sign_point w ..⟩
    · exact point_unique (d := d) nodup h oa.2 (by omega) fun w => by rw [h'.2 w, net.sign_point w]
    · rintro rfl; exact ⟨by omega, fun w => net.sign_point w ..⟩
    · exact point_unique (d := d) nodup h ob.2 (by omega) fun w => by rw [h'.2 w, net.sign_point w]
  refine ⟨fun z h => ?_, nodup, fun hT σ h => ?_, fun w => ?_, fun w e he => ?_, fun w z hz z' hz' => ?_⟩
  · rcases (ends z).1 h with rfl | rfl
    exacts [⟨oa.2, fun h => not_open_tip _ _ _ ⟨oa.1, h⟩⟩, ⟨ob.2, fun h => not_open_tip _ _ _ ⟨ob.1, h⟩⟩]
  · -- A vertex between two new entries lies on the completed chain.
    obtain ⟨xs, xs', rfl, rfl⟩ := exists_walk_eq le h
    refine ⟨c, hc, fun e => ?_⟩
    rw [add_table, hT.tip_walk (fun _ h => by simp [path_append, h]) (le_trans (by simp) le), hT.tip_append]
    rcases Bool.eq_or_eq_not e d with rfl | rfl
    · exact tip_of_not_open (hs.link_not_open hc)
    · simpa using joins hT d
  · refine ⟨if d then r - ahead d a else ahead d b, fun z h => ?_⟩
    have := range h
    have := z.1.2
    rw [chosen h]
    cases d <;> simp [before, w] at * <;> omega
  · have := range (mem_points he)
    rw [chosen (mem_points he), chosen (mem_points (flip_mem_both he)), net.round_flip, net.sign_flip w]
    rcases Bool.eq_or_eq_not (net.sign e.1.2.1) d with h | h <;> simp [h, w] <;> omega
  · have := range hz'
    have := before_not d z'.1
    rcases (ends z).1 hz with rfl | rfl <;> rw [net.sign_point w] <;> omega

/-! ## What is preserved -/

/-- A lucky move overwrites nothing. -/
theorem Batch.new (hB : s.Batch C B) (lucky : s.Lucky C B) : ∀ z ∈ net.points B, z ∉ net.points s.table := fun z h =>
  if hz : z ∈ C then (hB.chosen z hz).2 else fun old => (lucky.miss z h hz).1 (.inl old)

theorem Batch.valid (hB : s.Batch C B) (hs : s.Sound) (lucky : s.Lucky C B) : net.Valid (s.table ++ B) :=
  hs.valid.append (valid_of_nodup hB.rounds) (hB.new lucky)

theorem Anchored.add (h : s.Anchored d σ) (hs : s.Sound) (hT : net.Valid (s.table ++ B)) : (s.add C B).Anchored d σ :=
  let ⟨c, hc, h⟩ := h
  ⟨c, hc, (hT.tip_stays (h ▸ hs.link_not_open hc)).trans h⟩

theorem Closed.add (h : s.Closed σ) (hs : s.Sound) (hT : net.Valid (s.table ++ B)) : (s.add C B).Closed σ :=
  let ⟨c, hc, h⟩ := h
  ⟨c, hc, fun d => (hT.tip_stays (h d ▸ hs.link_not_open hc)).trans (h d)⟩

theorem LongEnd.add (h : s.LongEnd d σ) (hs : s.Sound) (hT : net.Valid (s.table ++ B)) : (s.add C B).LongEnd d σ :=
  h.imp (·.add hs hT) (·.trans (hT.reach_le_append ..))

theorem Occupied.add (h : s.Occupied z) (hs : s.Sound) (hT : net.Valid (s.table ++ B)) : (s.add C B).Occupied z :=
  h.imp (fun h => by simp [h]) fun ⟨d, σ, pos, long, eq⟩ => ⟨d, σ, pos, long.add hs hT, eq⟩

theorem Lead.add (h : s.Lead d σ) (new : ∀ z ∈ net.points B, z ∉ net.points s.table) : (s.add C B).Lead d σ :=
  ⟨h.1.append, fun a => a.elim h.2 fun o => new _ (o d).2 h.1.2.1.2⟩

theorem LeadsTo.add (h : s.LeadsTo d σ z) (new : ∀ z ∈ net.points B, z ∉ net.points s.table) : (s.add C B).LeadsTo d σ z :=
  ⟨h.1.add new, h.2.1, by rw [add_table, h.1.1.2.1.move_append, h.2.2]⟩

theorem Checked.add (h : s.Checked d σ) (hT : net.Valid (s.table ++ B)) (new : ∀ z ∈ net.points B, z ∉ net.points s.table) :
    (s.add C B).Checked d σ := by
  have le := hT.reach_le_append d σ
  have o₁ : net.Open s.table d σ := open_iff.2 (by have := h.2; omega)
  have := o₁.reach_move
  have o₂ : net.Open s.table d (net.move s.table d σ) := open_iff.2 (by have := h.2; omega)
  have := o₂.reach_move
  have o₃ : net.Open s.table d (net.move s.table d (net.move s.table d σ)) := open_iff.2 (by have := h.2; omega)
  rw [Checked, add_table, o₁.move_append, o₂.move_append]
  exact ⟨h.1, h.2.imp (fun h => ⟨by omega, fun a => a.elim h.2 fun o => new _ (o d).2 o₃.2⟩) fun h => ⟨by omega, h.2.add new⟩⟩

/-! ## Chains that touch two new entries -/

/-- `Batch.functions`, with the rounds counted in either direction. -/
theorem Batch.functions' (hB : s.Batch C B) (w : net.w = 2) (d : Bool) : ∃ j : ℤ, ∀ z ∈ net.points B,
    (z ∈ C → before d z.1 = j ∨ before d z.1 = j + 3) ∧ (z ∉ C → before d z.1 = j + 1 ∨ before d z.1 = j + 2) := by
  obtain ⟨j, h⟩ := hB.functions w
  refine ⟨if d then j else r - 4 - j, fun z hz => ⟨fun c => ?_, fun c => ?_⟩⟩
  · have := (h z hz).1 c; have := z.1.2; cases d <;> simp [before] <;> omega
  · have := (h z hz).2 c; have := z.1.2; cases d <;> simp [before] <;> omega

/-- New entries of permutations lie in adjacent rounds. -/
theorem Batch.near (hB : s.Batch C B) (w : net.w = 1) (hz : z ∈ net.points B) (hz' : z' ∈ net.points B) (d : Bool) :
    before d z.1 ≤ before d z'.1 + 1 := by
  obtain ⟨a, ha, round⟩ : ∃ a ∈ C, a.1 = z.1 := if h : z ∈ C then ⟨z, h, rfl⟩ else
    ⟨_, not_not.1 (mt (hB.one_chosen w _ (answer_mem hz)).2 h), net.round_flip _⟩
  have h := round ▸ hB.outermost w a ha z' hz'
  have := before_not d z.1
  have := before_not d z'.1
  rcases Bool.eq_or_eq_not (net.sign a.2.1) d with e | e <;> rw [e] at h <;> omega

/-- A nontrivial chain has new entries at both ends only if it has length two and lies between the two chosen points of a
Feistel gap. -/
theorem Batch.isolated (hB : s.Batch C B) (hs : s.Sound) (lucky : s.Lucky C B) (front : net.Open B d σ)
    (old : net.Open s.table (!d) σ) (back : net.Open B (!d) (net.tip s.table (!d) σ)) :
    net.w = 2 ∧ net.reach s.table (!d) σ = 2 ∧ net.point d σ ∈ C ∧ net.point (!d) (net.tip s.table (!d) σ) ∈ C := by
  have far := before_far front.1 back.1
  have pos := open_iff.1 old
  rcases net.width with w | w
  · have := hB.near w front.2 back.2 d; omega
  obtain ⟨j, h⟩ := hB.functions' w d
  have h₁ := h _ front.2
  have h₂ := h _ back.2
  have tip : net.tip s.table d (net.tip s.table (!d) σ) = σ := by
    rw [hs.valid.tip_tip, tip_of_not_open fun o => hB.new lucky _ front.2 o.2]
  by_cases c₁ : net.point d σ ∈ C <;> by_cases c₂ : net.point (!d) (net.tip s.table (!d) σ) ∈ C
  · exact ⟨w, by have := h₁.1 c₁; have := h₂.1 c₂; omega, c₁, c₂⟩
  · exact ((lucky.miss _ back.2 c₂).2 ⟨d, σ, front.1, c₁, old, back.1, rfl⟩).elim
  · refine ((lucky.miss _ front.2 c₁).2 ⟨!d, _, back.1, c₂, ?_⟩).elim
    rw [Bool.not_not, tip, open_iff, hs.valid.reach_tip']
    exact ⟨by omega, front.1, rfl⟩
  · have := h₁.2 c₁; have := h₂.2 c₂; omega

end State
end SixRounds.Birthday
