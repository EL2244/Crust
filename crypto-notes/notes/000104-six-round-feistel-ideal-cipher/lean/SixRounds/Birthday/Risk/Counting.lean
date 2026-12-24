import SixRounds.Birthday.Game
import SixRounds.Birthday.Risk.Unions

/-!
# Few chains reach length four

Let the table have at most `m` entries of each round, and let at most `t` pairs lead to any point. Of four consecutive entries,
the inner two lead to one of the outer two. So there are only `2 t m` such paths on given rounds (`Sparse.ncard_middle`), and
few points are occupied. Compare the paper's Lemma 22.4.

Points are counted by *slots*. A slot is a round together with the direction from which a chain comes to it. For permutations
this direction is the sign of the point, while a point of a function lies in both slots of its round.
-/

noncomputable section
namespace SixRounds.Birthday
open Classical Network

variable {r : ℕ} {K Tag W X : Type} {net : Network r K Tag W X} {T B : List (Entry r Tag W)} {d : Bool} {j m q t : ℕ}
  {σ μ : Vertex r K X} {z z' : Point r Tag W} {s : State net} {C : Finset (Point r Tag W)}

namespace Network

/-- A chain that moves in the direction `d` may come to the point `z` after `j` rounds. -/
def Slot (net : Network r K Tag W X) (d : Bool) (j : ℕ) (z : Point r Tag W) : Prop :=
  before d z.1 = j ∧ (net.w = 1 → net.sign z.2.1 = d)

theorem slot_point (h : 0 < ahead d σ) (level : ahead (!d) σ = j) : net.Slot d j (net.point d σ) :=
  ⟨by have := net.round_point h; have := ahead_not d σ; omega, (net.sign_point · d σ)⟩

theorem Slot.level (h : net.Slot d j (net.point d σ)) (pos : 0 < ahead d σ) : ahead (!d) σ = j :=
  (slot_point (net := net) pos rfl).1.symm.trans h.1

theorem Slot.round_eq (h : net.Slot d j z) (h' : net.Slot d j z') : z.1 = z'.1 := before_injective (h.1.trans h'.1.symm)

theorem Slot.sign_eq (h : net.Slot d j z) (h' : net.Slot d j z') : net.sign z.2.1 = net.sign z'.2.1 :=
  net.width.elim (fun w => (h.2 w).trans (h'.2 w).symm) fun w => by simp only [net.sign_eq w]

/-- Every slot has at most `m` points with the property `P`. -/
def Thin (net : Network r K Tag W X) (m : ℕ) (P : Point r Tag W → Prop) : Prop := ∀ d j, {z | net.Slot d j z ∧ P z}.ncard ≤ m

variable [Finite Tag] [Finite W]

theorem Thin.mono {P P' : Point r Tag W → Prop} (h : net.Thin m P') (sub : ∀ z, P z → P' z) : net.Thin m P :=
  fun d j => (h d j).trans' (Set.ncard_mono fun z hz => ⟨hz.1, sub z hz.2⟩)

theorem Thin.or {P P' : Point r Tag W → Prop} {m' : ℕ} (h : net.Thin m P) (h' : net.Thin m' P') :
    net.Thin (m + m') fun z => P z ∨ P' z := fun d j => ncard_le_add (h d j) (h' d j) fun _ => and_or_left.1

theorem thin_points (bounded : ∀ i, count T i ≤ m) : net.Thin m (· ∈ net.points T) := fun d j => by
  obtain empty | ⟨z₀, slot, -⟩ := {z | net.Slot d j z ∧ z ∈ net.points T}.eq_empty_or_nonempty
  · simp [empty]
  obtain ⟨S, card, cover⟩ := net.exists_cover T z₀
  grw [← bounded z₀.1, ← card, ← Set.ncard_coe_finset]
  exact Set.ncard_mono fun z hz => cover z hz.2 (hz.1.round_eq slot) fun _ => hz.1.sign_eq slot

variable [Finite K] [Finite X]

/-- At most `m` nontrivial chains end at a given point. -/
theorem ncard_arms (bounded : ∀ i, count T i ≤ m) (d : Bool) (z : Point r Tag W) :
    {σ | 0 < ahead d σ ∧ net.point d σ = z ∧ net.Open T (!d) σ}.ncard ≤ m := by
  refine (thin_points (net := net) bounded (!d) (r - before d z.1)).trans' (Set.ncard_le_ncard_of_injOn (net.point !d) ?_ ?_)
  · rintro σ ⟨pos, rfl, o⟩
    exact ⟨slot_point o.1 (by have := net.round_point pos; rw [Bool.not_not]; omega), o.2⟩
  · exact fun σ hσ τ hτ => net.eq_of_points hσ.1 hσ.2.2.1 hτ.1 (hσ.2.1.trans hτ.2.1.symm)

/-- There are at most `m²` paths on two given rounds. -/
theorem ncard_pairs (bounded : ∀ i, count T i ≤ m) (d : Bool) (j : ℕ) :
    {μ | ahead (!d) μ = j ∧ net.Open T d μ ∧ net.Open T (!d) μ}.ncard ≤ m * m := by
  refine ncard_le_mul _ (thin_points (net := net) bounded d j) ?_ fun z _ => ncard_arms (net := net) bounded d z
  exact fun _ ⟨level, o, o'⟩ => ⟨_, ⟨slot_point o.1 level, o.2⟩, o.1, rfl, o'⟩

/-- So at most `m²` chains of length two or more end at a given level. -/
theorem ncard_pair_ends (hT : net.Valid T) (bounded : ∀ i, count T i ≤ m) (d : Bool) (j : ℕ) :
    {σ | ahead (!d) σ = j ∧ 2 ≤ net.reach T (!d) σ}.ncard ≤ m * m := by
  refine ncard_le_of_image (net.move T d) (ncard_pairs (net := net) bounded d (j - 1)) fun σ ⟨level, two⟩ => ?_
  obtain ⟨o, one⟩ := open_of_le two
  exact ⟨_, ⟨by have := o.levels'; omega, o.back', (open_of_le one).1⟩, hT.move_move' o⟩

/-- The bound on the number of long chains that end after `j` rounds. -/
def longBound (net : Network r K Tag W X) (q t j : ℕ) : ℕ := q + if 4 ≤ j then 2 * t * net.size q else 0

/-- The bound on the number of occupied points in a slot. -/
def occupiedBound (net : Network r K Tag W X) (q t : ℕ) : ℕ := net.size q + net.w * (q + 2 * t * net.size q)

end Network

namespace State

theorem Sound.anchored_move_iff (hs : s.Sound) (o : net.Open s.table d σ) {e : Bool} :
    s.Anchored e (net.move s.table d σ) ↔ s.Anchored e σ := by simp only [Anchored, hs.valid.tip_move o]

theorem Sound.not_adapted (hs : s.Sound) (h : ¬s.Anchored d σ) : σ ∉ s.adapted := fun a =>
  let ⟨c, hc, tip⟩ := hs.adapted_closed σ a
  h ⟨c, hc, tip d⟩

theorem LeadsTo.slot (h : s.LeadsTo d μ z) : net.Slot d (ahead (!d) μ + 1) z := by
  obtain ⟨lead, two, rfl⟩ := h
  have levels := lead.1.2.1.levels
  exact slot_point (by omega) levels.2

/-- A big chain without a cipher query has two entries, and beyond them a point that is defined or chosen. -/
theorem Big.behind (big : s.Big C d σ) (free : ¬s.Anchored d σ) :
    ∃ μ τ, net.Open s.table (!d) σ ∧ μ = net.move s.table (!d) σ ∧ net.Open s.table (!d) μ ∧ τ = net.move s.table (!d) μ ∧
      0 < ahead (!d) τ ∧ (net.point (!d) τ ∈ net.points s.table ∨ net.point (!d) τ ∈ C) := by
  rcases big.resolve_left free with three | ⟨two, pos, mem⟩
  · obtain ⟨o₁, two⟩ := open_of_le three
    obtain ⟨o₂, one⟩ := open_of_le two
    exact ⟨_, _, o₁, rfl, o₂, rfl, (open_of_le one).1.1, .inl (open_of_le one).1.2⟩
  · obtain ⟨o₁, one⟩ := open_of_le two.ge
    have o₂ := (open_of_le one).1
    rw [← o₁.tip_move, ← o₂.tip_move, tip_of_not_open fun o => by
      have := o₁.reach_move; have := o₂.reach_move; have := open_iff.1 o; omega] at pos mem
    exact ⟨_, _, o₁, rfl, o₂, rfl, pos, .inr mem⟩

/-- Two adjacent entries from different moves lead one way or the other. -/
theorem lead_either (o : net.Open s.table d μ) (o' : net.Open s.table (!d) μ) (h : μ ∉ s.adapted) : s.Lead d μ ∨ s.Lead (!d) μ :=
  (rising_or o o').imp (⟨·, h⟩) (⟨·, h⟩)

/-- What the counting arguments assume. -/
structure Sparse (s : State net) (q t : ℕ) : Prop extends s.Sound, s.Good q t where
  links : s.links.card ≤ q
  bounded : ∀ i, count s.table i ≤ net.size q

/-- The number of long chains that arrive after `j` rounds. -/
def longEnds (s : State net) (d : Bool) (j : ℕ) : ℕ := {σ | ahead (!d) σ = j ∧ s.LongEnd d σ}.ncard

/-- The number of chains that will be added to these when the points of `C` are defined. -/
def bigEnds (s : State net) (C : Finset (Point r Tag W)) (d : Bool) (j : ℕ) : ℕ :=
  {σ | ahead (!d) σ + 1 = j ∧ 0 < ahead d σ ∧ net.point d σ ∈ C ∧ s.Big C d σ}.ncard

/-- A bound on the number of occupied points that a chain can run into in the round `i`. -/
def obstacles (s : State net) (q : ℕ) (d : Bool) (i : Fin r) : ℕ :=
  net.size q + (s.longEnds d (before d i) + (net.w - 1) * s.longEnds (!d) (before (!d) i))

namespace Sparse
variable (hs : s.Sparse q t) {P : Point r Tag W → Prop}
include hs

theorem ncard_doubled : {z | s.Doubled z}.ncard ≤ q := le_of_add_le_left hs.accidents

variable [Finite K] [Finite X]

theorem ncard_anchored (d : Bool) (j : ℕ) : {σ | ahead (!d) σ = j ∧ s.Anchored d σ}.ncard ≤ q := by
  grw [← hs.links, ← Set.ncard_coe_finset, ← Set.ncard_image_le (f := fun c : Link r K X => c d) s.links.finite_toSet]
  exact Set.ncard_le_ncard_of_injOn (net.tip s.table !d) (fun _ ⟨_, c, hc, h⟩ => ⟨c, hc, h.symm⟩)
    fun _ h _ h' tip => hs.valid.eq_of_tip_eq tip (h.1.trans h'.1.symm)

variable [Finite Tag] [Finite W]

/-- At most `m t` pairs lead to any `m` points. -/
theorem ncard_leadsTo {S : Set (Point r Tag W)} (hS : S.ncard ≤ m) (d : Bool) : {μ | ∃ z ∈ S, s.LeadsTo d μ z}.ncard ≤ m * t :=
  ncard_le_mul (fun z => {μ | ∃ g, s.LeadsTo d μ (z.1, g, z.2.2)}) hS (fun _ ⟨z, hz, h⟩ => ⟨z, hz, _, h⟩)
    fun z _ => hs.leads d z.1 z.2.2

theorem ncard_leads (hP : net.Thin m P) (d : Bool) (j : ℕ) :
    {μ | ahead (!d) μ = j ∧ ∃ z, P z ∧ s.LeadsTo d μ z}.ncard ≤ m * t := by
  refine (hs.ncard_leadsTo (hP d (j + 1)) d).trans' (Set.ncard_mono ?_)
  rintro μ ⟨rfl, z, hz, leads⟩
  exact ⟨z, ⟨leads.slot, hz⟩, leads⟩

theorem ncard_leads' (hP : net.Thin m P) (d : Bool) (j : ℕ) :
    {μ | ahead (!d) μ = j ∧ ∃ z, P z ∧ s.LeadsTo (!d) μ z}.ncard ≤ m * t :=
  (hs.ncard_leads hP (!d) (r - j)).trans' (Set.ncard_mono fun μ ⟨level, h⟩ => ⟨by have := ahead_not (!d) μ; omega, h⟩)

/-- **Few chains reach length four.** A pair whose next points on both sides are in `P` leads to one of them. -/
theorem ncard_middle (hP : net.Thin m P) (d : Bool) (j : ℕ) :
    {μ | ahead (!d) μ = j ∧ μ ∉ s.adapted ∧ ∀ e, net.Open s.table e μ ∧
      0 < ahead e (net.move s.table e μ) ∧ P (net.point e (net.move s.table e μ))}.ncard ≤ 2 * t * m := by
  refine (ncard_le_add (hs.ncard_leads hP d j) (hs.ncard_leads' hP d j) ?_).trans_eq (by ring)
  rintro μ ⟨level, free, h⟩
  have leads (e) (lead : s.Lead e μ) : ∃ z, P z ∧ s.LeadsTo e μ z :=
    ⟨_, (h e).2.2, lead, by have := (h e).1.levels; have := (h e).2.1; omega, rfl⟩
  exact (lead_either (h d).1 (h !d).1 free).imp (⟨level, leads _ ·⟩) (⟨level, leads _ ·⟩)

/-- There are few long chains, even counting those that the next move extends or creates at its chosen points. -/
theorem longEnds_add_bigEnds (new : ∀ z ∈ C, z ∉ net.points s.table)
    (thin : net.Thin (net.size q) fun z => z ∈ net.points s.table ∨ z ∈ C) (d : Bool) (j : ℕ) :
    s.longEnds d j + s.bigEnds C d j ≤ net.longBound q t j := by
  rcases j with _ | j
  · refine (hs.ncard_anchored d 0).trans' (add_le_ncard (fun σ ⟨level, h⟩ => ⟨level, h.resolve_right ?_⟩) (by simp))
    have := net.reach_add s.table (!d) σ
    omega
  -- One round earlier, each of these chains is big, and passes a point that is defined or chosen.
  let passes (P : Point r Tag W → Prop) := {σ | ahead (!d) σ = j ∧ 0 < ahead d σ ∧ P (net.point d σ) ∧ s.Big C d σ}
  have old : s.longEnds d (j + 1) ≤ (passes (· ∈ net.points s.table)).ncard := by
    refine ncard_le_of_image (net.move s.table d) le_rfl fun σ ⟨level, long⟩ => ?_
    have o : net.Open s.table (!d) σ := open_iff.2 <| by
      rcases long with ⟨c, hc, tip⟩ | four
      · have := tip ▸ net.reach_add s.table (!d) σ
        have := hs.link_start c hc d
        have := ahead_not d (c d)
        omega
      · omega
    exact ⟨_, ⟨by have := o.levels'; omega, o.back'.1, o.back'.2,
      long.imp (hs.anchored_move_iff o).2 fun _ => .inl (by have := o.reach_move; omega)⟩, hs.valid.move_move' o⟩
  refine (Nat.add_le_add_right old _).trans <| le_trans (add_le_ncard (S := passes fun z => z ∈ net.points s.table ∨ z ∈ C)
    (fun σ ⟨a, b, c, e⟩ => ⟨a, b, .inl c, e⟩) fun σ ⟨a, b, c, e⟩ => ⟨⟨by omega, b, .inr c, e⟩, fun h => new _ c h.2.2.1⟩) ?_
  refine ncard_le_add (B := {σ ∈ passes fun z => z ∈ net.points s.table ∨ z ∈ C | ¬s.Anchored d σ})
    (hs.ncard_anchored d j) ?_ fun σ h => (_root_.em _).imp (⟨h.1, ·⟩) (⟨h, ·⟩)
  -- Without a cipher query, the last two entries of a big chain are a middle pair.
  split_ifs with four
  · refine ncard_le_of_image (net.move s.table d) (hs.ncard_middle thin d (j - 1)) fun σ ⟨⟨level, pos, mem, big⟩, free⟩ => ?_
    obtain ⟨_, _, o₁, rfl, o₂, rfl, far⟩ := big.behind free
    exact ⟨_, ⟨by have := o₁.levels'; omega, hs.not_adapted (mt (hs.anchored_move_iff o₁).1 free),
      forall_dir d (by rw [hs.valid.move_move' o₁]; exact ⟨o₁.back', pos, mem⟩) ⟨o₂, far⟩⟩, hs.valid.move_move' o₁⟩
  · rw [Nat.le_zero, Set.ncard_eq_zero, Set.eq_empty_iff_forall_notMem]
    rintro σ ⟨⟨level, -, -, big⟩, free⟩
    obtain ⟨_, _, o₁, rfl, o₂, rfl, pos, -⟩ := big.behind free
    have := o₁.levels'
    have := o₂.levels'
    omega

/-- **There are few long chains.** -/
theorem longEnds_le (d : Bool) (j : ℕ) : s.longEnds d j ≤ net.longBound q t j :=
  le_trans (Nat.le_add_right ..) (hs.longEnds_add_bigEnds (C := ∅) (by simp) ((thin_points hs.bounded).mono (by simp)) d j)

/-- An occupied point is defined or is the end of a long chain. For functions, that chain may come from either side. -/
theorem ncard_occupied (d : Bool) (i : Fin r) :
    {z | net.Slot d (before d i) z ∧ s.Occupied z}.ncard ≤ s.obstacles q d i := by
  let ends (e) := net.point e '' {σ | ahead (!e) σ = before e i ∧ s.LongEnd e σ}
  have few (e) : (ends e).ncard ≤ s.longEnds e (before e i) := Set.ncard_image_le
  have other : {z | net.w = 2 ∧ z ∈ ends !d}.ncard ≤ (net.w - 1) * s.longEnds (!d) (before (!d) i) := by
    rcases net.width with w | w <;> simp [w, few]
  refine ncard_le_add (thin_points (net := net) hs.bounded d (before d i)) (ncard_le_add (few d) other le_rfl) ?_
  rintro z ⟨slot, mem | ⟨e, σ, pos, long, rfl⟩⟩
  · exact .inl ⟨slot, mem⟩
  have level : ahead (!e) σ = before e i := by rw [← before_injective slot.1]; exact (slot_point pos rfl).1.symm
  rcases Bool.eq_or_eq_not e d with rfl | rfl
  · exact .inr (.inl ⟨σ, ⟨level, long⟩, rfl⟩)
  · exact .inr (.inr ⟨net.width.resolve_left fun w => by simpa [net.sign_point w] using slot.2 w, σ, ⟨level, long⟩, rfl⟩)

/-- So few points are occupied. -/
theorem thin_occupied : net.Thin (net.occupiedBound q t) s.Occupied := fun d j => by
  obtain empty | ⟨z, ⟨rfl, -⟩, -⟩ := {z | net.Slot d j z ∧ s.Occupied z}.eq_empty_or_nonempty
  · simp [empty]
  have le (d j) : s.longEnds d j ≤ q + 2 * t * net.size q := (hs.longEnds_le d j).trans (by unfold longBound; split_ifs <;> omega)
  grw [hs.ncard_occupied, obstacles, occupiedBound, le, le]
  rcases net.width with w | w <;> rw [w] <;> omega

omit [Finite K] [Finite X] in
theorem thin_doubled : net.Thin q s.Doubled := fun _ _ => hs.ncard_doubled.trans' (Set.ncard_mono fun _ h => h.2)

/-- Each chosen point is the end of at most `m` nontrivial chains on either side. -/
theorem thin_beside (hC : C.card ≤ 2) : net.Thin (2 * net.size q) (s.Beside C) := fun d j => by
  -- The direction in which a chain runs from the slot to a point `z`.
  let toward (z : Point r Tag W) := if j < before d z.1 then d else !d
  refine ncard_le_mul _ ((Set.ncard_coe_finset C).trans_le hC) ?_ fun z _ => ncard_le_of_image
    (fun σ => net.point (!toward z) (net.tip s.table (!toward z) σ)) (ncard_arms (net := net) hs.bounded (toward z) z) le_rfl
  rintro _ ⟨slot, e, σ, pos, mem, o, pos', rfl⟩
  have : toward (net.point e σ) = e := by
    have := slot.1
    have := net.round_point pos
    have := net.round_point pos'
    have := net.reach_add s.table (!e) σ
    have := ahead_not e σ
    have := before_not e (net.point e σ).1
    have := before_not e (net.point (!e) (net.tip s.table (!e) σ)).1
    rcases Bool.eq_or_eq_not d e with rfl | rfl
    · exact ite_eq_left (by omega)
    · exact (ite_eq_right (by omega)).trans (Bool.not_not e)
  exact ⟨_, mem, σ, by rw [this]; exact ⟨⟨pos, rfl, o⟩, rfl⟩⟩

/-- The simulator makes few queries. -/
theorem ncard_checked (d : Bool) : {σ | s.Checked d σ}.ncard ≤ 3 * t * net.size q := by
  have thin := thin_points (net := net) hs.bounded
  refine (ncard_le_add
    (ncard_le_of_image (fun μ => net.move s.table (!d) (net.move s.table (!d) μ)) (hs.ncard_middle thin d 2) le_rfl)
    (ncard_le_of_image (net.move s.table !d) (hs.ncard_leads thin d 1) le_rfl) ?_).trans (le_of_eq (by ring))
  rintro σ ⟨level, ⟨four, free⟩ | ⟨three, lead⟩⟩ <;> have := ahead_not d σ
  · obtain ⟨o₁, three⟩ := open_of_le four
    obtain ⟨o₂, two⟩ := open_of_le three
    obtain ⟨o₃, one⟩ := open_of_le two
    exact .inl ⟨_, ⟨by have := o₁.levels; have := o₂.levels; omega, free,
      forall_dir d ⟨o₃, (open_of_le one).1⟩ ⟨o₂.back, by rw [hs.valid.move_move o₂]; exact o₁.back⟩⟩,
      by simp only [hs.valid.move_move o₂, hs.valid.move_move o₁]⟩
  · obtain ⟨o₁, two⟩ := open_of_le three
    obtain ⟨o₂, one⟩ := open_of_le two
    have o₃ := (open_of_le one).1
    exact .inr ⟨_, ⟨by have := o₁.levels; omega, _, o₃.2, lead, by have := o₂.levels; have := o₃.1; omega, rfl⟩,
      hs.valid.move_move o₁⟩

end Sparse
end State
end SixRounds.Birthday
