import SixRounds.Birthday.Risk.Random

/-!
# The probability that a move is not lucky

Each bad event is a union of events of probability `1 / |W|`. The `cost` of a move is their number. It has three
parts: a big chain at a chosen point must miss the occupied points, a `Tested` chain there must miss the table, and a random
point must miss the `Exposed` ones.
-/

noncomputable section
namespace SixRounds.Birthday
open Classical Network

variable {r : ℕ} {K Tag W X : Type} {net : Network r K Tag W X} {d : Bool} {q t : ℕ} {s : State net}
  {C : Finset (Point r Tag W)}

/-- The cost of one random point: the number of points that it has to miss. -/
def Network.missBound (net : Network r K Tag W X) (q t : ℕ) : ℕ :=
  net.occupiedBound q t + 2 * net.size q + (net.size q * t + (net.occupiedBound q t + q + 2 * net.size q) * t) + q

namespace State

/-- The chain behind `σ` arrives at a point of `P`, and it must not be joined to another chain there: its last two entries lead
to that point, or lead back to one that is occupied or doubled. -/
def Tested (s : State net) (P : Point r Tag W → Prop) (d : Bool) (σ : Vertex r K X) : Prop :=
  2 ≤ ahead d σ ∧ P (net.point d σ) ∧ net.Open s.table (!d) σ ∧
    (s.Lead d (net.move s.table (!d) σ) ∨ ∃ z, (s.Occupied z ∨ s.Doubled z) ∧ s.LeadsTo (!d) (net.move s.table (!d) σ) z)

/-- A random point has to miss `z`. -/
def Exposed (s : State net) (C : Finset (Point r Tag W)) (d : Bool) (z : Point r Tag W) : Prop :=
  (s.Occupied z ∨ s.Beside C z) ∨ ∃ σ, 0 < ahead d σ ∧ net.point d σ = z ∧ 3 ≤ net.reach s.table (!d) σ ∧
    ¬(s.LeadsClear (!d) (net.move s.table (!d) (net.move s.table (!d) σ)) ∧
      ∀ z, s.LeadsTo (!d) (net.move s.table (!d) (net.move s.table (!d) σ)) z → ¬s.Beside C z)

/-- The number of ways in which a move can be unlucky, if its chosen points are `C` and it has `n` random points. -/
def cost (s : State net) (q t : ℕ) (C : Finset (Point r Tag W)) (n : ℕ) : ℕ :=
  (∑ i : Fin r, ∑ d, s.bigEnds C d (before d i) * s.obstacles q d i) +
    (∑ d, {σ | s.Tested (· ∈ C) d σ}.ncard) * net.size q + n * net.missBound q t

variable [Fintype K] [Finite Tag] [Finite W] [Fintype X]

/-- In a whole run, `O(t² m)` chains are tested. -/
theorem Sparse.ncard_tested (hs : s.Sparse q t) {P : Point r Tag W → Prop} (hP : net.Thin (net.size q) P) (d : Bool) :
    {σ | s.Tested P d σ}.ncard ≤ (r - 3) * (net.size q * t) + ((r - 4) * (net.occupiedBound q t * t) + q * t) := by
  refine ncard_le_of_image (net.move s.table d) (ncard_le_add (ncard_levels_le fun j => hs.ncard_leads hP d (j + 1))
    (ncard_le_add (ncard_levels_le fun j => hs.ncard_leads' hs.thin_occupied d (j + 2)) (hs.ncard_leadsTo hs.ncard_doubled !d)
      le_rfl) le_rfl) fun σ ⟨two, mem, o, h⟩ => ⟨_, ?_, hs.valid.move_move' o⟩
  have := o.levels'
  have := ahead_not d σ
  rcases h with lead | ⟨z, occupied | doubled, leads⟩
  · have := lead.1.1.1
    exact .inl ⟨ahead (!d) σ - 2, by omega, by omega, _, mem, lead, by omega, by rw [hs.valid.move_move' o]⟩
  · have := leads.2.1
    exact .inr (.inl ⟨ahead (!d) σ - 3, by omega, by omega, z, occupied, leads⟩)
  · exact .inr (.inr ⟨z, doubled, leads⟩)

/-- A random point has `O(t² m)` points to miss. -/
theorem Sparse.ncard_exposed (hs : s.Sparse q t) (hC : C.card ≤ 2) (d : Bool) (j : ℕ) :
    {z | net.Slot d j z ∧ s.Exposed C d z}.ncard ≤
      net.occupiedBound q t + 2 * net.size q + (net.size q * t + (net.occupiedBound q t + q + 2 * net.size q) * t) := by
  refine ncard_le_add (hs.thin_occupied.or (hs.thin_beside hC) d j)
    (ncard_le_of_image (fun μ => net.point d (net.move s.table d (net.move s.table d μ)))
      (ncard_le_add (hs.ncard_leads (thin_points hs.bounded) d (j - 2))
        (hs.ncard_leads' ((hs.thin_occupied.or hs.thin_doubled).or (hs.thin_beside hC)) d (j - 2)) le_rfl) le_rfl) ?_
  rintro z ⟨slot, h | ⟨σ, pos, rfl, three, bad⟩⟩
  · exact .inl ⟨slot, h⟩
  by_cases anchored : s.Anchored d σ
  · exact .inl ⟨slot, .inl (.inr ⟨d, σ, pos, .inl anchored, rfl⟩)⟩
  obtain ⟨o₁, two⟩ := open_of_le three
  obtain ⟨o₂, one⟩ := open_of_le two
  have := slot.level pos
  have := o₁.levels'
  have := o₂.levels'
  refine .inr ⟨net.move s.table (!d) (net.move s.table (!d) σ), ?_, by simp only [hs.valid.move_move' o₂, hs.valid.move_move' o₁]⟩
  rcases lead_either o₂.back' (open_of_le one).1
    (hs.not_adapted (d := d) (by rwa [hs.anchored_move_iff o₂, hs.anchored_move_iff o₁])) with lead | lead
  · exact .inl ⟨by omega, _, o₁.back'.2, lead, by omega, by rw [hs.valid.move_move' o₂]⟩
  · exact .inr ⟨by omega, by_contra fun no => bad ⟨⟨lead, fun z h =>
      ⟨fun b => no ⟨z, .inl (.inl b), h⟩, fun b => no ⟨z, .inl (.inr b), h⟩⟩⟩, fun z h b => no ⟨z, .inr b, h⟩⟩⟩

namespace Random
variable [Nonempty W] {Ω : Type} [Finite Ω] [Nonempty Ω] {J : Finset (Fin r)} {B : Ω → List (Entry r Tag W)}
  (hB : s.Random C J B) (hs : s.Sparse q t)
include hB

/-- A chain at a chosen point rarely runs into a small set of points. -/
theorem pr_move_mem {σ : Vertex r K X} {P : Point r Tag W → Prop} {k : ℕ} (chosen : net.point d σ ∈ C)
    (hP : {z | net.Slot d (ahead (!d) σ + 1) z ∧ P z}.ncard ≤ k) :
    ((unif Ω).pr fun ω => 2 ≤ ahead d σ ∧ P (net.point d (net.move (B ω) d σ))) ≤ k * chance W := by
  refine pr_le_of_witness (mul_nonneg k.cast_nonneg chance_nonneg) fun _ _ ⟨two, _⟩ => ?_
  refine pr_le_mul _ hP chance_nonneg (fun ω _ h => ?_) fun z _ => hB.pr_move_le two chosen z
  have := Open.levels (net := net) (T := B ω) (d := d) (σ := σ) ⟨by omega, ((hB.batch ω).chosen _ chosen).1⟩
  exact ⟨_, ⟨slot_point (by omega) this.2, h.2⟩, rfl⟩

include hs

/-- The probability that `Lucky.extend` fails in a given round. -/
theorem pr_extend (d : Bool) (i : Fin r) :
    ((unif Ω).pr fun ω => ∃ σ, (ahead (!d) σ + 1 = before d i ∧ 0 < ahead d σ ∧ net.point d σ ∈ C ∧ s.Big C d σ) ∧
      2 ≤ ahead d σ ∧ s.Occupied (net.point d (net.move (B ω) d σ))) ≤
        s.bigEnds C d (before d i) * (s.obstacles q d i * chance W) :=
  pr_le_mul _ le_rfl (mul_nonneg (Nat.cast_nonneg _) chance_nonneg) (fun _ _ => id)
    fun σ h => hB.pr_move_mem h.2.2.1 (by rw [h.1]; exact hs.ncard_occupied d i)

/-- The probability that `Lucky.join` fails. -/
theorem pr_join (d : Bool) :
    ((unif Ω).pr fun ω => ∃ σ, s.Tested (· ∈ C) d σ ∧ 2 ≤ ahead d σ ∧ net.point d (net.move (B ω) d σ) ∈ net.points s.table) ≤
      {σ | s.Tested (· ∈ C) d σ}.ncard * (net.size q * chance W) :=
  pr_le_mul _ le_rfl (mul_nonneg (Nat.cast_nonneg _) chance_nonneg) (fun _ _ => id)
    fun _ h => hB.pr_move_mem (P := (· ∈ net.points s.table)) h.2.1 (thin_points hs.bounded d _)

/-- The probability that `Lucky.miss` or `Lucky.triple` fails at a given random point. -/
theorem pr_exposed (hC : C.card ≤ 2) (d : Bool) (j : ℕ) :
    ((unif Ω).pr fun ω => ∃ z, ((net.Slot d j z ∧ s.Exposed C d z) ∧ z ∉ C) ∧ z ∈ net.points (B ω)) ≤
      (net.missBound q t - q : ℕ) * chance W :=
  pr_le_mul _ ((Set.ncard_mono (Set.sdiff_subset (t := ↑C))).trans ((hs.ncard_exposed hC d j).trans (Nat.add_sub_cancel ..).ge))
    chance_nonneg (fun _ _ => id) fun _ h => hB.pr_point_le h.2

/-- The probability that `Lucky.inner` fails there. This takes two coincidences at once. -/
theorem pr_inner (hN : 1000 * net.size q ^ 2 ≤ Nat.card W) (d : Bool) (j : ℕ) :
    ((unif Ω).pr fun ω => ∃ σ,
      ((ahead (!d) σ = j ∧ 2 ≤ net.reach s.table (!d) σ) ∧ net.w = 2 ∧ 2 ≤ ahead d σ ∧ net.point d σ ∉ C) ∧
      net.Open (B ω) d σ ∧ net.Open s.table d (net.move (B ω) d σ)) ≤ q * chance W := by
  have u := chance_nonneg (W := W)
  refine le_trans (b := (net.size q * net.size q : ℕ) * (net.size q * (chance W * chance W))) ?_ ?_
  · refine pr_le_mul
      (S := {σ | (ahead (!d) σ = j ∧ 2 ≤ net.reach s.table (!d) σ) ∧ net.w = 2 ∧ 2 ≤ ahead d σ ∧ net.point d σ ∉ C}) _
      ((ncard_pair_ends hs.valid hs.bounded d j).trans' (Set.ncard_mono fun _ h => h.1)) (by positivity) (fun _ _ => id) ?_
    rintro σ ⟨-, w, two, random⟩
    exact pr_le_mul _ (thin_points (net := net) hs.bounded d (ahead (!d) σ + 1)) (by positivity)
      (fun ω _ ⟨o, o'⟩ => ⟨_, ⟨slot_point o'.1 o.levels.2, o'.2⟩, o, rfl⟩) fun z _ => hB.pr_blind_le w two random z
  have small : 1000 * (net.size q : ℝ) ^ 2 * chance W ≤ 1 := by
    rw [chance, mul_one_div]; exact div_le_one_of_le₀ (by exact_mod_cast hN) (Nat.cast_nonneg _)
  have size : (net.size q : ℝ) ≤ 1000 * q := by exact_mod_cast Nat.mul_le_mul_right q (by omega : 4 - net.w ≤ 1000)
  calc _ = (net.size q : ℝ) ^ 2 * chance W * (net.size q * chance W) := by push_cast; ring
    _ ≤ (net.size q : ℝ) ^ 2 * chance W * (1000 * q * chance W) := by gcongr
    _ = 1000 * (net.size q : ℝ) ^ 2 * chance W * (q * chance W) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) small

/-- **A move is lucky, except with probability `cost / |W|`.** The set `R` holds the slots of its random points. -/
theorem pr_not_lucky (hN : 1000 * net.size q ^ 2 ≤ Nat.card W) (hC : C.card ≤ 2) {R : Finset (Bool × ℕ)}
    (hR : ∀ ω, ∀ z ∈ net.points (B ω), z ∉ C → ∀ d j, net.Slot d j z → (d, j) ∈ R) :
    ((unif Ω).pr fun ω => ¬s.Lucky C (B ω)) ≤ s.cost q t C R.card * chance W := by
  have extend := pr_le_sum .univ fun i => pr_le_sum .univ fun d => hB.pr_extend hs d i
  have join := pr_le_sum .univ (hB.pr_join hs)
  have miss := pr_le_sum R fun p =>
    (Law.pr_or_le ..).trans (add_le_add (hB.pr_exposed hs hC p.1 p.2) (hB.pr_inner hs hN p.1 p.2))
  refine (le_trans (Law.pr_le_add _ fun ω unlucky => ?_)
    (add_le_add ((Law.pr_or_le ..).trans (add_le_add extend join)) miss)).trans (le_of_eq ?_)
  · -- If none of these events occurs, the five conditions of `Lucky` hold.
    by_contra no
    refine unlucky ⟨fun z mem random => ?_, fun d σ two chosen big occupied => ?_, fun d σ pos chosen two o => ?_,
      fun d σ o random three => ?_, fun w d σ o random two o' => ?_⟩
    · have slot : net.Slot (net.sign z.2.1) _ z := ⟨rfl, fun _ => rfl⟩
      exact not_or.1 fun bad => no (.inr ⟨_, hR ω z mem random _ _ slot, .inl ⟨z, ⟨⟨slot, .inl bad⟩, random⟩, mem⟩⟩)
    · have := Open.levels (net := net) (T := B ω) (d := d) (σ := σ) ⟨by omega, ((hB.batch ω).chosen _ chosen).1⟩
      exact no (.inl (.inl ⟨_, Finset.mem_univ _, d, Finset.mem_univ _, σ,
        ⟨(slot_point (net := net) (by omega) this.2).1.symm, by omega, chosen, big⟩, two, occupied⟩))
    · have := Open.levels (net := net) (T := B ω) ⟨pos, ((hB.batch ω).chosen _ chosen).1⟩
      have ahead : 2 ≤ ahead d σ := by have := o.1; omega
      obtain ⟨o₁, one⟩ := open_of_le two
      have untested h := no (.inl (.inr ⟨d, Finset.mem_univ _, σ, ⟨ahead, chosen, o₁, h⟩, ahead, o.2⟩))
      have free : ¬s.Anchored (!d) σ := fun ⟨c, hc, tip⟩ => by
        rw [Bool.not_not, tip_of_not_open fun o => ((hB.batch ω).chosen _ chosen).2 o.2] at tip
        have := hs.link_end hc !d
        rw [Bool.not_not, ← tip] at this
        omega
      exact ⟨(lead_either o₁.back' (open_of_le one).1 (hs.not_adapted (mt (hs.anchored_move_iff o₁).1 free))).resolve_left
        fun h => untested (.inl h), fun z h => not_or.1 fun bad => untested (.inr ⟨z, bad, h⟩)⟩
    · have slot := slot_point (net := net) o.1 rfl
      exact by_contra fun bad =>
        no (.inr ⟨_, hR ω _ o.2 random _ _ slot, .inl ⟨_, ⟨⟨slot, .inr ⟨σ, o.1, rfl, three, bad⟩⟩, random⟩, o.2⟩⟩)
    · exact no (.inr ⟨_, hR ω _ o.2 random _ _ (slot_point o.1 rfl),
        .inr ⟨σ, ⟨⟨rfl, two⟩, w, by have := o.levels; have := o'.1; dsimp only; omega, random⟩, o, o'⟩⟩)
  · -- The bounds add up to the cost.
    have : ((net.missBound q t - q : ℕ) : ℝ) * chance W + q * chance W = net.missBound q t * chance W := by
      rw [Nat.cast_sub (show q ≤ net.missBound q t from Nat.le_add_left ..)]; ring
    simp only [this, Finset.sum_const, nsmul_eq_mul, cost]
    rw [Nat.cast_add, Nat.cast_add, add_mul, add_mul]
    simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_mul, mul_assoc]

end Random
end State
end SixRounds.Birthday
