import SixRounds.Birthday.Risk.Step
import SixRounds.Birthday.Risk.Trials

/-!
# The game rarely fails

The `risk` of a state bounds the probability that the game fails later on. For each of the three moves, `1 - risk` is at most its
mean after the move, with unlucky outcomes counted as 0. So the risk at the start bounds the probability of a failure in the
whole run. This replaces the paper's union bounds over a run (Lemmas 22.2 and 22.5).
-/

noncomputable section
namespace SixRounds.Birthday.State
open Classical Network

variable {r : ℕ} {K Tag W X : Type} {net : Network r K Tag W X} [Fintype K] [Finite Tag] [Fintype W] [Fintype X]
  {s : State net} {q t : ℕ}

/-- In a good state the simulator has made at most `6 t m` different queries. -/
theorem card_checked_le (hs : s.Sound) (good : s.Good q t) (bounded : ∀ i, count s.table i ≤ net.size q)
    (links : s.links.card ≤ q) :
    (Finset.univ.filter fun p : Bool × Vertex r K X => s.Checked p.1 p.2).card ≤ 6 * t * net.size q := by
  have side (d) := ncard_le_of_image (d, ·) (Sparse.ncard_checked ⟨hs, good, links, bounded⟩ d) le_rfl
  rw [← Set.ncard_coe_finset]
  exact (ncard_le_add (side true) (side false) (by rintro ⟨_ | _, σ⟩ <;> simp)).trans_eq (by ring)

section
variable [Nonempty W]

/-- Drawing one entry. -/
theorem risk_draw (hN : 1000 * net.size q ^ 2 ≤ Nat.card W) (hs : s.Sound) (links : s.links.card ≤ q)
    (bounded : ∀ i, count s.table i ≤ net.size q) {z : Point r Tag W} (hz : z ∉ net.points s.table)
    (room : count s.table z.1 < net.size q) {φ : W → ℝ} (h0 : ∀ y, 0 ≤ φ y)
    (h : ∀ y, s.Lucky {z} [(z, y)] → 1 - (s.add {z} [(z, y)]).risk q t ≤ φ y) : 1 - s.risk q t ≤ (unif W).ex φ := by
  rcases le_or_gt 1 (s.risk q t) with lost | lt
  · linarith [(unif W).ex_nonneg φ h0]
  have sparse : s.Sparse q t := ⟨hs, good_of_risk_lt lt, links, bounded⟩
  replace room : ∀ i ∈ ({z.1} : Finset (Fin r)), count s.table i < net.size q := by simpa using room
  rcases net.width with w | w
  · exact (random_draw hz).risk_le_of_permutations sparse room w hN (by simp) (by simp) h0 h
  refine (random_draw hz).risk_le sparse room hN (by simp) (R := ∅) (n := 0) le_rfl (fun y z' mem random => ?_)
    sparse.randomPoints_le (fun y lucky => ?_) h0 h
  · exact (random (by simpa [points_singleton, net.flip_eq w] using mem)).elim
  · rw [randomPoints, randomPoints, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact Nat.mul_le_mul_left 8 (Set.ncard_mono fun c h => ⟨h.1, hs.joins_stay h.1 h.2 ((batch_draw hz y).valid hs lucky)⟩)

/-- Filling the gap of a chain through a cipher query. -/
theorem risk_fill (hN : 1000 * net.size q ^ 2 ≤ Nat.card W) (hs : s.Sound) (links : s.links.card ≤ q)
    (room : ∀ i, count s.table i < net.size q) {c : Link r K X} (hc : c ∈ s.links) (d : Bool)
    (six : net.reach s.table d (c d) + net.reach s.table (!d) (c !d) = 6) {φ : List W → ℝ} (h0 : ∀ ys, 0 ≤ φ ys)
    (h : ∀ ys, ys.length = net.w → s.Lucky (s.gapEnds c) (s.gapFill c d ys) →
      1 - (s.add (s.gapEnds c) (s.gapFill c d ys)).risk q t ≤ φ ys) : 1 - s.risk q t ≤ (words W net.w).ex φ := by
  rcases le_or_gt 1 (s.risk q t) with lost | lt
  · linarith [(words W net.w).ex_nonneg φ h0]
  have sparse : s.Sparse q t := ⟨hs, good_of_risk_lt lt, links, fun i => (room i).le⟩
  obtain ⟨Ω, _, _, ys, J, eq, random⟩ := random_fill hs hc six
  have len (ω) : (ys ω).length = net.w := length_of_mem_words (eq ▸ mem_support_law.2 ⟨ω, rfl⟩)
  have two : (s.gapEnds c).card ≤ 2 := Finset.card_image_le
  rw [eq, ex_law]
  rcases net.width with w | w
  · refine random.risk_le_of_permutations sparse (fun i _ => room i) w hN two ?_ (fun _ => h0 _) fun ω => h _ (len ω)
    simpa [← random.length_eq (Classical.arbitrary Ω), gapFill, fill, len, net.length_solve, w] using two
  have fresh := hs.not_joins (d := d) hc (by omega)
  have more {L : Set (Link r K X)} (old : {c | c ∈ s.links ∧ net.Joins s.table c} ⊆ L) (new : c ∈ L) :
      s.randomPoints + 8 ≤ 8 * L.ncard := by
    have := Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset old).2 ⟨c, new, fun h => fresh h.2⟩)
    rw [randomPoints, ite_eq_right (by omega)]
    omega
  refine random.risk_le sparse (fun i _ => room i) hN two (R := (Finset.univ ×ˢ J).image fun p => (p.1, before p.1 p.2)) (n := 8)
    (Finset.card_image_le.trans ?_) (fun ω z mem _ e j slot => ?_) ?_ (fun ω lucky => ?_) (fun _ => h0 _) fun ω => h _ (len ω)
  · simp [← random.length_eq (Classical.arbitrary Ω), gapFill, fill, len, net.length_solve, w]
  · exact Finset.mem_image.2 ⟨(e, z.1), Finset.mem_product.2 ⟨Finset.mem_univ _, random.round_mem mem⟩, congrArg _ slot.1⟩
  · rw [randomBound, ite_eq_right (by omega)]
    exact (more (L := s.links) (fun _ h => h.1) hc).trans (by simpa using links)
  · have hT := (random.batch ω).valid hs lucky
    rw [randomPoints.eq_1 (s.add ..), ite_eq_right (by omega)]
    exact more (fun c h => ⟨h.1, hs.joins_stay h.1 h.2 hT⟩) ⟨hc, hs.joins_gapFill hc six (len ω) hT⟩

end

/-- Answering a new cipher query. -/
theorem risk_link [Nonempty X] (hs : s.Sound) (links : s.links.card < q)
    (bounded : ∀ i, count s.table i ≤ net.size q) (k : K) (d : Bool) (x : X) {φ : X → ℝ} (h0 : ∀ y, 0 ≤ φ y)
    (h : ∀ y, ¬s.Occupied (net.point (!d) (start r k (!d) y)) → 1 - (s.link (Link.of r k d x y)).risk q t ≤ φ y) :
    1 - s.risk q t ≤ (unif X).ex φ := by
  rcases le_or_gt 1 (s.risk q t) with lost | lt
  · linarith [(unif X).ex_nonneg φ h0]
  have sparse : s.Sparse q t := ⟨hs, good_of_risk_lt lt, links.le, bounded⟩
  have := net.rounds
  have pos (y : X) : 0 < ahead (!d) (start r k (!d) y) := by rw [ahead_start]; omega
  have level (y : X) : ahead (!!d) (start r k (!d) y) = 0 := by
    have := ahead_not (!d) (start r k (!d) y); rw [ahead_start] at this; omega
  have unlucky : ((unif X).pr fun y => s.Occupied (net.point (!d) (start r k (!d) y))) ≤ net.occupiedBound q t * chance W :=
    pr_le_mul _ (sparse.thin_occupied (!d) 0) chance_nonneg (fun y _ h => ⟨_, ⟨slot_point (pos y) (level y), h⟩, rfl⟩)
      fun z _ => net.pr_point_start k (!d) z
  have budget := sparse.spent_le (C := ∅) (n := 0) (k := 1) (by simp) ((thin_points bounded).mono (by simp))
    sparse.randomPoints_le links
  obtain ⟨enough, pays⟩ := reserve_pays (s := s) (q := q) (t := t) (k := net.occupiedBound q t) (by omega)
  have each (y) : 1 - s.risk q t + net.occupiedBound q t * chance W ≤
      φ y + if s.Occupied (net.point (!d) (start r k (!d) y)) then 1 else 0 := by
    unfold risk
    split_ifs with occupied
    · linarith [h0 y, s.accidentRisk_nonneg q, s.collisionRisk_nonneg q t]
    · have := pays _ (spent_link (c := Link.of r k d x y) fun mem => occupied (.inr ⟨_, _, pos y, .inl ⟨_, mem, by
        rw [tip_of_not_open fun o => o.1.ne' (level y)]; simp [Link.of]⟩, rfl⟩))
      have : 1 - ((s.link (Link.of r k d x y)).reserve q t + s.accidentRisk q + s.collisionRisk q t) ≤ φ y := h y occupied
      linarith
  have mean := (unif X).const_le_ex each
  rw [Law.ex_add, ← Law.pr_eq] at mean
  linarith

omit [Fintype K] [Finite Tag] [Fintype X] in
/-- **The risk at the start.** Its three parts are the chance of an unlucky move, of more than `q` accidents, and of more than `t`
pairs that lead to one word. -/
theorem risk_initial : ({} : State net).risk q t ≤
    (net.budget q t / 2 + (8 * r * (4 - net.w) * net.size q ^ 2 : ℕ)) * chance W +
      (innerSlots r).card * Nat.card W / (t + 1).factorial * ((net.size q ^ 2 : ℕ) / Nat.card W) ^ (t + 1) := by
  have u := chance_nonneg (W := W)
  have none {d μ z} : ¬({} : State net).LeadsTo d μ z := fun h => by simpa using h.1.1.1.2
  have reserve : ({} : State net).reserve q t ≤ net.budget q t / 2 * chance W := by
    unfold State.reserve; gcongr; exact Nat.sub_le ..
  have accidents : ({} : State net).accidentRisk q ≤ (8 * r * (4 - net.w) * net.size q ^ 2 : ℕ) * chance W := by
    have le : ((r * net.size q : ℕ) : ℝ) ≤ (r * ((4 - net.w) * (q + 1)) : ℕ) :=
      Nat.cast_le.2 (by unfold Network.size; gcongr; omega)
    rw [accidentRisk, div_le_iff₀ (by positivity)]
    calc _ = (r * net.size q : ℕ) * (8 * net.size q ^ 2 * chance W) := by simp [State.accidents, Doubled, none]
      _ ≤ _ := (mul_le_mul_of_nonneg_right le (by positivity)).trans (le_of_eq (by push_cast; ring))
  have collisions : ({} : State net).collisionRisk q t =
      (innerSlots r).card * Nat.card W / (t + 1).factorial * ((net.size q ^ 2 : ℕ) / Nat.card W) ^ (t + 1) := by
    have balls (d i x) : ({} : State net).balls d i x = 0 := by simp [State.balls, none]
    simp only [collisionRisk, balls, count, List.countP_nil, Nat.sub_zero, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, tail,
      chance, Nat.card_eq_fintype_card, Nat.cast_pow, mul_one_div, ← mul_div_assoc, ← sq]
    ring
  rw [risk, ← collisions]
  linarith

end SixRounds.Birthday.State
