import FourSphere.TwistSpin.Boxes
import FourSphere.TwistSpin.Turtle
import FourSphere.TwistSpin.Spinning

/-!
# A long trefoil and its group

The trefoil is a walk of 23 steps in the cubic lattice, from `(0, 0, 0)` to `(3, 0, 0)`, which continues along the first
axis at both ends. The box `(-1, 4) × (-2, 2) × (-2, 2)` around it is scaled to the unit ball. Its complement in that
box is the union of the twenty-three boxes of the previous file, so the nerve theorem gives its group.
-/
noncomputable section

namespace FourSphere.TwistSpin

open Set Filter Topology

open Turn in
/-- The instructions for tying a trefoil. -/
def trefoilTurns : List Turn :=
  [straight, right, left, straight, down, left, straight, left, straight, left, straight, down, straight,
    straight, left, straight, down, left, straight, right, down, down, left]

private def toLattice (w : ℝ × R 2) : Triple ℝ := ((5 * w.1 + 3) / 2, 2 * w.2 0, 2 * w.2 1)

private def ofLattice (v : Triple ℝ) : ℝ × R 2 := ((2 * v.1 - 3) / 5, ![v.2.1 / 2, v.2.2 / 2])

@[simp] private theorem toLattice_ofLattice (v : Triple ℝ) : toLattice (ofLattice v) = v := by
  ext <;> simp [toLattice, ofLattice] <;> ring

@[simp] private theorem ofLattice_toLattice (w : ℝ × R 2) : ofLattice (toLattice w) = w :=
  Prod.ext (by simp only [toLattice, ofLattice]; ring) (funext fun i => by fin_cases i <;> simp [toLattice, ofLattice])

@[fun_prop] private theorem continuous_toLattice : Continuous toLattice := by unfold toLattice; fun_prop

@[fun_prop] private theorem continuous_ofLattice : Continuous ofLattice := by unfold ofLattice; fun_prop

/-- The walk is 20 steps longer than the piece of the axis that it replaces. -/
private def stretch (v : Triple ℝ) : Triple ℝ := (max v.1 (min (21 * v.1) (v.1 + 20)), v.2)

/-- **The long trefoil**, with its product neighbourhood. -/
def trefoil (w : ℝ × R 2) : ℝ × R 2 := ofLattice (turtle trefoilTurns (stretch (toLattice w)))

private def walk (s : ℝ) : Triple ℝ := turtle trefoilTurns (s, 0)

private theorem isLatticePath_walk : IsLatticePath (vertex trefoilTurns) walk := isLatticePath_turtle _

/-- After its last turn the turtle is back on the axis, and the right way up. -/
private theorem turtle_trefoil_after {v : Triple ℝ} (h : 23 ≤ v.1) : turtle trefoilTurns v = (v.1 - 20, v.2) := by
  rw [turtle_after _ (by simpa [trefoilTurns] using h)]
  obtain ⟨s, a, b⟩ := v
  simp only [trefoilTurns, exit, Turn.rotate, show (0 : ℝ × ℝ) = (0, 0) from rfl, Prod.mk_add_mk, Prod.mk_sub_mk]
  ext <;> dsimp only <;> ring

/-- The time at which the walk passes the point of the long knot with the parameter `z`. -/
private def time (z : ℝ) : ℝ := (stretch (toLattice (z, 0))).1

private theorem trefoil_zero (z : ℝ) : trefoil (z, 0) = ofLattice (walk (time z)) := by
  simp only [trefoil, walk, time, stretch, toLattice, Pi.zero_apply, mul_zero]; rfl

private theorem index_time {z : ℝ} (h : |z| ≤ 3 / 5) : ∃ n : Fin 47, index (time z) = n := by
  obtain ⟨_, _⟩ := abs_le.1 h
  have lower : ¬time z < (0 : ℤ) := not_lt.2 (le_max_of_le_left (by simp only [toLattice]; push_cast; linarith))
  have upper : ¬(23 : ℤ) < time z :=
    not_lt.2 (by apply max_le _ (min_le_of_right_le _) <;> simp only [toLattice] <;> push_cast <;> linarith)
  rw [lt_iff_index_lt] at lower
  rw [lt_iff_lt_index] at upper
  exact ⟨⟨(index (time z)).toNat, by omega⟩, by simp only; omega⟩

theorem isLongKnot_trefoil : IsLongKnot trefoil where
  isSemilinear := by
    have := isSemilinearMap_turtle trefoilTurns
    unfold trefoil
    generalize turtle trefoilTurns = f at this
    semilinear
  isLocalEmb z := by
    have start : IsLocalEmbAt (fun w => stretch (toLattice w)) univ univ (z, 0) :=
      .comp (g := stretch) (isLocalEmbAt_of_inverse (fun v => (min v.1 (max (v.1 / 21) (v.1 - 20)), v.2))
        (by unfold stretch; fun_prop) (by fun_prop) (fun v => Prod.ext (by simp only [stretch]; grind) rfl)
        fun v => Prod.ext (by simp only [stretch]; grind) rfl)
        (isLocalEmbAt_of_inverse ofLattice continuous_toLattice continuous_ofLattice (by simp) (by simp))
    have tube : IsLocalEmbAt (turtle trefoilTurns) univ univ (stretch (toLattice (z, 0))) := by
      rw [show stretch (toLattice (z, 0)) = (time z, 0) from Prod.ext rfl (by simp [stretch, toLattice])]
      exact isLocalEmbAt_turtle _ _
    exact (isLocalEmbAt_of_inverse toLattice continuous_ofLattice continuous_toLattice (by simp) (by simp)).comp
      (tube.comp (f := fun w => stretch (toLattice w)) start)
  ends z far := by
    suffices ∀ᶠ v in 𝓝 (toLattice (z, 0)), turtle trefoilTurns (stretch v) = v from
      ((continuous_toLattice.tendsto _).eventually this).mono fun w h => (congrArg ofLattice h).trans
        (ofLattice_toLattice w)
    obtain after | before := lt_abs.1 far
    · have isOpen : IsOpen {v : Triple ℝ | 3 < v.1} := isOpen_lt continuous_const continuous_fst
      filter_upwards [isOpen.eventually_mem (x := toLattice (z, 0)) (show 3 < (5 * z + 3) / 2 by linarith)] with v
        (hv : 3 < v.1)
      rw [stretch, min_eq_right (by linarith), max_eq_right (by linarith), turtle_trefoil_after (by linarith)]
      simp
    · have isOpen : IsOpen {v : Triple ℝ | v.1 + 4 * ‖v.2‖ < 0} := isOpen_lt (by fun_prop) continuous_const
      filter_upwards [isOpen.eventually_mem (x := toLattice (z, 0)) (by simp [toLattice]; linarith)] with v (hv : _ < _)
      rw [stretch, max_eq_left (min_le_of_left_le (by linarith [norm_nonneg v.2])), turtle_before _ hv.le]
  middle z h := by
    obtain ⟨n, eq⟩ := index_time h
    have cells : ∀ n : Fin 47, let c := cellAt (vertex trefoilTurns) n
        (¬c.1 < 2 * 0 ∧ ¬2 * 3 < c.1) ∧ (¬c.2.1 < 2 * -1 ∧ ¬2 * 1 < c.2.1) ∧ ¬c.2.2 < 2 * -1 ∧ ¬2 * 1 < c.2.2 := by
      decide +kernel
    have bounds := cells n
    rw [← eq, ← isLatticePath_walk.cellOf_apply] at bounds
    simp only [cellOf, ← lt_iff_index_lt, ← lt_iff_lt_index] at bounds
    push_cast [not_lt] at bounds
    obtain ⟨⟨_, _⟩, ⟨_, _⟩, _, _⟩ := bounds
    simp only [trefoil_zero, ofLattice, Prod.norm_mk, norm_plane, max_le_iff, Real.norm_eq_abs, abs_le,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  injOn z h z' h' eq := by
    obtain ⟨n, hn⟩ := index_time h
    obtain ⟨n', hn'⟩ := index_time h'
    replace eq : walk (time z) = walk (time z') := by simpa [trefoil_zero] using congrArg toLattice eq
    have avoiding : ∀ n n' : Fin 47, cellAt (vertex trefoilTurns) n = cellAt (vertex trefoilTurns) n' → n = n' := by
      decide +kernel
    obtain rfl := avoiding n n' <| by
      rw [← hn, ← hn', ← isLatticePath_walk.cellOf_apply, eq, isLatticePath_walk.cellOf_apply]
    have same := isLatticePath_walk.eq_of_index_eq (hn.trans hn'.symm) eq
    simp only [time, stretch, toLattice] at same
    clear * - same
    grind

/-- The cell `c` lies in the open box `b`. -/
private def InBox (b : Triple (ℤ × ℤ)) (c : Triple ℤ) : Prop :=
  (2 * b.1.1 < c.1 ∧ c.1 < 2 * b.1.2) ∧ (2 * b.2.1.1 < c.2.1 ∧ c.2.1 < 2 * b.2.1.2) ∧ 2 * b.2.2.1 < c.2.2 ∧
    c.2.2 < 2 * b.2.2.2

private instance : DecidableRel InBox := fun _ _ => instDecidableAnd

/-- A box of the lattice, in the coordinates of the unit ball. -/
private def room (b : Triple (ℤ × ℤ)) : Set (ℝ × R 2) := {w | InBox b (cellOf (toLattice w))}

private theorem room_eq (b : Triple (ℤ × ℤ)) :
    room b = toLattice ⁻¹' (Ioo (b.1.1 : ℝ) b.1.2 ×ˢ Ioo (b.2.1.1 : ℝ) b.2.1.2 ×ˢ Ioo (b.2.2.1 : ℝ) b.2.2.2) := by
  simp only [room, InBox, cellOf, ← lt_iff_index_lt, ← lt_iff_lt_index]; rfl

/-- **The boxes cover the complement of the trefoil.** -/
private theorem mem_arcComplement_trefoil (w : ℝ × R 2) : w ∈ arcComplement trefoil ↔ ∃ i, w ∈ room (box i) := by
  have ball : ‖w‖ < 1 ↔ w ∈ room ((-1, 4), (-2, 2), (-2, 2)) := by
    simp only [room_eq, mem_preimage, mem_prod, mem_Ioo, toLattice, Prod.norm_def, norm_plane, max_lt_iff,
      Real.norm_eq_abs, abs_lt]
    push_cast
    constructor <;> rintro ⟨⟨_, _⟩, ⟨_, _⟩, _, _⟩ <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  refine (and_congr_left' ball).trans ⟨fun ⟨inside, off⟩ => ?_, fun ⟨i, hi⟩ => ?_⟩
  · have cells : ∀ (x : Fin 9) (y z : Fin 7), let c : Triple ℤ := (x - 1, y - 3, z - 3)
        (∃ i, InBox (box i) c) ∨ ∃ n : Fin 49, c = cellAt (vertex trefoilTurns) (n - 1) := by decide +kernel
    obtain ⟨x, y, z, eq⟩ : ∃ (x : Fin 9) (y z : Fin 7), cellOf (toLattice w) = ((x - 1, y - 3, z - 3) : Triple ℤ) := by
      change InBox _ _ at inside
      generalize cellOf (toLattice w) = c at inside
      simp only [InBox] at inside
      exact ⟨⟨(c.1 + 1).toNat, by omega⟩, ⟨(c.2.1 + 3).toNat, by omega⟩, ⟨(c.2.2 + 3).toNat, by omega⟩,
        by ext <;> simp only <;> omega⟩
    refine (eq ▸ cells x y z).resolve_right fun ⟨n, on⟩ => ?_
    obtain ⟨s, hs⟩ := isLatticePath_walk.mem_range on
    refine off ((2 * min s (max (s / 21) (s - 20)) - 3) / 5) ?_
    rw [trefoil_zero, show time _ = s by simp only [time, stretch, toLattice]; clear * -; grind, hs,
      ofLattice_toLattice]
  · have within : ∀ i, -1 ≤ (box i).1.1 ∧ (box i).1.2 ≤ 4 ∧ -2 ≤ (box i).2.1.1 ∧ (box i).2.1.2 ≤ 2 ∧
        -2 ≤ (box i).2.2.1 ∧ (box i).2.2.2 ≤ 2 := by decide +kernel
    have misses : ∀ (n : Fin 49) i, ¬InBox (box i) (cellAt (vertex trefoilTurns) (n - 1)) := by decide +kernel
    have inside : w ∈ room ((-1, 4), (-2, 2), (-2, 2)) := by
      have := within i
      simp only [room, InBox, mem_ofPred_eq] at hi ⊢
      omega
    refine ⟨inside, ?_⟩
    rintro z rfl
    simp only [room_eq, trefoil_zero, mem_preimage, toLattice_ofLattice] at inside
    simp only [room, mem_ofPred_eq, trefoil_zero, toLattice_ofLattice, isLatticePath_walk.cellOf_apply] at hi
    obtain ⟨above, below⟩ := inside.1
    have lower : (-1 : ℤ) < time z := not_le.1 fun h => by
      rw [walk, turtle_before _ (v := (time z, 0)) (by simpa using h.trans (by norm_num))] at above
      exact not_le.2 above h
    have upper : time z < (24 : ℤ) := not_le.1 fun h => by
      rw [walk, turtle_trefoil_after (v := (time z, 0)) (le_trans (by norm_num) h)] at below
      push_cast at h below
      linarith
    rw [lt_iff_lt_index] at lower
    rw [lt_iff_index_lt] at upper
    exact misses ⟨(index (time z) + 1).toNat, by omega⟩ i (by convert hi using 2; simp only; omega)

/-- Boxes that overlap in pairs have a common point. -/
private theorem meet_iff {i j k : Fin 23} :
    (∃ w, w ∈ room (box i) ∧ w ∈ room (box j) ∧ w ∈ room (box k)) ↔ Meet i j ∧ Meet j k ∧ Meet i k := by
  constructor
  · rintro ⟨w, h⟩
    simp only [room, InBox, mem_ofPred_eq] at h
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> unfold Reaches <;> omega
  · have refl : ∀ i, Reaches i i := by decide +kernel
    have half (n : ℤ) : index (n + 1 / 2) = 2 * n + 1 := index_eq_odd (by linarith) (by linarith)
    let start (f : Triple (ℤ × ℤ) → ℤ) : ℝ := (max (f (box i)) (max (f (box j)) (f (box k))) : ℤ) + 1 / 2
    refine fun h => ⟨ofLattice (start (·.1.1), start (·.2.1.1), start (·.2.2.1)), ?_⟩
    have hi := refl i; have hj := refl j; have hk := refl k
    simp only [room, InBox, mem_ofPred_eq, toLattice_ofLattice, cellOf, start, half, Meet, Reaches] at h hi hj hk ⊢
    refine ⟨?_, ?_, ?_⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> omega

private theorem isGoodCover_room : IsGoodCover (arcComplement trefoil) fun i => room (box i) := by
  refine .of_convex (fun i => ?_) (fun i => ?_) (fun i => ?_) mem_arcComplement_trefoil
  · exact room_eq _ ▸ (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)).preimage continuous_toLattice
  · rw [room_eq]
    intro v hv w hw s t hs ht sum
    have affine : toLattice (s • v + t • w) = s • toLattice v + t • toLattice w := by
      rw [eq_sub_of_add_eq sum]; ext <;> simp [toLattice] <;> ring
    rw [mem_preimage, affine]
    exact (convex_Ioo _ _).prod ((convex_Ioo _ _).prod (convex_Ioo _ _)) hv hw hs ht sum
  · have refl := (by decide +kernel : ∀ i, Meet i i) i
    exact (meet_iff.2 ⟨refl, refl, refl⟩).imp fun _ h => h.1

/-- **The group of the trefoil** is `⟨a, b | aba = bab⟩`, and the circles around its two ends represent `a`. -/
theorem exists_marking_trefoil : ∃ m : Marking (arcComplement trefoil) TrefoilGroup,
    ∀ σ : ℝ, σ = 1 ∨ σ = -1 → m.Reads (fun t => (σ * (4 / 5), (1 / 2 : ℝ) • circle t)) (.of 0) := by
  have pair {i j} : (room (box i) ∩ room (box j)).Nonempty ↔ Meet i j :=
    ⟨fun ⟨w, hi, hj⟩ => (meet_iff.1 ⟨w, hi, hj, hj⟩).1,
      fun h => (meet_iff.2 ⟨h, (by decide +kernel : ∀ i, Meet i i) j, h⟩).imp fun _ h => ⟨h.1, h.2.1⟩⟩
  obtain ⟨m, a, hm, ha⟩ := isGoodCover_room.exists_isMarking (g := passage) (root := 3) (parent := parent)
    ⟨by simp only [pair]; decide +kernel, rfl, 3, by decide +kernel⟩
    (fun i j k w hi hj hk => let ⟨ij, jk, ik⟩ := meet_iff.1 ⟨w, hi, hj, hk⟩; passage_mul ij jk ik) passage_parent
    (fun S h => PresentedGroup.generated_by _ S fun g =>
      let ⟨i, j, meet, eq⟩ := exists_passage g; eq ▸ h i j (pair.2 meet))
    fun H _ h cocycle tree => by
      simpa only [pair] using exists_hom_of_overlaps h tree fun ij jk ik =>
        let ⟨w, hi, hj, hk⟩ := meet_iff.2 ⟨ij, jk, ik⟩; cocycle _ _ _ w hi hj hk
  refine ⟨hm.toMarking, fun σ hσ => ?_⟩
  have level : 3 / 5 < |σ * (4 / 5)| ∧ |σ * (4 / 5)| < 1 := by obtain rfl | rfl := hσ <;> norm_num [abs_eq_max_neg]
  have loop : IsMap (fun u : R 2 => (σ * (4 / 5), (1 / 2 : ℝ) • u)) {u | ‖u‖ = 1} (arcComplement trefoil) :=
    .of_continuous (by fun_prop) fun u hu => (isLongKnot_trefoil.mem_arcComplement level.1).2 (by
      rw [← norm_pos_iff, norm_smul_of_nonneg (by norm_num), show ‖u‖ = 1 from hu]
      exact ⟨⟨level.2, by norm_num⟩, by norm_num⟩)
  obtain ⟨i, hi⟩ : ∃ i : Fin 23, σ = -1 ∧ i = 0 ∨ σ = 1 ∧ i = 4 := hσ.elim (⟨4, .inr ⟨·, rfl⟩⟩) (⟨0, .inl ⟨·, rfl⟩⟩)
  have sides {u : R 2} (hu : ‖u‖ = 1) : let w := (σ * (4 / 5), (1 / 2 : ℝ) • u)
      (u 1 < 0 → w ∈ room (box i)) ∧ (0 < u 0 → w ∈ room (box (i + 1))) ∧ (0 < u 1 → w ∈ room (box (i + 2))) ∧
        (u 0 < 0 → w ∈ room (box (i + 3))) := by
    obtain ⟨_, _⟩ := abs_le.1 ((norm_le_pi_norm u 0).trans hu.le)
    obtain ⟨_, _⟩ := abs_le.1 ((norm_le_pi_norm u 1).trans hu.le)
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hi <;> refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;>
      rw [room_eq] <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [box, toLattice] <;> linarith
  rw [← passage_around (hi.imp And.right And.right)]
  exact ha.reads (circlePath.image loop)
    (congrArg (fun (γ : ℝ → R 2) t => (σ * (4 / 5), (1 / 2 : ℝ) • γ t)) curve_circlePath)
    (fun t ht => (sides (norm_circle t)).1 (circle_bottom ht))
    (fun t ht => (sides (norm_circle t)).2.1 (circle_right ht))
    (fun t ht => (sides (norm_circle t)).2.2.1 (circle_top ht))
    fun t ht => (sides (norm_circle t)).2.2.2 (circle_left ht)

end FourSphere.TwistSpin
