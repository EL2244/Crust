import MappingClasses.Periodic.Counting.Paths
import MappingClasses.Compute.Lifts

/-!
# Counting the centres of rotation

The paper's proof of Lemma 7.4 cuts along invariant arcs and curves until the centres can be seen. We count them without
locating them. Among the lifts of a class `h` of order `n`, select those that turn every chord by one `n`-th of a full
turn (`Angle`). The centres are their fixed points, which the Lefschetz formula counts (`Formula`).

The formula has a term for each edge on an exponentially long path, and the term depends on whether a certain lift is
selected. That is decided by the *colour* of the edge, which consists of the edge of the surface under it and an angle
modulo `6 n`. There are polynomially many colours, and each is determined by the one before it and the turn between
them. So the sum can be taken along a compressed word (`Paths`).
-/

noncomputable section

namespace MappingClasses.Lefschetz

open Complexity Equiv Triangulation

variable {T : Triangulation} {h : Perm Cusp} {A E : Chord} {n : ℕ}

/-- The lifts of `h` that turn every chord by one `n`-th of a full turn. -/
def leastTurns (T : Triangulation) (h : Perm Cusp) (n : ℕ) : Set (Perm Cusp) :=
  {φ | φ * h⁻¹ ∈ T.deck ∧ ∀ A : Chord, A.1 ≠ A.2 → angle h n A (φ • A) ≡ 6 [ZMOD 6 * n]}

theorem mem_leastTurns {φ : Perm Cusp} (hh : IsLift T T h) (periodic : h ^ n ∈ T.deck) (hA : A.1 ≠ A.2) :
    φ ∈ leastTurns T h n ↔ φ * h⁻¹ ∈ T.deck ∧ angle h n A (φ • A) ≡ 6 [ZMOD 6 * n] :=
  and_congr_right fun hφ => ⟨fun all => all A hA, fun one _ hB => (angle_smul_modEq hh periodic hφ hB hA).trans one⟩

theorem isSelection_leastTurns (hh : IsLift T T h) (pos : 0 < n) (periodic : h ^ n ∈ T.deck) (ne : h ∉ T.deck) :
    IsSelection T h n (leastTurns T h n) := by
  refine ⟨hh, pos, periodic, ne, fun _ hφ => hφ.1, fun φ hφ δ hδ => ⟨?_, fun A hA => ?_⟩⟩
  · simpa [mul_assoc] using mul_mem (mul_mem hδ hφ.1) (hh.conj_mem (inv_mem hδ))
  · have hB := smul_ne δ⁻¹ hA
    have := hφ.2 _ hB
    rwa [← angle_deck_smul hh hδ hB (smul_ne φ hB), smul_inv_smul, smul_smul, smul_smul] at this

/-- Their fixed points are the centres. -/
theorem centres_eq_fixedPoints {g : Perm Cusp} {j : ℕ} (hh : IsLift T T (g ^ j)) (periodic : T.IsPeriodic (g ^ j))
    (ne : g ^ j ∉ T.deck) :
    T.centres g j = (fixedPoints T (leastTurns T (g ^ j) (T.order (g ^ j))) (T.order (g ^ j))).ncard := by
  rw [centres]
  generalize g ^ j = h at *
  have pow_mem {ψ} (hψ : ψ * h⁻¹ ∈ T.deck) (k : ℕ) : ψ ^ k = 1 ↔ ψ ^ T.order h = 1 ∧ T.order h ∣ k ∨ k = 0 := by
    refine ⟨fun one => or_iff_not_imp_right.2 fun pos => ⟨?_, ?_⟩, ?_⟩
    · refine eq_one_of_pow_eq_one (T := T) ?_ (Nat.pos_of_ne_zero pos) (by rw [pow_right_comm, one, one_pow])
      simpa using mul_mem (hh.pow_mul_inv_mem hψ (T.order h)) periodic.pow_order_mem
    · exact pow_mem_iff_orderMod_dvd.1 (by simpa [one] using hh.pow_mul_inv_mem hψ k)
    · rintro (⟨one, c, rfl⟩ | rfl)
      exacts [by rw [pow_mul, one, one_pow], rfl]
  have key {ψ} (hψ : ψ * h⁻¹ ∈ T.deck) (pow : ψ ^ T.order h = 1) :
      IsRotation ψ (T.order h) ↔ ψ ∈ leastTurns T h (T.order h) := by
    have base : ((⊤, 0) : Chord).1 ≠ ((⊤, 0) : Chord).2 := farey_base.ne
    rw [mem_leastTurns hh periodic.pow_order_mem base, and_iff_right hψ, ← angle_congr hh hψ base (smul_ne ψ base)]
    exact isRotation_iff_angle (by simpa using (hh.deck_mul hψ).preservesOrder) periodic.order_pos pow
      (fun one => ne (by simpa [one] using hψ)) _
  refine congrArg Set.ncard (Set.ext fun C => ⟨?_, ?_⟩)
  · rintro ⟨ψ, k, hψ, r, rfl⟩
    obtain ⟨pow, dvd⟩ := ((pow_mem hψ k).1 r.pow_eq_one).resolve_right (Nat.ne_zero_of_lt r.two_le)
    obtain rfl := Nat.dvd_antisymm dvd (r.orderOf_eq ▸ orderOf_dvd_of_pow_eq_one pow)
    exact ⟨ψ, ⟨(key hψ pow).1 r, pow⟩, rfl⟩
  · rintro ⟨ψ, ⟨hψ, pow⟩, rfl⟩
    exact ⟨ψ, _, hψ.1, (key hψ.1 pow).2 hψ, rfl⟩

/-! ## A map of triangles -/

/-- The side of the triangle of `E` that lies over the edge with the least number. -/
def leastSide (T : Triangulation) (E : Chord) : Chord :=
  let z := apex E.1 E.2
  if T.under E.1 E.2 < T.under E.2 z ∧ T.under E.1 E.2 < T.under z E.1 then E
  else if T.under E.2 z < T.under z E.1 then (E.2, z) else (z, E.1)

/-- A triangle goes to the one in which the image of its least side starts. -/
def approximate (T : Triangulation) (h : Perm Cusp) (E : Chord) : Chord := startEdge (h • leastSide T E)

theorem isApproximation_approximate (hh : IsLift T T h) : IsApproximation T h (approximate T h) where
  farey {E} hE := farey_startEdge <| smul_ne h <| by
    dsimp only [leastSide]
    split_ifs
    exacts [hE.ne, hE.triangle.ccw.ne₂₃, hE.triangle.ccw.ne₁₃.symm]
  next {x y z} t := by
    have ne {x y z} (t : FareyTriangle x y z) : T.under y z ≠ T.under x y := under_next t ▸ T.next_ne _
    have := ne t
    have := ne t.rotate
    have := ne t.rotate.rotate
    simp only [approximate, leastSide, t.apex_eq, t.rotate.apex_eq]
    split_ifs <;> first | omega | rfl
  smul {E} hE δ hδ := by
    have : leastSide T (δ • E) = δ • leastSide T E := by
      simp only [leastSide, smul_chord δ E, modular.apex_apply (deck_le_modular hδ) hE, under_apply hδ]
      split_ifs <;> rfl
    rw [approximate, approximate, ← startEdge_smul (hh.conj_mem hδ), this, mul_smul, mul_smul, inv_smul_smul]

/-! ## The colours -/

variable {R : Type} [AddCommGroup R]

/-- The colour of an edge consists of the edge under it and its angle with the chord `B`. -/
def colour (T : Triangulation) (α : Chord → Chord → R) (B E : Chord) : Fin T.size × R := (T.under E.1 E.2, α E B)

/-- How the colour changes when an edge is replaced by a neighbour. -/
def recolour (T : Triangulation) (α : Chord → Chord → R) (move : Chord → Chord) (s : Fin T.size × R) : Fin T.size × R :=
  (T.under (move (T.edge s.1)).1 (move (T.edge s.1)).2, α (move (T.edge s.1)) (T.edge s.1) + s.2)

/-- If the angle `α` is additive and invariant, then the colour of an edge determines that of its neighbour. -/
theorem recolour_colour {α : Chord → Chord → R} {move : Chord → Chord} {B : Chord}
    (add : ∀ E F : Chord, E.1 ≠ E.2 → F.1 ≠ F.2 → α E F + α F B = α E B)
    (invariant : ∀ δ ∈ T.deck, ∀ A B : Chord, A.1 ≠ A.2 → B.1 ≠ B.2 → α (δ • A) (δ • B) = α A B)
    (hE : Farey E.1 E.2) (hF : Farey (move E).1 (move E).2) (natural : ∀ δ ∈ T.deck, move (δ • E) = δ • move E) :
    recolour T α move (colour T α B E) = colour T α B (move E) := by
  obtain ⟨δ, hδ, eq⟩ := sameArc_iff.1 ((T.over_under hE).exists_deck (T.over_edge _))
  simp only [recolour, colour, ← eq, natural δ hδ, invariant δ hδ _ _ hF.ne hE.ne, add _ _ hF.ne hE.ne]
  exact Prod.ext (under_apply hδ _ _) rfl

/-! ## The count -/

/-- The angle between two chords, as it is computed. -/
@[irreducible] def countAngle (T : Triangulation) (h : Lift) (n : ℕ) (A B : Chord) : ℤ :=
  ∑ i ∈ Finset.range n, (countTurns (startEdge ((T.power h i).1 • B)) - countTurns (startEdge ((T.power h i).1 • A)) +
    6 * wraps ((T.power h i).1 A.1) ((T.power h i).1 B.1))

theorem countAngle_eq {h : Lift} {B : Chord} (hh : IsLift T T h.1) (hA : A.1 ≠ A.2) (hB : B.1 ≠ B.2) :
    countAngle T h n A B = angle h.1 n A B := by
  rw [countAngle]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [countTurns_eq (farey_startEdge (smul_ne _ hA)), countTurns_eq (farey_startEdge (smul_ne _ hB)), hh.power_eq]
  rfl

/-- The right side of the Lefschetz formula, for a class of order `n`. Angles are taken modulo `N + 1 = 6 * n`. -/
@[irreducible] def lefschetzSum (T : Triangulation) (h : Lift) (n N : ℕ) : ℤ :=
  ∑ e : Fin T.size,
    let α (A B : Chord) : ZMod (N + 1) := countAngle T h n A B
    let κ := colour T α (h.1 • T.edge e)
    2 * (if κ (approximate T h.1 (T.edge e)) = (e, 6) then 1 else 0) +
      countCrossings κ (recolour T α Prod.swap) (fun s t => recolour T α (turnEdge · t) s) (e, 6)
        (approximate T h.1 (T.edge e)) (approximate T h.1 (T.edge e).swap)

/-- The sum is twice the number of fixed points of the selected lifts. -/
theorem lefschetzSum_eq {h : Lift} {N : ℕ} (hh : IsLift T T h.1) (full : N + 1 = 6 * n) (periodic : h.1 ^ n ∈ T.deck)
    (ne : h.1 ∉ T.deck) : lefschetzSum T h n N = 2 * (fixedPoints T (leastTurns T h.1 n) n).ncard := by
  have hμ := isApproximation_approximate hh
  let α (A B : Chord) : ZMod (N + 1) := countAngle T h n A B
  have cast {a b : ℤ} : (a : ZMod (N + 1)) = b ↔ a ≡ b [ZMOD 6 * n] := by
    rw [ZMod.intCast_eq_intCast_iff, full]
    rfl
  have invariant : ∀ δ ∈ T.deck, ∀ A B : Chord, A.1 ≠ A.2 → B.1 ≠ B.2 → α (δ • A) (δ • B) = α A B :=
    fun δ hδ A B hA hB => by
      simp only [α, countAngle_eq hh hA hB, countAngle_eq hh (smul_ne δ hA) (smul_ne δ hB), angle_deck_smul hh hδ hA hB]
  rw [lefschetzSum, (isSelection_leastTurns hh (by omega) periodic ne).two_mul_ncard_fixedPoints hμ T.over_edge
    (K := fun e => {E | Farey E.1 E.2 ∧ colour T α (h.1 • T.edge e) E = (e, 6)}) fun e => ?_]
  · refine Finset.sum_congr rfl fun e _ => ?_
    have hE := (T.over_edge e).farey
    have hB := smul_ne h.1 hE.ne
    have add (E F : Chord) (hE : E.1 ≠ E.2) (hF : F.1 ≠ F.2) : α E F + α F (h.1 • T.edge e) = α E (h.1 • T.edge e) := by
      simp only [α, countAngle_eq hh hE hF, countAngle_eq hh hE hB, countAngle_eq hh hF hB, ← Int.cast_add]
      exact cast.2 (angle_add hh.preservesOrder _ _ _ _)
    refine congrArg₂ (2 * · + ·) (by simp only [Set.mem_ofPred_eq, hμ.farey hE, true_and, α])
      (countCrossings_eq _ (fun E hE => ?_) (fun E t hE => ?_) (hμ.farey hE) (hμ.farey (E := Prod.swap _) hE.symm))
    · exact recolour_colour (α := α) add invariant hE hE.symm fun _ _ => rfl
    · exact recolour_colour (α := α) (move := (turnEdge · t)) add invariant hE (farey_turnEdge hE t)
        fun δ hδ => walkEdge_map (deck_le_modular hδ) hE [t]
  -- The edge that a deck transformation `δ` takes to the chosen one has the right colour if `δ * h` is selected.
  have lies := T.over_edge e
  have key {δ} (hδ : δ ∈ T.deck) : α (δ⁻¹ • T.edge e) (h.1 • T.edge e) = 6 ↔ δ * h.1 ∈ leastTurns T h.1 n := by
    have hE := lies.farey.ne
    rw [mem_leastTurns hh periodic hE, and_iff_right (by simpa), ← cast, ← countAngle_eq hh hE (smul_ne _ hE),
      ← invariant δ hδ _ _ (smul_ne _ hE) (smul_ne _ hE), smul_inv_smul, mul_smul, Int.cast_ofNat]
  refine Set.ext fun E => ⟨fun ⟨hE, eq⟩ => ?_, ?_⟩
  · obtain ⟨under, turn⟩ := Prod.mk.inj eq
    obtain ⟨δ, hδ, rfl⟩ := sameArc_iff.1 (lies.exists_deck (over_iff.2 ⟨hE, under⟩))
    exact ⟨_, (key (inv_mem hδ)).1 (by rwa [inv_inv]), by simp⟩
  · rintro ⟨φ, hφ, rfl⟩
    have := lies.map (inv_mem hφ.1)
    exact ⟨this.farey, Prod.ext this.under_eq ((key hφ.1).2 (by simpa using hφ))⟩

/-! ## The running time -/

variable {X : Type} {e : X → Tree} {T : X → Triangulation} {h : X → Lift} {n N : X → ℕ} {A B : X → Chord}

@[local ptime] private theorem ptime_startEdge (hh : PTime e h) (hA : PTime e A) :
    PTime e fun a => startEdge ((h a).1 • A a) := by
  simp only [startEdge, smul_chord]
  polytime

@[local ptime] private theorem ptime_approximate (hT : PTime e T) (hh : PTime e h) (hA : PTime e A) :
    PTime e fun a => approximate (T a) (h a).1 (A a) :=
  ptime_startEdge hh (by polytime)

@[local ptime] private theorem btime_countAngle (hT : PTime e T) (hh : PTime e h) (hn : PTime e n) (hA : PTime e A)
    (hB : PTime e B) : BTime e fun a => countAngle (T a) (h a) (n a) (A a) (B a) := by
  unfold countAngle
  polytime

/-- The sum can be computed in polynomial time. -/
@[polytime] theorem btime_lefschetzSum (hT : PTime e T) (hh : PTime e h) (hn : PTime e n) (hN : PTime e N) :
    BTime e fun a => lefschetzSum (T a) (h a) (n a) (N a) := by
  simp only [lefschetzSum, smul_chord]
  polytime

end MappingClasses.Lefschetz
