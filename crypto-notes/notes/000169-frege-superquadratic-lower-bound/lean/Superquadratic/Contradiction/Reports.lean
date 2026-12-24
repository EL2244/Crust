import Superquadratic.Messages.Outcomes
import Superquadratic.Hiding.States
import Superquadratic.Contradiction.Splice
/-!
# The messages (Section 13.1)

Once the seeds and the reference indices are fixed, everything is a function of an outcome, which consists of the
renumbered tables and the new indices. One message describes the first false line. The others report which lines two
indices make nonlocal, and how the atoms of their inferences respond to a third. However long these lines are, each
inference has at most u atoms, so a report on q lines has about q bits.
-/
noncomputable section
namespace Superquadratic
open Finset
variable [Parameters] (π : Refutation) (σ : Seeds) (ref : References)

theorem renumbered_renumbered (T : Tables) (seed : Seed) : renumbered (renumbered T seed) seed = T := by
  funext t j
  simp only [renumbered, ← add_assoc, ZModModule.add_self, zero_add]

/-- The world with the seeds σ whose renumbered tables are V. -/
def worldOf (V : Tables) : World := (renumbered V σ.2, σ)

theorem renumbered_worldOf (V : Tables) : (worldOf σ V).renumbered = V := renumbered_renumbered V σ.2

/-- The entry V_{z₀}[j*] to which the falsifying pair commits us. -/
def FalseLine.entry {π : Refutation} (f : FalseLine π) (V : Tables) : Word :=
  V (tableAt f.left.zone) (if f.left.zone.val % 2 = 0 then f.left.index else f.right.index)

/-- The message M₀: the first false line, the pair that falsifies it, and the entry that this pair reads. -/
def firstReport : Message Index Word where
  sees := ∅
  send ω := let f := firstFalse π (worldOf σ ω.1) ref; (f, f.entry ω.1)
  dependsOn _ _ _ _ := rfl

/-- The line L* and the lines that the indices of J make nonlocal, unless there are too many. -/
def reportedLines (J : Finset (Fin 7)) (ω : Outcome Index Word) : Finset (Fin π.length) :=
  let lines := nonlocalLines π (worldOf σ ω.1) (univ.image ref ∪ J.image ω.2)
  if lines.card ≤ q then insert (firstFalse π (worldOf σ ω.1) ref).number lines else ∅

/-- The profiles of an atom for the reference indices, and for the new indices of C. -/
def profilesAt (C : Finset (Fin 7)) (ω : Outcome Index Word) (α : Atom Variable) :=
  (tabulate (univ.image ref) ((worldOf σ ω.1).profile α), tabulate C fun c => (worldOf σ ω.1).profile α (ω.2 c))

/-- The message M_{π,c}, where J is the paper's π and C is {c} or empty. -/
def report (J C : Finset (Fin 7)) : Message Index Word where
  sees := J ∪ C
  send ω := let lines := reportedLines π σ ref J ω; (lines, tabulate (lines.biUnion π.Γ) (profilesAt σ ref C ω))
  dependsOn V i i' same := by
    have lines : reportedLines π σ ref J (V, i) = reportedLines π σ ref J (V, i') := by
      simp only [reportedLines, show J.image i = J.image i' from image_congr fun t h => same t (mem_union_left _ h)]
    have profiles : profilesAt σ ref C (V, i) = profilesAt σ ref C (V, i') := funext fun α =>
      Prod.ext rfl (tabulate_eq_iff.2 fun c h => congrArg ((worldOf σ V).profile α) (same c (mem_union_right _ h)))
    simp only [lines, profiles]

/-- A profile is determined by two bits, and one bit for each site and each value of a digit. -/
theorem hasBits_profile {Ω : Type} (W : Ω → World) (j : Ω → Index) {α : Atom Variable} (level : α.level ≤ s) :
    HasBits (fun ω => (W ω).profile α (j ω)) (2 + area * r) := by
  have values : HasBits (fun ω => ((W ω).scene.base α, (W ω).FlipsAtBottom α)) 2 := .of_card _ (by simp)
  have flips : HasBits (fun ω (x : Site) => tabulate (univ.image (digitNear x)) fun P =>
      (W ω).scene.Flips α ((W ω).version ⟨x.zone, j ω, P⟩) x) (Fintype.card Site * (r * 1)) :=
    .pi fun x => .tabulate (card_digitNear_le x) fun _ _ => .of_card _ (by simp)
  rw [card_site, mul_one] at flips
  refine (values.pair flips).of_factorsThrough fun ω ω' same => ?_
  simp only [Prod.mk.injEq] at same
  refine Profile.ext same.1.1 same.1.2 (funext₂ fun z P => propext (exists_congr fun x => and_congr_right ?_))
  rintro (rfl : x.zone = z)
  rw [← World.flips_digitNear level, tabulate_eq_iff.1 (congrFun same.2 x) _ (mem_image_of_mem _ (mem_univ P)),
    World.flips_digitNear level]

variable {π} (short : π.length < N ^ 3)
include short

private theorem card_lines_lt : Fintype.card (Fin π.length) < 2 ^ (21 * μ) := by
  rwa [Fintype.card_fin, show 21 * μ = 7 * μ * 3 by omega, pow_mul, ← N_eq_two_pow]

theorem hasBits_firstReport : HasBits (firstReport π σ ref).send (86 * μ + 8) := by
  have word {Ω : Type} (X : Ω → Word) : HasBits X (21 * μ) := .of_card _ (by simp)
  have state {Ω : Type} (ζ : Ω → State) : HasBits ζ (4 + μ + 21 * μ) :=
    (((HasBits.of_card (ζ · |>.zone) (by simp)).pair (.of_card (ζ · |>.index) (by simp))).pair
      (word (ζ · |>.sum))).of_factorsThrough fun ω ω' same => by simpa [State.ext_iff, and_assoc] using same
  have line {Ω : Type} (f : Ω → FalseLine π) : HasBits f (21 * μ + (4 + μ + 21 * μ) + (4 + μ + 21 * μ)) :=
    (((HasBits.of_card (f · |>.number) (card_lines_lt short).le).pair (state (f · |>.left))).pair
      (state (f · |>.right))).of_factorsThrough fun ω ω' =>
        congrArg fun x : (Fin π.length × State) × State => FalseLine.mk x.1.1 x.1.2 x.2
  exact ((line fun ω : Outcome Index Word => firstFalse π (worldOf σ ω.1) ref).pair (word _)).mono (by omega)

/-- A report has at most Q = q u³ bits. -/
theorem hasBits_report (big : 42 * μ + 6 * (2 + area) ≤ r) (J : Finset (Fin 7)) {C : Finset (Fin 7)} (one : C.card ≤ 1) :
    HasBits (report π σ ref J C).send (q * u ^ 3) := by
  have few (ω) : (reportedLines π σ ref J ω).card ≤ 2 * q := by
    have : 0 < q := Nat.pow_pos u_pos
    simp only [reportedLines]
    split
    · exact (card_insert_le _ _).trans (by omega)
    · exact Nat.zero_le _
  have profiles (α : Atom Variable) (level : α.level ≤ s) :
      HasBits (profilesAt σ ref C · α) (2 * u * (2 + area * r) + u * (2 + area * r)) :=
    .pair (.tabulate (card_image_le.trans (by simp)) fun _ _ => hasBits_profile _ _ level)
      (.tabulate (one.trans u_pos) fun _ _ => hasBits_profile _ _ level)
  have all := (HasBits.finset (card_lines_lt short) few).append
    (g := fun lines ω => tabulate (lines.biUnion π.Γ) (profilesAt σ ref C ω)) fun ω =>
      .tabulate ((card_biUnion_le_card_mul _ _ _ fun L _ => π.card_le L).trans (Nat.mul_le_mul_right u (few ω)))
        fun α mem => let ⟨L, _, mem⟩ := mem_biUnion.1 mem; profiles α (π.level_le L α mem)
  have hr : 1 ≤ r := r_pos
  have hu : 1 ≤ u ^ 2 * r := Nat.mul_pos (Nat.pow_pos u_pos) r_pos
  refine all.mono ?_
  calc _ = q * (42 * μ * 1 + 6 * u ^ 2 * (2 * 1 + area * r)) := by ring
    _ ≤ q * (42 * μ * (u ^ 2 * r) + 6 * u ^ 2 * (2 * r + area * r)) := by gcongr
    _ = q * u ^ 2 * (r * (42 * μ + 6 * (2 + area))) := by ring
    _ ≤ q * u ^ 2 * (r * r) := by gcongr
    _ = q * u ^ 3 := by rw [← u_eq]; ring

end Superquadratic
