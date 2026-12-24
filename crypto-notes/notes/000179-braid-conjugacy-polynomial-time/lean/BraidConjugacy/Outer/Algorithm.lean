import BraidConjugacy.Outer.Rigid
import BraidConjugacy.Outer.Filling
import BraidConjugacy.Rotation.Realize

/-!
# The three cases outside the tubes

We stir with each member of the tuple and each commutator of two members, and see whether some loop comes back to
itself. As in the paper's Lemma 18.4, there are three outcomes.

1. For one of these braids no loop does: it is pseudo-Anosov outside its tubes. The closest returns of its attracting
   leaf leave a short list of conjugators, up to its powers.
2. Each has periodic loops, but no loop is periodic for all of them and their conjugates: their tubes form a net. The
   corners of the net next to the boundary leave a short list of conjugators.
3. Outside common tubes, the tuple consists of rotations. Then any matching of the tubes can be realized.
-/

noncomputable section

namespace BraidConjugacy.Problem

open FreeGroup Complexity

variable (I : Problem)

/-- The members of the two tuples and their commutators, in pairs. -/
def probes : List (Word × Word) :=
  I.2 ++ I.2.flatMap fun f => I.2.map fun g =>
    (f.1 ++ g.1 ++ invRev f.1 ++ invRev g.1, f.2 ++ g.2 ++ invRev f.2 ++ invRev g.2)

/-- A power of a probe, corrected by full twists so that it does not turn the boundary. It fixes the periodic loops. -/
def steadyPower (h : Word × Word) : Word × Word :=
  (turnedPower I.1 (steadyExponents I.1 h.1) h.1, turnedPower I.1 (steadyExponents I.1 h.1) h.2)

/-- These powers of all the probes. -/
def steadyPowers : List (Word × Word) := I.probes.map I.steadyPower

/-- A probe without periodic loops, if there is one. -/
def stretchingProbe : Option (Word × Word) := I.probes.find? fun h => (fixedLoop I.1 (I.steadyPower h).1).isNone

/-- The tubes of the two tuples and the list of candidates, in each of the three cases. -/
def analyse : Frame × Frame × List (Word × Word) :=
  match I.stretchingProbe with
  | some h => (RigidInput.frame (I, h), RigidInput.frame' (I, h), RigidInput.candidates (I, h))
  | none =>
    match clash I I.steadyPowers with
    | some z =>
      (fillingFrame I I.steadyPowers z, fillingFrame' I I.steadyPowers z 0, fillingCandidates I I.steadyPowers z)
    | none => (periodicFrame I I.steadyPowers, periodicFrame' I I.steadyPowers, [])

/-- In the first case, a bound on the power of the probe that a conjugator of length `ℓ` can contain. -/
def powerBound (ℓ : ℕ) : ℕ := I.stretchingProbe.elim 0 fun h => RigidInput.exponentBound (I, h) ℓ

@[polytime] theorem polyTime_probes : PolyTime probes := by unfold probes; polytime

@[polytime] theorem polyTime_steadyPowers : PolyTime steadyPowers := by unfold steadyPowers steadyPower; polytime

@[polytime] theorem polyTime_stretchingProbe : PolyTime stretchingProbe := by
  unfold stretchingProbe steadyPower; polytime

@[polytime] theorem polyTime_analyse : PolyTime analyse := by unfold analyse; polytime

theorem powerBound_le : ∃ c, ∀ (I : Problem) (ℓ : ℕ), I.powerBound ℓ ≤ (codeLength I + ℓ + 1) ^ c := by
  obtain ⟨c, le⟩ :=
    (show PolyTime fun p : Problem × ℕ => p.1.powerBound p.2 by unfold powerBound; polytime).ptime.pbound
  refine ⟨2 * c, fun I ℓ => (le (I, ℓ)).trans ?_⟩
  rw [pow_mul, codeLength_eq]
  refine Nat.pow_le_pow_left (show (enc I).size + (enc ℓ).size + 1 + 1 ≤ _ from ?_) c
  rw [size_enc_nat]
  nlinarith [(enc I).size_pos]

variable {I} {h : Word × Word} {φ : Braid}

theorem probe_spec (valid : I.Valid) (mem : h ∈ I.probes) :
    OnStrands 0 I.1 h.1 ∧ OnStrands 0 I.1 h.2 ∧ braid h.1 ∈ I.group ∧
    ∀ φ, I.Conjugator φ → SemiconjBy φ (braid h.1) (braid h.2) := by
  have group {f : Word × Word} (hf : f ∈ I.2) : braid f.1 ∈ I.group := Subgroup.subset_closure ⟨f, hf, rfl⟩
  simp only [probes, List.mem_append, List.mem_flatMap, List.mem_map] at mem
  obtain hf | ⟨f, hf, g, hg, rfl⟩ := mem
  · exact ⟨(valid h hf).1, (valid h hf).2, group hf, fun φ hφ => hφ.conj h hf⟩
  simp only [onStrands_append, onStrands_invRev, valid f hf, valid g hg, true_and, braid_append, braid_invRev]
  refine ⟨mul_mem (mul_mem (mul_mem (group hf) (group hg)) (inv_mem (group hf))) (inv_mem (group hg)), fun φ hφ => ?_⟩
  have a : SemiconjBy φ _ _ := hφ.conj f hf
  have b : SemiconjBy φ _ _ := hφ.conj g hg
  exact ((a.mul_right b).mul_right a.inv_right).mul_right b.inv_right

/-- A probe without periodic loops puts us in case (i). -/
theorem applies_of_stretchingProbe (valid : I.Valid) (two : 2 ≤ I.1) (found : I.stretchingProbe = some h) :
    RigidInput.Applies (I, h) :=
  let ⟨on, on', mem, conj⟩ := probe_spec valid (List.mem_of_find?_eq_some found)
  have none := List.find?_some found
  ⟨valid, two, on, on', mem, conj, Option.isNone_iff_eq_none.1 none⟩

/-- Otherwise the steady power of every probe fixes an essential loop. -/
theorem reducible_steadyPowers (valid : I.Valid) (two : 2 ≤ I.1) (found : I.stretchingProbe = none) :
    ∀ z ∈ I.steadyPowers, I.Reducible z := List.forall_mem_map.2 fun h mem => by
  obtain ⟨on, on', -, conj⟩ := probe_spec valid mem
  refine ⟨on.turnedPower _, on'.turnedPower _, fun φ hφ => mul_inv_eq_of_eq_mul ?_, ?_⟩
  · simp only [steadyPower, braid_turnedPower]
    exact SemiconjBy.mul_right ((commute_turn hφ.mem).symm.zpow_right _) ((conj φ hφ).pow_right _)
  · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 fun e =>
      List.find?_eq_none.1 found h mem (Option.isNone_iff_eq_none.2 e)
    exact ⟨_, fixedLoop_eq_some two (on.turnedPower _) hc⟩

theorem periodicOutside_of_steadyPower {T : Frame} (two : 2 ≤ I.1) (on : OnStrands 0 I.1 h.1)
    (inside : braid (I.steadyPower h).1 ∈ T.inside I.1) : PeriodicOutside I.1 T (braid h.1) := by
  have pos := (steadyExponents_spec two on).1
  simp only [steadyPower] at inside
  generalize steadyExponents I.1 h.1 = e at pos inside
  rw [braid_turnedPower, ((commute_turn (pow_mem on.mem _)).zpow_left _).eq, turn, inv_zpow'] at inside
  exact ⟨_, pos, _, inside⟩

theorem Rigid.mono {T : Frame} {l : List (Word × Word)} {b b' : ℕ → ℕ} (h : I.Rigid T l b) (le : ∀ ℓ, b ℓ ≤ b' ℓ) :
    I.Rigid T l b' := fun φ on conj =>
  let ⟨ψ, g, h₁, h₂, h₃, h₄, h₅, h₆, t, bound, moves⟩ := h φ on conj
  ⟨ψ, g, h₁, h₂, h₃, h₄, h₅, h₆, t, bound.trans (le _), moves⟩

/-- **Conjugate tuples have canonical tubes, outside which the conjugators are few or can be chosen at will.** -/
theorem analyse_spec (valid : I.Valid) (two : 2 ≤ I.1) (hφ : I.Conjugator φ) :
    I.HasTubes I.analyse.1 I.analyse.2.1 ∧ (I.Rigid I.analyse.1 I.analyse.2.2 I.powerBound ∨
      I.Flexible I.analyse.1 I.analyse.2.1 (Rotation.realize I I.analyse.1 I.analyse.2.1)) := by
  unfold analyse powerBound
  cases found : I.stretchingProbe with
  | some h =>
    dsimp only [Option.elim_some]
    have applies := applies_of_stretchingProbe valid two found
    exact ⟨applies.hasTubes hφ, .inl applies.rigid⟩
  | none =>
    have reducible := reducible_steadyPowers valid two found
    cases net : clash I I.steadyPowers with dsimp only
    | some z => exact (rigid_of_clash valid two reducible net ⟨φ, hφ⟩ _).imp_right .inl
    | none =>
      obtain ⟨tubes, maps, inside⟩ := clash_eq_none valid two reducible net
      have periodic (h : Word × Word) (mem : h ∈ I.probes) :
          PeriodicOutside I.1 (periodicFrame I I.steadyPowers) (braid h.1) :=
        periodicOutside_of_steadyPower two (probe_spec valid mem).1 (inside (I.steadyPower h) (List.mem_map_of_mem mem))
      refine ⟨tubes, .inr <| Rotation.flexible_realize tubes hφ (maps φ hφ) fun f hf =>
        ⟨periodic f (List.mem_append_left _ hf), fun g hg => ?_⟩⟩
      simpa only [braid_append, braid_invRev] using
        periodic _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨f, hf, List.mem_map_of_mem hg⟩))

/-- The algorithm for the problem outside the tubes. -/
def _root_.BraidConjugacy.outerAlgorithm : OuterAlgorithm where
  frame I := I.analyse.1
  frame' I := I.analyse.2.1
  candidates I := I.analyse.2.2
  realize I graph := Rotation.realize I I.analyse.1 I.analyse.2.1 graph
  frame_polyTime := by polytime
  frame'_polyTime := by polytime
  candidates_polyTime := by polytime
  realize_polyTime := by polytime
  degree := powerBound_le.choose
  correct I valid two := fun ⟨_, hφ⟩ =>
    (analyse_spec valid two hφ).imp_right (.imp_left (·.mono (powerBound_le.choose_spec I)))

end BraidConjugacy.Problem
