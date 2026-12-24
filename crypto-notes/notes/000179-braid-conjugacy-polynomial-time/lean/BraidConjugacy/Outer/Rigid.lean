import BraidConjugacy.Outer.RigidFrame
import BraidConjugacy.Outer.Spec
import BraidConjugacy.Leaf.Gap

/-!
# Case (i): a member is pseudo-Anosov outside the tubes

Let `h` be a product of members of the first tuple with a steady power `g` that stretches, and let `h'` and `g'` be the
same products for the second tuple. Lining up a loop from the list of `g` with one from the list of `g'` gives any
conjugator on the core, up to a power of `g`. If that power is small, we try it. If it is large, then the whole tuple
commutes with `g` outside the tubes, and the power is left for the Chinese remainder theorem. This follows Sections 14.3
and 17.3 of the paper.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup Complexity Finset

/-- Turns move no strand. -/
theorem turns_smul_strands (n : ℕ) (k : ℤ) (A : Finset ℕ) : turn n ^ k • A = A := by simp [smul_strands, turn]

/-- Turns are central, so they can be added to any conjugator. -/
theorem Problem.Conjugator.turns_mul {I : Problem} {φ : Braid} (hφ : I.Conjugator φ) (valid : I.Valid) (j : ℤ) :
    I.Conjugator (turn I.1 ^ j * φ) :=
  ⟨mul_mem (zpow_mem (turn_mem _) j) hφ.mem, fun f hf => by
    rw [mul_assoc, hφ.conj f hf, ← mul_assoc, ((commute_turn (valid f hf).2.mem).zpow_left j).eq, mul_assoc]⟩

/-- The data of case (i): a problem, and corresponding products `h` and `h'` of the two tuples. -/
abbrev RigidInput : Type := Problem × Word × Word

namespace RigidInput

/-! ## The algorithm -/

variable (R : RigidInput)

/-- The number of strands. -/
def pegs : ℕ := R.1.1

/-- The first tuple. -/
def tuple : List Word := R.1.2.map (·.1)

/-- The second tuple. -/
def tuple' : List Word := R.1.2.map (·.2)

/-- The power of `h` that is steady up to turns. -/
def power : Word := powWord R.2.1 (steadyExponents R.pegs R.2.1).1

/-- That power with its turns. -/
def steady : Word := turnedPower R.pegs (steadyExponents R.pegs R.2.1) R.2.1

/-- The same for `h'`. -/
def steady' : Word := turnedPower R.pegs (steadyExponents R.pegs R.2.1) R.2.2

/-- The tubes of the first tuple. -/
def frame : Frame := coreFrame R.pegs R.tuple R.steady

/-- The tubes of the second tuple. -/
def frame' : Frame := coreFrame R.pegs R.tuple' R.steady'

/-- The braid that takes the iterates of `c` to those of `c'`. -/
def guess (c c' : LoopCode) : Word := lineUp R.pegs [R.steady] [R.steady'] c c'

/-- The braid that takes the images of `c` under the whole tuple to those of the `t`-th iterate of `c'`. -/
def shiftedGuess (c c' : LoopCode) (t : ℤ) : Word :=
  lineUp R.pegs R.tuple R.tuple' c (integerPower R.steady' t ++ c'.1, c'.2)

/-- A bound on the lengths of all the braids and loops that go with a guess. -/
def size (c c' : LoopCode) : ℕ :=
  R.pegs + iterations R.pegs + (fullTwistWord R.pegs).length + R.steady.length + 2 * (R.guess c c').length +
    (R.tuple ++ R.tuple').flatten.length + 3 * (c.1 ++ c.2 ++ c'.1 ++ c'.2).length

/-- The candidates that come from one guess: two for the high powers of `g`, and one for each low power. -/
def candidatesFor (c c' : LoopCode) : List (Word × Word) :=
  (R.guess c c', R.power) :: (R.guess c c', invRev R.power) ::
    (integersUpTo (scale (4 * R.size c c') 14)).map fun t => (R.shiftedGuess c c' t, [])

/-- All the candidates. -/
def candidates : List (Word × Word) :=
  (survey R.pegs R.steady).flatMap fun c => (survey R.pegs R.steady').flatMap fun c' => R.candidatesFor c c'

/-- A bound on the power of `g` in a conjugator with `ℓ` letters. -/
def exponentBound (ℓ : ℕ) : ℕ :=
  ((survey R.pegs R.steady).flatMap fun c => (survey R.pegs R.steady').map fun c' => scale (R.size c c' + 3 * ℓ) 3).sum

@[polytime] theorem polyTime_steady : PolyTime steady := by polytime

@[polytime] theorem polyTime_steady' : PolyTime steady' := by polytime

@[polytime] theorem polyTime_frame : PolyTime frame := by polytime

@[polytime] theorem polyTime_frame' : PolyTime frame' := by polytime

@[polytime] theorem polyTime_guess : PolyTime fun p : RigidInput × LoopCode × LoopCode => p.1.guess p.2.1 p.2.2 := by
  polytime

@[polytime] theorem polyTime_size : PolyTime fun p : RigidInput × LoopCode × LoopCode => p.1.size p.2.1 p.2.2 := by
  polytime

@[polytime] theorem polyTime_candidatesFor :
    PolyTime fun p : RigidInput × LoopCode × LoopCode => p.1.candidatesFor p.2.1 p.2.2 := by
  polytime [polyTime_scale 14]

@[polytime] theorem polyTime_candidates : PolyTime candidates := by polytime

@[polytime] theorem polyTime_exponentBound : PolyTime fun p : RigidInput × ℕ => p.1.exponentBound p.2 := by
  polytime [polyTime_scale 3]

/-! ## The tubes are canonical -/

/-- The hypotheses of case (i). -/
structure Applies : Prop where
  valid : R.1.Valid
  two_le : 2 ≤ R.pegs
  onStrands : OnStrands 0 R.pegs R.2.1
  onStrands' : OnStrands 0 R.pegs R.2.2
  mem : braid R.2.1 ∈ R.1.group
  corresponds : ∀ φ, R.1.Conjugator φ → φ * braid R.2.1 = braid R.2.2 * φ
  no_fixed : fixedLoop R.pegs R.steady = none

variable {R} {φ ψ : Braid} {c c' : LoopCode} {t : ℤ}

theorem generated_tuple : generated R.tuple = R.1.group := by simp [generated, tuple, Problem.group]

theorem tuple_conj (hφ : R.1.Conjugator φ) : R.tuple'.map braid = R.tuple.map fun f => φ * braid f * φ⁻¹ := by
  simp only [tuple, tuple', List.map_map]
  exact List.map_congr_left fun f hf => by simp [hφ.conj f hf]

/-- A conjugator takes the group of the first tuple to that of the second. -/
theorem conj_mem_generated (hφ : R.1.Conjugator φ) (γ : Braid) :
    φ * γ * φ⁻¹ ∈ generated R.tuple' ↔ γ ∈ generated R.tuple := by
  have : generated R.tuple' = (generated R.tuple).map (MulAut.conj φ).toMonoidHom := by
    rw [generated, generated, MonoidHom.map_closure]
    congr 1; ext β
    simpa using congrArg (β ∈ ·) (tuple_conj hφ)
  exact this ▸ Subgroup.mem_map_iff_mem (f := (MulAut.conj φ).toMonoidHom) (MulAut.conj φ).injective

namespace Applies

variable (h : R.Applies)
include h

/-- The first tuple generates a braid that stretches. -/
theorem member : StretchingMember R.pegs R.tuple R.steady :=
  ⟨h.two_le, List.forall_mem_map.2 fun f hf => (h.valid f hf).1, h.onStrands.turnedPower _,
    ⟨(steadyExponents_spec h.two_le h.onStrands).2, fixedLoop_eq_none h.two_le (h.onStrands.turnedPower _) h.no_fixed⟩,
    _, _, generated_tuple ▸ pow_mem h.mem _, braid_turnedPower ..⟩

theorem steady_conj (hφ : R.1.Conjugator φ) : φ * braid R.steady * φ⁻¹ = braid R.steady' := by
  rw [steady, steady', braid_turnedPower, braid_turnedPower, ← mul_inv_eq_iff_eq_mul.2 (h.corresponds φ hφ), conj_pow]
  simp only [← mul_assoc, ((commute_turn (n := R.pegs) hφ.mem).zpow_left _).eq]

/-- If the tuples are conjugate, then so does the second. -/
theorem member' (hφ : R.1.Conjugator φ) : StretchingMember R.pegs R.tuple' R.steady' :=
  ⟨h.two_le, List.forall_mem_map.2 fun f hf => (h.valid f hf).2, h.onStrands'.turnedPower _,
    h.steady_conj hφ ▸ h.member.stretches.conj hφ.mem, _, _,
    pow_mem (mul_inv_eq_iff_eq_mul.2 (h.corresponds φ hφ) ▸ (conj_mem_generated hφ _).2 (generated_tuple ▸ h.mem)) _,
    braid_turnedPower ..⟩

theorem inside_eq : R.frame.inside R.1.1 = insideCores R.pegs R.tuple R.steady := h.member.coreFrame_spec.2.1

/-- **The two frames have corresponding tubes.** -/
theorem hasTubes (hφ : R.1.Conjugator φ) : R.1.HasTubes R.frame R.frame' where
  valid := h.member.coreFrame_spec.1
  valid' := (h.member' hφ).coreFrame_spec.1
  proper := h.member.coreFrame_spec.2.2
  preserved f hf := h.member.mem_preserving (Subgroup.subset_closure ⟨f.1, List.mem_map_of_mem hf, rfl⟩)
  canonical _ hφ _ :=
    (h.member.mapsTubes (h.member' hφ) hφ.mem (conj_mem_generated hφ) (h.steady_conj hφ)).smul_mem_tubes
      h.member.coreFrame_spec.1 (h.member' hφ).coreFrame_spec.1

/-! ## A low power is tried -/

/-- A braid that agrees with a conjugator outside the tubes conjugates there, and moves the tubes in the same way. -/
theorem of_agree_outside (hφ : R.1.Conjugator φ) (inside : ψ⁻¹ * φ ∈ R.frame.inside R.1.1) :
    R.1.ConjugatesOutside R.frame ψ ∧ ∀ A ∈ R.frame.tubes, ψ • A = φ • A := by
  refine ⟨fun f hf => ?_, fun A hA => ?_⟩
  · have := mul_mem inside
      ((Frame.MapsTubes.conj_mem (inv_mem ((h.hasTubes hφ).preserved f hf)) _).2 (inv_mem inside))
    simpa [mul_assoc, ← mul_inv_eq_iff_eq_mul.2 (hφ.conj f hf)] using this
  · rw [eq_comm, ← inv_smul_eq_iff, ← mul_smul]
    exact Frame.smul_tube inside hA

/-- Once the guess is shifted by the right power of `g`, it agrees with the conjugator outside the tubes. -/
theorem shiftedGuess_spec (hφ : R.1.Conjugator φ) (hc : Essential R.pegs (loop c))
    (mem : loop c ∈ core R.pegs (braid R.steady)) (image : loop c' = φ • braid R.steady ^ t • loop c) :
    OnStrands 0 R.pegs (R.shiftedGuess c c' (-t)) ∧
      (braid (R.shiftedGuess c c' (-t)))⁻¹ * φ ∈ R.frame.inside R.1.1 := by
  rw [h.inside_eq, shiftedGuess]
  refine h.member.lineUp_spec (h.member' hφ).tuple hc mem hφ.mem (tuple_conj hφ) ?_
  rw [loop, braid_append, mul_smul, ← loop, image, braid_integerPower, ← h.steady_conj hφ, conj_zpow]
  simp [mul_smul]

/-! ## A high power commutes with the tuple -/

theorem modest (c c' : LoopCode) : Modest R.pegs (R.size c c') (braid R.steady) :=
  ⟨h.member.stretches, (short_braid _).mono (by unfold size; omega), (short_braid _).inv.mono (by unfold size; omega),
    by unfold size; omega⟩

/-- If the members of the first tuple preserve the core, then the core is all that lies outside the tubes. -/
theorem fixing_core_le (preserves : ∀ f ∈ R.1.2, ∀ x ∈ core R.pegs (braid R.steady),
      braid f.1 • x ∈ core R.pegs (braid R.steady) ∧ (braid f.1)⁻¹ • x ∈ core R.pegs (braid R.steady)) :
    fixing R.pegs (core R.pegs (braid R.steady)) ≤ R.frame.inside R.1.1 := by
  have invariant {γ : Braid} (hγ : γ ∈ R.1.group) : ∀ x ∈ core R.pegs (braid R.steady),
      γ • x ∈ core R.pegs (braid R.steady) ∧ γ⁻¹ • x ∈ core R.pegs (braid R.steady) := by
    induction hγ using Subgroup.closure_induction with
    | mem _ hf => obtain ⟨f, hf, rfl⟩ := hf; exact preserves f hf
    | one => simp
    | mul _ _ _ _ a b =>
      simpa only [mul_inv_rev, mul_smul] using fun x hx => ⟨(a _ (b x hx).1).1, (b _ (a x hx).2).2⟩
    | inv _ _ a => simpa only [inv_inv] using fun x hx => (a x hx).symm
  exact fun p hp =>
    h.inside_eq ▸ mem_insideCores.2 ⟨hp.1, fun γ hγ x hx => hp.2 ⟨_, (invariant (generated_tuple ▸ hγ) x hx).1⟩⟩

section HighPower

/-! Suppose that on the core, a conjugator differs from a guess by a high power of `g`. -/

variable (hφ : R.1.Conjugator φ) (hc : Essential R.pegs (loop c)) (mem : loop c ∈ core R.pegs (braid R.steady))
  (on : OnStrands 0 R.pegs (R.guess c c'))
  (differs : ∀ x ∈ core R.pegs (braid R.steady), ((braid (R.guess c c'))⁻¹ * φ) • x = braid R.steady ^ t • x)
  (high : scale (4 * R.size c c') 14 ≤ t.natAbs)
include hφ hc mem on differs high

/-- Then on the core, the guess conjugates whatever short braids the conjugator does, and they commute with `g`. -/
theorem commuteOnCore {e e' : Braid} (he : e ∈ Br 0 R.pegs) (he' : e' ∈ Br 0 R.pegs)
    (short : Short (R.tuple ++ R.tuple').flatten.length e) (short' : Short (R.tuple ++ R.tuple').flatten.length e')
    (conj : φ * e = e' * φ) :
    CommuteOnCore R.pegs (braid R.steady) e ((braid (R.guess c c'))⁻¹ * e' * braid (R.guess c c')) :=
  (h.modest c c').commuteOnCore he (mul_mem (mul_mem (inv_mem on.mem) he') on.mem) (mul_mem (inv_mem on.mem) hφ.mem)
    (short.mono (by unfold size; omega))
    ((((short_braid _).inv.mul short').mul (short_braid _)).mono (by unfold size; omega))
    hc mem ((small_loop c).mono (by simp only [size, List.length_append]; omega)) (by simp [mul_assoc, conj])
    differs high

/-- So outside the tubes, the guess conjugates the tuples and `g` commutes with the first. -/
theorem of_high_power : R.1.ConjugatesOutside R.frame (braid (R.guess c c')) ∧
    (∀ k ε : ℤ, R.1.CommutesOutside R.frame (turn R.pegs ^ k * braid R.steady ^ ε)) ∧
    ∀ A ∈ R.frame.tubes, braid (R.guess c c') • braid R.steady ^ t • A = φ • A := by
  have hg := h.member.stretches.mem
  have short {f : Word} (hf : f ∈ R.tuple ++ R.tuple') : Short (R.tuple ++ R.tuple').flatten.length (braid f) :=
    (short_braid f).mono (List.sublist_flatten_of_mem hf).length_le
  -- We apply the last theorem to the members of the tuples and to their inverses.
  have both (f : Word × Word) (hf : f ∈ R.1.2) :=
    have s := short (List.mem_append_left _ (List.mem_map_of_mem hf))
    have s' := short (List.mem_append_right _ (List.mem_map_of_mem hf))
    have m := (h.valid f hf).1.mem
    have m' := (h.valid f hf).2.mem
    And.intro (h.commuteOnCore hφ hc mem on differs high m m' s s' (hφ.conj f hf))
      (h.commuteOnCore hφ hc mem on differs high (inv_mem m) (inv_mem m') s.inv s'.inv
        (SemiconjBy.inv_right (hφ.conj f hf)))
  have outside := h.fixing_core_le fun f hf x hx => ⟨((both f hf).1 x hx).1, ((both f hf).2 x hx).1⟩
  have agree {α β : Braid} (hα : α ∈ Br 0 R.pegs) (hβ : β ∈ Br 0 R.pegs)
      (same : ∀ x ∈ core R.pegs (braid R.steady), β • x = α • x) : α⁻¹ * β ∈ R.frame.inside R.1.1 :=
    outside (mem_fixing.2 ⟨mul_mem (inv_mem hα) hβ, fun x hx => by rw [mul_smul, same x hx, inv_smul_smul]⟩)
  refine ⟨fun f hf => ?_, fun k ε f hf => ?_, fun A hA => ?_⟩
  · refine agree (mul_mem (h.valid f hf).2.mem on.mem) (mul_mem on.mem (h.valid f hf).1.mem) fun x hx => ?_
    rw [mul_smul, ← ((both f hf).1 x hx).2.1]
    simp only [mul_smul, smul_inv_smul]
  · have hd := mul_mem (zpow_mem (turn_mem R.pegs) k) (zpow_mem hg ε)
    have m : braid f.1 ∈ Br 0 R.pegs := (h.valid f hf).1.mem
    refine agree (mul_mem m hd) (mul_mem hd m) fun x hx => ?_
    simp only [mul_smul, zpow_smul_comm_of_core hg (fun y hy => ((both f hf).1 y hy).2.2) hx, turns_smul_comm m]
  · rw [← mul_smul]
    refine (h.of_agree_outside hφ (agree (mul_mem on.mem (zpow_mem hg t)) hφ.mem fun x hx => ?_)).2 A hA
    rw [mul_smul, ← differs x hx, mul_smul, smul_inv_smul]

end HighPower

/-- Up to turns, `g ^ t` is a positive power of one of the two braids that are listed with a guess. -/
theorem exists_base (c c' : LoopCode) (t : ℤ) : ∃ d, (R.guess c c', d) ∈ R.candidatesFor c c' ∧ OnStrands 0 R.pegs d ∧
    braid d ∈ R.1.group ∧ ∃ ε k : ℤ, braid d = turn R.pegs ^ k * braid R.steady ^ ε ∧ ε * t.natAbs = t := by
  have e : braid R.power = turn R.pegs ^ (-(steadyExponents R.pegs R.2.1).2) * braid R.steady := by
    simp [steady, power, braid_turnedPower]
  have group : braid R.power ∈ R.1.group := by simpa [power] using pow_mem h.mem _
  rcases le_total 0 t with sign | sign
  · exact ⟨_, .head _, h.onStrands.powWord _, group, 1, -(steadyExponents R.pegs R.2.1).2, by rw [e, zpow_one],
      by omega⟩
  · exact ⟨_, .tail _ (.head _), onStrands_invRev.2 (h.onStrands.powWord _), by simpa using group, -1,
      (steadyExponents R.pegs R.2.1).2,
      by simpa [e] using ((commute_turn (inv_mem h.member.stretches.mem)).zpow_left _).eq.symm, by omega⟩

/-- A short word can match two listed loops only up to a small power of `g`, because iterates grow. -/
theorem le_exponentBound {w : Word} {j : ℤ} (listed : c ∈ survey R.pegs R.steady)
    (listed' : c' ∈ survey R.pegs R.steady')
    (image : loop c' = (braid w * (braid R.steady ^ t * turn R.pegs ^ j)) • loop c) :
    t.natAbs ≤ R.exponentBound w.length := by
  refine (((h.modest c c').mono (Nat.le_add_right _ (3 * w.length))).growth_turns (t := j)
    (essential_of_mem_survey h.two_le h.member.onStrands listed)
    ((small_loop c).mono (by simp only [size, List.length_append]; omega)) ?_).trans
    (List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_flatMap.2 ⟨c, listed, List.mem_map.2 ⟨c', listed', rfl⟩⟩))
  have := (short_braid w).inv.small (small_loop c')
  rw [image, mul_smul, inv_smul_smul, mul_smul] at this
  exact this.mono (by simp only [size, List.length_append]; omega)

/-! ## The list is complete -/

/-- **Every conjugator is a candidate,** as far as the tubes can tell. -/
theorem rigid : R.1.Rigid R.frame R.candidates R.exponentBound := by
  intro w _ hw
  have stretches := h.member.stretches
  obtain ⟨c, listed, mem, c', listed', t, j, image⟩ :=
    surveys_match h.two_le h.member.onStrands (h.member' hw).onStrands stretches hw.mem (h.steady_conj hw)
  have hc := essential_of_mem_survey h.two_le h.member.onStrands listed
  have candidate {x : Word × Word} (hx : x ∈ R.candidatesFor c c') : x ∈ R.candidates :=
    List.mem_flatMap.2 ⟨c, listed, List.mem_flatMap.2 ⟨c', listed', hx⟩⟩
  -- We absorb the turns into the conjugator.
  obtain ⟨φ, hφ, tubes, image'⟩ : ∃ φ, R.1.Conjugator φ ∧ (∀ A : Finset ℕ, φ • A = braid w • A) ∧
      loop c' = φ • braid R.steady ^ t • loop c :=
    ⟨turn R.pegs ^ j * braid w, hw.turns_mul h.valid j, fun A => by rw [mul_smul, turns_smul_strands], by
      simp only [image, mul_smul, turns_smul_comm (n := R.pegs) hw.mem, turns_smul_comm (zpow_mem stretches.mem t)]⟩
  rcases le_total t.natAbs (scale (4 * R.size c c') 14) with low | high
  · obtain ⟨on, inside⟩ := h.shiftedGuess_spec hφ hc mem image'
    obtain ⟨conjugates, moves⟩ := h.of_agree_outside hφ inside
    exact ⟨_, [], candidate (.tail _ (.tail _ (List.mem_map.2 ⟨-t, mem_integersUpTo (by omega), rfl⟩))), on,
      conjugates, by simp, one_mem _, fun f _ => by simp, 0, Nat.zero_le _,
      fun A hA => by rw [pow_zero, mul_one, moves A hA, tubes]⟩
  · obtain ⟨on, differs⟩ := stretches.lineUp_spec h.two_le h.member.onStrands (h.member' hφ).onStrands hc mem hφ.mem
      (h.steady_conj hφ) image'
    obtain ⟨conjugates, commutes, moves⟩ := h.of_high_power (c' := c') (t := -t) hφ hc mem on differs (by omega)
    obtain ⟨d, base, ond, group, ε, k, hd, ht⟩ := h.exists_base c c' (-t)
    refine ⟨_, d, candidate base, on, conjugates, ond, group, hd ▸ commutes k ε, (-t).natAbs,
      (Int.natAbs_neg t).trans_le (h.le_exponentBound listed listed' image), fun A hA => ?_⟩
    rw [← tubes, ← moves A hA, hd, ← zpow_natCast, ((commute_turn (zpow_mem stretches.mem ε)).zpow_left k).mul_zpow,
      ← zpow_mul, ← zpow_mul, ht, mul_smul, mul_smul, turns_smul_strands]

end Applies

end RigidInput

end BraidConjugacy
