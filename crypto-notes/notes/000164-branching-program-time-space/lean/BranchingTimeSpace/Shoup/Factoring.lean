import BranchingTimeSpace.Shoup.Relations

/-!
# Finding an irreducible factor (Berlekamp)

If `f` is reducible, some nonconstant residue `h` modulo `f` satisfies `h² = 0` or `h² = h`. In characteristic two both
equations are linear, so such an `h` can be found. It shares a factor with `f`, and taking remainders turns it into a proper
divisor of `f`.
-/

noncomputable section

namespace BranchingTimeSpace.Shoup

open Complexity Polynomial

variable {f h : Poly} {c : Bit}

/-! ## A zero divisor modulo `f` -/

/-- The residue `h` is not constant, and `h² = c h` modulo `f`. -/
def IsWitness (f : Poly) (c : Bit) (h : Poly) : Prop := (h.natDegree ≤ f.natDegree - 1 ∧ f ∣ h * (h - C c)) ∧ ¬h.natDegree = 0

/-- A repeated factor gives `h² = 0`, and two coprime factors give `h² = h`. -/
theorem exists_isWitness (pos : 0 < f.natDegree) (reducible : ¬Irreducible f) : ∃ c h, IsWitness f c h := by
  obtain ⟨p, -, hp, b, rfl⟩ := exists_monic_irreducible_factor f (not_isUnit_of_natDegree_pos f pos)
  have hb : b ≠ 0 := by rintro rfl; simp at pos
  have one : b ≠ 1 := by rintro rfl; exact reducible (by rwa [mul_one])
  have degree := natDegree_mul hp.ne_zero hb
  have := hp.natDegree_pos
  have nonconstant := (monic_of_ne_zero hb).natDegree_pos.2 one
  by_cases repeated : p ∣ b
  · exact ⟨0, b, ⟨by omega, by simpa using mul_dvd_mul_right repeated b⟩, by omega⟩
  · obtain ⟨u, w, bezout⟩ := hp.coprime_iff_not_dvd.2 repeated
    have inverse : b ∣ p * (u %ₘ b) - 1 := ⟨-w - p * (u /ₘ b), by linear_combination bezout + p * modByMonic_add_div u b⟩
    have hu : u %ₘ b ≠ 0 := fun zero =>
      not_isUnit_of_natDegree_pos b nonconstant (isUnit_of_dvd_one (by simpa [zero] using inverse))
    have := natDegree_mul hp.ne_zero hu
    have := natDegree_modByMonic_lt u (monic_of_ne_zero hb) one
    exact ⟨1, p * (u %ₘ b), ⟨by omega, mul_dvd_mul (dvd_mul_right ..) (by rwa [C_1])⟩, by omega⟩

/-- The residue `h` is not zero and shares a factor with `f`. -/
structure IsZeroDivisor (f h : Poly) : Prop where
  ne_zero : h ≠ 0
  smaller : h.natDegree < f.natDegree
  not_coprime : ¬IsCoprime f h

theorem IsWitness.isZeroDivisor (witness : IsWitness f c h) : IsZeroDivisor f h := by
  obtain ⟨⟨le, dvd⟩, nonconstant⟩ := witness
  refine ⟨fun zero => nonconstant (by simp [zero]), by omega, fun coprime => ?_⟩
  have degree : (h - C c).natDegree = h.natDegree := natDegree_sub_C
  have := natDegree_le_of_dvd (coprime.dvd_of_dvd_mul_left dvd) fun zero => nonconstant (by rw [← degree, zero, natDegree_zero])
  omega

def findWitness (f : Poly) (c : Bit) : Poly := solveMod f (f.natDegree - 1) (fun h => h * (h - C c)) fun h => h.natDegree = 0

theorem found_findWitness (hf : f ≠ 0) (c : Bit) : Found (IsWitness f c) (findWitness f c) :=
  found_solveMod hf _ (fun g h => congrArg _ (by linear_combination g * h * CharTwo.two_eq_zero (R := Poly))) natDegree_zero
    fun g h hg hh => by have := natDegree_add_le g h; omega

/-- A zero divisor modulo `f`, or zero if `f` is irreducible. -/
def zeroDivisor (f : Poly) : Poly := if findWitness f 0 = 0 then findWitness f 1 else findWitness f 0

theorem zeroDivisor_spec (pos : 0 < f.natDegree) : IsZeroDivisor f (zeroDivisor f) ∨ zeroDivisor f = 0 ∧ Irreducible f := by
  have hf : f ≠ 0 := ne_zero_of_natDegree_gt pos
  unfold zeroDivisor
  obtain witness | ⟨zero, none₀⟩ := found_findWitness hf 0
  · rw [ite_eq_right witness.isZeroDivisor.ne_zero]
    exact .inl witness.isZeroDivisor
  rw [ite_eq_left zero]
  refine Or.imp IsWitness.isZeroDivisor (And.imp_right fun none₁ => by_contra fun reducible => ?_) (found_findWitness hf 1)
  obtain ⟨c, h, witness⟩ := exists_isWitness pos reducible
  obtain rfl | rfl := F2.eq_zero_or_one c
  exacts [none₀ h witness, none₁ h witness]

/-! ## From a zero divisor to a factor -/

/-- Replaces `h` by the remainder of `f` modulo `h`, until it divides `f`. -/
def toDivisor (f h : Poly) : Poly := descend (fun h => if f %ₘ h = 0 then h else f %ₘ h) h

theorem IsZeroDivisor.toDivisor (start : IsZeroDivisor f h) : IsZeroDivisor f (toDivisor f h) ∧ toDivisor f h ∣ f := by
  have result : IsZeroDivisor f (Shoup.toDivisor f h) := descend_induction _ start fun g hg => by
    split_ifs with zero
    · exact hg
    · exact ⟨zero, (natDegree_modByMonic_le f (monic_of_ne_zero hg.ne_zero)).trans_lt hg.smaller, fun ⟨u, w, bezout⟩ =>
        hg.not_coprime ⟨u + w, -w * (f /ₘ g), by linear_combination bezout - w * modByMonic_add_div f g⟩⟩
  have stuck := descend_stuck (fun h => if f %ₘ h = 0 then h else f %ₘ h) h
  rw [← Shoup.toDivisor] at stuck
  refine ⟨result, mod_eq_zero_iff.1 (by_contra fun ne => stuck ?_)⟩
  rw [ite_eq_right ne]
  exact degree_modByMonic_lt f (monic_of_ne_zero result.ne_zero)

/-- A nonconstant proper factor of `f`, or `f` itself if there is none. -/
def properFactor (f : Poly) : Poly := if zeroDivisor f = 0 then f else toDivisor f (zeroDivisor f)

theorem properFactor_spec (pos : 0 < f.natDegree) :
    0 < (properFactor f).natDegree ∧ properFactor f ∣ f ∧ ((properFactor f).degree < f.degree ∨ Irreducible f) := by
  unfold properFactor
  obtain found | ⟨zero, irreducible⟩ := zeroDivisor_spec pos
  · obtain ⟨result, dvd⟩ := found.toDivisor
    rw [ite_eq_right found.ne_zero]
    exact ⟨(monic_of_ne_zero result.ne_zero).natDegree_pos.2 fun one => result.not_coprime (one ▸ isCoprime_one_right), dvd,
      .inl (degree_lt_degree result.smaller)⟩
  · rw [ite_eq_left zero]
    exact ⟨pos, dvd_rfl, .inr irreducible⟩

/-- Takes proper factors for as long as there are any. -/
def irreducibleFactor (f : Poly) : Poly := descend (fun g => properFactor g) f

/-- **Berlekamp's algorithm** finds an irreducible factor of every nonconstant polynomial. -/
theorem irreducibleFactor_spec (pos : 0 < f.natDegree) : Irreducible (irreducibleFactor f) ∧ irreducibleFactor f ∣ f := by
  obtain ⟨nonconstant, dvd⟩ := descend_induction (fun g => 0 < g.natDegree ∧ g ∣ f) (step := fun g => properFactor g) ⟨pos, dvd_rfl⟩
    fun g ⟨pos, dvd⟩ => ⟨(properFactor_spec pos).1, (properFactor_spec pos).2.1.trans dvd⟩
  exact ⟨(properFactor_spec nonconstant).2.2.resolve_left (descend_stuck _ f), dvd⟩

variable {α : Type} {e : α → Complexity.Tree} {f : α → Poly}

@[ptime] theorem ptime_findWitness (hf : PTime e f) (c : Bit) : PTime e fun a => findWitness (f a) c := by polytime

@[ptime] theorem ptime_irreducibleFactor (hf : PTime e f) : PTime e fun a => irreducibleFactor (f a) := by polytime

end BranchingTimeSpace.Shoup
