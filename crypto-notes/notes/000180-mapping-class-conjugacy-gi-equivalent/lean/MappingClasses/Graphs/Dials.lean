import Mathlib

/-!
# Cyclic permutation groups are 2-closed

The cycles of a permutation are like dials, all of which it advances by one step. A setting of the dials can be reached
if it can be reached on every two of them. This is the Chinese remainder theorem, in its form for moduli with common
factors (Sections 3.2 and 7.4).
-/

noncomputable section

namespace MappingClasses

open Equiv Function

/-- The greatest common divisor distributes over the least common multiple. -/
private theorem gcd_lcm_dvd {a b c d : ℕ} (ha : a.gcd c ∣ d) (hb : b.gcd c ∣ d) : (a.lcm b).gcd c ∣ d := by
  obtain rfl | pos := a.eq_zero_or_pos
  · simpa using ha
  have half {a b : ℕ} (hb : b.gcd c ∣ d) : a.gcd b * (a.lcm b).gcd c ∣ a * d := by
    refine dvd_trans ?_ (Nat.mul_dvd_mul_left a hb)
    rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, Nat.gcd_mul_lcm]
    exact Nat.gcd_dvd_gcd_of_dvd_right _ (Nat.mul_dvd_mul_right (Nat.gcd_dvd_left a b) c)
  have both := Nat.dvd_gcd (half (a := a) hb) (Nat.gcd_comm b a ▸ Nat.lcm_comm b a ▸ half (a := b) ha)
  rw [Nat.gcd_mul_right] at both
  exact Nat.dvd_of_mul_dvd_mul_left (Nat.gcd_pos_of_pos_left b pos) both

/-- **The Chinese remainder theorem.** A system of congruences is solvable as soon as every two of them are. -/
theorem exists_modEq_of_pairwise {ι : Type*} (s : Finset ι) (n a : ι → ℕ)
    (h : ∀ i ∈ s, ∀ j ∈ s, ∃ t, t ≡ a i [MOD n i] ∧ t ≡ a j [MOD n j]) : ∃ t, ∀ i ∈ s, t ≡ a i [MOD n i] := by
  classical
  -- We add the congruences one at a time. `M` is the least common multiple of the moduli so far.
  suffices ∃ t M : ℕ, (∀ i ∈ s, n i ∣ M ∧ t ≡ a i [MOD n i]) ∧ ∀ c d, (∀ i ∈ s, (n i).gcd c ∣ d) → M.gcd c ∣ d from
    let ⟨t, _, solves, _⟩ := this
    ⟨t, fun i hi => (solves i hi).2⟩
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, by simp, by simp⟩
  | insert j s _ ih =>
    obtain ⟨t, M, solves, least⟩ := ih fun i hi k hk => h i (by simp [hi]) k (by simp [hk])
    have compatible : t ≡ a j [MOD M.gcd (n j)] := by
      refine Nat.modEq_iff_dvd.2 (Int.natCast_dvd.2 (least _ _ fun i hi => Int.natCast_dvd.1 (Nat.modEq_iff_dvd.1 ?_)))
      obtain ⟨u, left, right⟩ := h i (by simp [hi]) j (by simp)
      exact (((solves i hi).2.trans left.symm).of_dvd (Nat.gcd_dvd_left ..)).trans (right.of_dvd (Nat.gcd_dvd_right ..))
    obtain ⟨u, old, new⟩ := Nat.chineseRemainder' compatible
    simp only [Finset.forall_mem_insert]
    exact ⟨u, M.lcm (n j), ⟨⟨Nat.dvd_lcm_right .., new⟩, fun i hi =>
      ⟨(solves i hi).1.trans (Nat.dvd_lcm_left ..), (old.of_dvd (solves i hi).1).trans (solves i hi).2⟩⟩,
      fun c d all => gcd_lcm_dvd (least c d all.2) all.1⟩

variable {X : Type*}

/-- Two iterates agree at a periodic point exactly if their exponents agree modulo the length of its cycle. -/
theorem iterate_eq_iterate_iff_modEq {f : X → X} {x : X} (periodic : x ∈ periodicPts f) (s t : ℕ) :
    f^[s] x = f^[t] x ↔ s ≡ t [MOD minimalPeriod f x] := by
  have pos := minimalPeriod_pos_of_mem_periodicPts periodic
  rw [Nat.ModEq, ← iterate_eq_iterate_iff_of_lt_minimalPeriod (s.mod_lt pos) (t.mod_lt pos),
    iterate_mod_minimalPeriod_eq, iterate_mod_minimalPeriod_eq]

/-- **Cyclic groups are 2-closed.** If every two points of `s` are taken to their targets by some power of `π`, then all
are taken there by one power. -/
theorem exists_pow_of_pairwise [Finite X] (π : Perm X) (s : Set X) (target : X → X)
    (h : ∀ x ∈ s, ∀ y ∈ s, ∃ t : ℕ, (π ^ t) x = target x ∧ (π ^ t) y = target y) :
    ∃ t : ℕ, ∀ x ∈ s, (π ^ t) x = target x := by
  have := Fintype.ofFinite s
  choose a ha _ using fun x : s => h x x.2 x x.2
  have dial (x : s) (t : ℕ) : (π ^ t) x = target x ↔ t ≡ a x [MOD minimalPeriod π x] := by
    rw [← ha, Perm.coe_pow, Perm.coe_pow, iterate_eq_iterate_iff_modEq (π.injective.mem_periodicPts _)]
  obtain ⟨t, all⟩ := exists_modEq_of_pairwise Finset.univ (fun x : s => minimalPeriod π x) a fun x _ y _ => by
    simpa only [dial] using h x x.2 y y.2
  exact ⟨t, fun x hx => (dial ⟨x, hx⟩ t).2 (all _ (Finset.mem_univ _))⟩

end MappingClasses
