import MappingClasses.Periodic.ConePoints
import MappingClasses.Periodic.Invariance

/-!
# The rotation type of a puncture determines its monodromy

This is a step in the proof of Lemma 7.3. Let the loop around a puncture of the quotient have monodromy `a ∈ ℤ/q`, of
order `e`. A puncture above it first returns after `j` steps, where `j` is the least positive number with `j ≡ m a` for
some `m`. It has then turned by `m / e` of a full turn. Conversely, `j` and `m / e` determine `a`.
-/

noncomputable section

namespace MappingClasses

open Equiv

open Subgroup

namespace Triangulation.IsRootOfLoop

variable {T T' : Triangulation} {g g' : Perm Cusp} {q : ℕ} {p p' : Cusp} {τ : T.overgroup g}
  {ρ : T.overgroup g →* Multiplicative (ZMod q)} (root : T.IsRootOfLoop p τ)
include root

theorem zpow_apply_eq (i : ℤ) : (τ ^ i).1 p = p := Perm.zpow_apply_eq_self_of_apply_eq_self root.apply_eq i

variable (hρ : IsMonodromy ρ)
include hρ

/-- The puncture covers that of the quotient as many times as the order of its monodromy. -/
theorem pow_orderOf : τ.1 ^ orderOf (ρ τ) = T.loop p := by
  obtain ⟨e, loop⟩ := root.exists_pow
  obtain ⟨k, eq⟩ := exists_eq_zpow_loop ((hρ.eq_one_iff (τ ^ (orderOf (ρ τ) : ℤ))).1 (by simp [pow_orderOf_eq_one]))
    (root.zpow_apply_eq _)
  have eq : τ ^ (orderOf (ρ τ) : ℤ) = τ ^ (e * k) := Subtype.ext (by simpa [zpow_mul, loop] using eq)
  rw [← orderOf_dvd_sub_iff_zpow_eq_zpow, root.orderOf_eq, Nat.cast_zero, zero_dvd_iff, sub_eq_zero] at eq
  rwa [Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) (Int.natCast_dvd_natCast.1 ⟨k, eq⟩)]
  rw [← map_pow, hρ.eq_one_iff]
  simpa [loop] using T.loop_mem p

/-- The powers that fix the puncture are the multiples of its monodromy. -/
theorem puncture_pow_eq_iff (n : ℕ) :
    T.puncture ((g ^ n) p) = T.puncture p ↔ Multiplicative.ofAdd (n : ZMod q) ∈ zpowers (ρ τ) := by
  rw [puncture_eq_iff]
  constructor
  · rintro ⟨δ, deck, fixed⟩
    obtain ⟨i, eq⟩ := root.generates ⟨δ * g ^ n, mul_mem (deck_le_overgroup deck) (pow_mem self_mem_overgroup n)⟩ fixed
    exact ⟨i, by simp [← map_zpow, ← eq, hρ.eq_natCast_iff, deck]⟩
  · rintro ⟨i, eq⟩
    exact ⟨_, (hρ.eq_natCast_iff (τ ^ i) n).1 (by simpa using eq), by simpa using root.zpow_apply_eq i⟩

/-- The rotation type in terms of the monodromy. -/
theorem exists_rotationType [NeZero q] (hg : IsLift T T g) :
    ∃ j m : ℕ, T.rotationType g p = (j, (m : ℚ) / orderOf (ρ τ)) ∧
      ρ τ ^ m = .ofAdd (j : ZMod q) ∧ ∃ s : ℕ, Multiplicative.ofAdd (j : ZMod q) ^ s = ρ τ := by
  have cast (n : ℕ) : Multiplicative.ofAdd (1 : ZMod q) ^ n = .ofAdd (n : ZMod q) := by rw [← ofAdd_nsmul, nsmul_one]
  let j := orderMod (zpowers (ρ τ)) (.ofAdd 1)
  have least : IsLeast _ j := isLeast_orderMod ⟨q, NeZero.pos q, by simp [cast]⟩
  simp only [cast] at least
  obtain ⟨m, lt, power⟩ : ∃ m < orderOf (ρ τ), ρ τ ^ m = .ofAdd (j : ZMod q) := by
    simpa using mem_zpowers_iff_mem_range_orderOf.1 least.1.2
  have pos : (0 : ℚ) < orderOf (ρ τ) := by exact_mod_cast orderOf_pos (ρ τ)
  refine ⟨j, m, HasRotationType.rotationType_eq ⟨by simpa only [root.puncture_pow_eq_iff hρ] using least,
    div_nonneg m.cast_nonneg pos.le, (div_lt_one pos).2 (by exact_mod_cast lt), _,
    (hρ.eq_natCast_iff (τ ^ m) j).1 (by simpa using power), ?_⟩ hg, power, ?_⟩
  · obtain ⟨x, ne⟩ := exists_ne p
    simpa using Turns.of_pow_apply (k := m) (isLift_of_mem_overgroup hg (τ ^ m).2) (root.zpow_apply_eq m) ne
      (orderOf_pos (ρ τ)) (by simp [← root.pow_orderOf hρ, ← pow_mul, mul_comm])
  · obtain ⟨n, value⟩ : ∃ n : ℕ, Multiplicative.ofAdd (n : ZMod q) = ρ τ := ⟨(ρ τ).toAdd.val, by simp⟩
    obtain ⟨s, rfl⟩ : j ∣ n := pow_mem_iff_orderMod_dvd.1 (by rw [cast, value]; exact mem_zpowers _)
    exact ⟨s, by rw [← cast, ← pow_mul, cast, value]⟩

/-- Punctures of the same rotation type have the same monodromy. -/
theorem monodromy_eq [NeZero q] {τ' : T'.overgroup g'} {ρ' : T'.overgroup g' →* Multiplicative (ZMod q)}
    (root' : T'.IsRootOfLoop p' τ') (hρ' : IsMonodromy ρ') (hg : IsLift T T g) (hg' : IsLift T' T' g')
    (same : T'.rotationType g' p' = T.rotationType g p) : ρ' τ' = ρ τ := by
  obtain ⟨j, m, type, up, s, down⟩ := root.exists_rotationType hρ hg
  obtain ⟨j', m', type', up', s', down'⟩ := root'.exists_rotationType hρ' hg'
  obtain ⟨rfl, angle⟩ := Prod.mk.inj (type'.symm.trans (same.trans type))
  have order {a b : Multiplicative (ZMod q)} {m s : ℕ} (up : a ^ m = b) (down : b ^ s = a) : orderOf a = orderOf b :=
    Nat.dvd_antisymm (down ▸ orderOf_pow_dvd s) (up ▸ orderOf_pow_dvd m)
  rw [order up down, order up' down', div_left_inj' (Nat.cast_ne_zero.2 (orderOf_pos _).ne'), Nat.cast_inj] at angle
  calc ρ' τ' = ((.ofAdd (j' : ZMod q) ^ s) ^ m) ^ s' := by rw [down, up, down']
    _ = ((.ofAdd (j' : ZMod q) ^ s') ^ m') ^ s := by simp only [← pow_mul, angle]; ring_nf
    _ = ρ τ := by rw [down', up', down]

end Triangulation.IsRootOfLoop

end MappingClasses
