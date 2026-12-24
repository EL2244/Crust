import MappingClasses.Closed.Periodic.Orbit

/-!
# The lifts that fix a wall

A curve of the quotient may be covered several times by a curve of the surface. Its loop is then a root of the
translation along a wall. We show that the oriented wall determines this loop, and that a free action reverses no wall.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation

namespace Amalgam

variable {T : Triangulation} [T.IsClosed] {G : Subgroup (Perm T.Circle)} {w : T.Circle} {c d : G}

/-- `c` generates the stabilizer of the wall `w` in `G`, and moves forwards along it. -/
structure IsRoot (w : T.Circle) (c : G) : Prop where
  apply_eq : c.1 w = w
  generates : ∀ g : G, g.1 w = w → ∃ k : ℤ, g = c ^ k
  exists_pow : ∃ n : ℕ, c.1 ^ n = w.push

theorem IsRoot.conj (h : IsRoot w c) (t : G) (mod : t.1 ∈ T.mod) : IsRoot (t.1 w) (t * c * t⁻¹) where
  apply_eq := by simp [h.apply_eq]
  generates g fixed := (h.generates (t⁻¹ * g * t) (by simp [fixed])).imp fun k eq => by
    rw [conj_zpow, ← eq]
    simp [mul_assoc]
  exists_pow := h.exists_pow.imp fun n eq => by simp [Circle.push_apply mod, eq]

theorem IsRoot.rev (h : IsRoot w c) (le : G ≤ T.mod) : IsRoot w.rev c⁻¹ where
  apply_eq := Perm.inv_eq_iff_eq.2 (by rw [← Circle.rev_apply (le c.2), h.apply_eq])
  generates g fixed :=
    let ⟨k, eq⟩ := h.generates g (Circle.rev_inj.1 ((Circle.rev_apply (le g.2) w).trans fixed))
    ⟨-k, by simp [eq]⟩
  exists_pow := h.exists_pow.imp fun n eq => by simp [Circle.push_rev, eq]

/-- The stabilizer of a wall has only one generator that moves forwards. -/
theorem IsRoot.unique (hc : IsRoot w c) (hd : IsRoot w d) : c = d := by
  obtain ⟨m, hm⟩ := hc.exists_pow
  obtain ⟨n, hn⟩ := hd.exists_pow
  have speed {c d : G} {m n : ℕ} {k : ℤ} (hm : c.1 ^ m = w.push) (hn : d.1 ^ n = w.push) (eq : c = d ^ k) :
      n = m * k := by
    have : d.1 ^ (n - m * k) = 1 := by
      rw [zpow_sub, mul_inv_eq_one, mul_comm, zpow_mul, ← Subgroup.coe_zpow G d k, ← eq, zpow_natCast, zpow_natCast, hm,
        hn]
    refine sub_eq_zero.1 (Circle.zpow_push_eq_one (x := w) ?_)
    rw [← hn, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, this, one_zpow]
  obtain ⟨k, hk⟩ := hd.generates c hc.apply_eq
  obtain ⟨l, hl⟩ := hc.generates d hd.apply_eq
  obtain rfl : m = n :=
    Nat.dvd_antisymm (Int.natCast_dvd_natCast.1 ⟨k, speed hm hn hk⟩) (Int.natCast_dvd_natCast.1 ⟨l, speed hn hm hl⟩)
  have ne : m ≠ 0 := fun zero => one_ne_zero (Circle.zpow_push_eq_one (x := w) (k := 1) (by simp [← hm, zero]))
  rw [hk, show k = 1 from mul_left_cancel₀ (Int.natCast_ne_zero.2 ne) (by rw [← speed hm hn hk, mul_one]), zpow_one]

/-- A lift that reverses a wall has finite order. -/
theorem isOfFinOrder_of_reverses {f : Perm Cusp} {q : ℕ} (period : Lines.HasPeriod T f q) {g : Perm T.Circle}
    (hg : g ∈ T.extended f) (reverses : g w = w.rev) : IsOfFinOrder g := by
  have twice : (g ^ 2) w = w := by
    rw [pow_two, Perm.mul_apply, reverses, ← Circle.rev_apply (period.le_mod hg), reverses, Circle.rev_rev]
  obtain ⟨k, eq⟩ := Circle.exists_eq_zpow_push (period.pow_mem_pi (pow_mem hg 2))
    (Perm.pow_apply_eq_self_of_apply_eq_self twice q)
  have flip : (w.push ^ k)⁻¹ = w.push ^ k := by
    rw [← inv_zpow, ← Circle.push_rev, ← reverses, Circle.push_apply (period.le_mod hg), conj_zpow, ← eq, ← pow_mul,
      ← pow_succ', pow_succ, mul_inv_cancel_right]
  have := Circle.zpow_push_eq_one (x := w) (k := k + k) (by rw [zpow_add]; exact mul_eq_one_iff_inv_eq.2 flip)
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨2 * q, Nat.mul_pos two_pos period.pos, by
    rw [pow_mul, eq, show k = 0 by omega, zpow_zero]⟩

end Amalgam

end MappingClasses
