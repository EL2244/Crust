import MappingClasses.Leaf.NextBasin
import MappingClasses.Cover.Turns

/-!
# A small power of any class does not turn

A lift that fixes a cusp turns the arcs there, on average by some angle. We call it *steady* if this angle is zero. By
the pigeonhole principle a small power, corrected by full turns, turns very slowly. By `NextBasin` its first iterates
then reveal a fixed arc or an attracting leaf, so in fact it is steady. Hence the angle is rational, with a small
denominator.

This is the first step in the proof of Lemma 7.5. The paper deduces it from the theory of Nielsen and Thurston, with a
denominator that is linear in the size of the surface. Ours is quadratic, and the class may be of any type.
-/

noncomputable section

namespace MappingClasses.Leaf

open Equiv

variable {T T' : Triangulation} {p a b x : Cusp} {f g φ : Perm Cusp} {k : ℤ} {q : ℕ}

/-- The lift `g` fixes the cusp `p` and does not turn about it. -/
structure Steady (T : Triangulation) (p : Cusp) (g : Perm Cusp) : Prop extends Fixes T p g where
  turns : T.Turns g p 0

namespace Steady

variable (hg : Steady T p g)
include hg

theorem zpow (i : ℤ) : Steady T p (g ^ i) := ⟨hg.toFixes.zpow i, by simpa using hg.turns.zpow hg.isLift i⟩

theorem inv : Steady T p g⁻¹ := by simpa using hg.zpow (-1)

theorem conj (hφ : IsLift T T' φ) : Steady T' (φ p) (φ * g * φ⁻¹) :=
  ⟨⟨hφ.conj hg.isLift, (hg.turns.conj hφ).apply_eq⟩, hg.turns.conj hφ⟩

/-- No number of iterations takes an arc around the puncture. -/
theorem slow (ne : p ≠ x) (i : ℤ) : Ccw p ((g ^ i) x) (T.loop p x) := by
  simpa using ((hg.zpow i).turns.translates x ne.symm 1 1).2 (by simp)

end Steady

namespace Fixes

variable (hg : Fixes T p g)
include hg

/-- A lift that fixes an arc is steady. -/
theorem steady_of_fixed (ne : p ≠ a) (fixed : g a = a) : Steady T p g :=
  ⟨hg, .of_translates hg.isLift hg.apply_eq ne.symm ((hg.isLift.isLineMap hg.apply_eq).translates_zero ne.symm ne.symm
    (fixed.symm ▸ not_ccw_self_right) (fixed.symm ▸ not_ccw_self_right))⟩

/-- If the iterates of one cusp stay below another, then no cusp ever goes around. -/
theorem steady_of_above (up : Ccw p a (g a)) (above : Above p g a b) : Steady T p g := by
  have ne := up.ne₁₂.symm
  obtain ⟨m, -, hm⟩ := T.exists_floor_loop ne above.ccw.ne₁₃.symm
  refine ⟨hg, .of_translates hg.isLift hg.apply_eq ne ((hg.isLift.isLineMap hg.apply_eq).translates_of_bounded ne
    ((max (m + 1) 0 : ℤ) : ℚ) (fun n k => ⟨fun lt => ?_, fun lt => ?_⟩) ne)⟩ <;> rw [mul_zero] at lt
  · replace lt : k + max (m + 1) 0 < 0 := by exact_mod_cast lt
    have below := (Triangulation.ccw_zpow_loop_iff (T := T) (i := k) (j := 0) ne).2 (by omega)
    have le := hg.not_ccw_zpow up (Int.natCast_nonneg n)
    simp only [zpow_zero, Perm.one_apply] at below le
    rw [← zpow_natCast]
    by_picture [below, le, (above n).ne₁₂]
  · replace lt : 0 + max (m + 1) 0 < k := by exact_mod_cast lt
    exact ((zpow_natCast g n ▸ above n).trans hm).trans ((Triangulation.ccw_zpow_loop_iff ne).2 (by omega))

/-- A lift that turns slowly does not turn at all. -/
theorem steady_of_slow (ha : T.IsArc (p, a)) (slow : Ccw p ((g ^ (iterations T.size : ℤ)) a) (T.loop p a))
    (slow' : Ccw p ((g⁻¹ ^ (iterations T.size : ℤ)) a) (T.loop p a)) : Steady T p g := by
  have key {g : Perm Cusp} (hg : Fixes T p g) (slow : Ccw p ((g ^ (iterations T.size : ℤ)) a) (T.loop p a))
      (up : Ccw p a (g a)) : Steady T p g :=
    let ⟨_, hb, next⟩ := hg.exists_adjacent ha up slow
    next.elim (hg.steady_of_fixed hb.ne) fun next => hg.steady_of_above up next.above
  by_cases moved : g a = a
  · exact hg.steady_of_fixed ha.ne moved
  · exact (hg.up_or_up moved).elim (key hg slow) fun up => inv_inv g ▸ (key hg.inv slow' up).inv

/-- The angle is `k / q` exactly if the `q`-th power, less `k` full turns, is steady. -/
theorem steady_iff (pos : 0 < q) : Steady T p (T.loop p ^ (-k) * g ^ q) ↔ T.Turns g p (k / q) := by
  have power : Fixes T p (g ^ q) := zpow_natCast g q ▸ hg.zpow q
  have zero : (q : ℚ) * (k / q) + ((-k : ℤ) : ℚ) = 0 := by push_cast; field
  refine ⟨fun h => ⟨hg.apply_eq, fun x ne => ?_⟩,
    fun h => ⟨((loop T p).zpow _).mul power, zero ▸ (h.pow q).loop_mul power.isLift (-k)⟩⟩
  rw [← (hg.isLift.isLineMap hg.apply_eq).translates_pow_iff ne pos,
    ← (power.isLift.isLineMap power.apply_eq).translates_shift_mul_iff ne (-k), zero]
  exact h.turns.translates x ne

/-- **The angle at a puncture is rational,** with a denominator that is quadratic in the size of the surface. -/
theorem exists_turns : ∃ q : ℕ, 0 < q ∧ q ≤ iterations T.size ∧ ∃ k : ℤ, T.Turns g p (k / q) := by
  obtain ⟨a, edge⟩ := exists_farey p
  have pos := iterations_pos T.size
  -- `τ j` is the number of whole turns that `j` blocks of iterations make. Two of these numbers are congruent.
  choose τ τ₀ τ₁ using fun j : ℕ =>
    T.exists_floor_loop edge.ne.symm ((hg.zpow (j * iterations T.size)).apply_ne edge.ne.symm)
  obtain ⟨i, j, hij, hj, k, hk⟩ : ∃ i j, i < j ∧ j ≤ iterations T.size ∧ (iterations T.size : ℤ) ∣ τ j - τ i := by
    generalize iterations T.size = M at pos
    have := NeZero.of_pos pos
    obtain ⟨i, j, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun j : Fin (M + 1) => (τ j : ZMod M)) (by simp)
    rw [ZMod.intCast_eq_intCast_iff] at e
    rcases lt_or_gt_of_ne ne with h | h
    exacts [⟨i, j, h, j.is_le, e.dvd⟩, ⟨j, i, h, i.is_le, e.symm.dvd⟩]
  -- So if they are `q` blocks apart, then `g ^ q`, less `k` full turns, makes less than one turn in a whole block.
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hij.le
  have power (n : ℤ) : ((T.loop p ^ (-k) * g ^ q) ^ n) a = (T.loop p ^ (-k * n)) ((g ^ (q * n)) a) := by
    rw [((hg.commute_loop.symm.zpow_left _).pow_right q).mul_zpow, ← zpow_natCast g, ← zpow_mul, ← zpow_mul]
    rfl
  have within (i j : ℕ) {m n : ℤ} (hm : τ j + m = τ i) (hn : i * iterations T.size + n = j * iterations T.size) :
      Ccw p ((T.loop p ^ m) ((g ^ n) a)) (T.loop p a) := by
    have lo := τ₀ i
    have hi := τ₁ j
    rw [← ((loop T p).zpow 1).ccw_iff, zpow_apply_zpow _ 1] at lo
    rw [← ((loop T p).zpow m).ccw_iff, zpow_apply_zpow _ m, show m + (τ j + 1) = 1 + τ i by omega] at hi
    rw [← (hg.zpow (i * iterations T.size)).ccw_iff, hg.zpow_loop_comm, zpow_apply_zpow g, hn,
      show T.loop p a = (T.loop p ^ (1 : ℤ)) a by rw [zpow_one], hg.zpow_loop_comm]
    by_picture [hi, lo, ((loop T p).zpow 1).apply_ne (τ₁ i).ne₁₂.symm]
  refine ⟨q, by omega, by omega, k, (hg.steady_iff (by omega)).1 (steady_of_slow
    (((loop T p).zpow _).mul (zpow_natCast g q ▸ hg.zpow q)) (Triangulation.isArc_of_farey (a := (p, a)) edge) ?_ ?_)⟩
  · rw [power]
    exact within i (i + q) (by linarith) (by push_cast; ring)
  · rw [inv_zpow', power]
    exact within (i + q) i (by linarith) (by push_cast; ring)

end Fixes

/-- **Every class has a small power that is steady** at a given cusp. -/
theorem exists_steady_pow (hf : IsLift T T f) (p : Cusp) :
    ∃ n : ℕ, 0 < n ∧ n ≤ T.size * iterations T.size ∧ ∃ g, g * (f ^ n)⁻¹ ∈ T.deck ∧ Steady T p g := by
  obtain ⟨n, pos, le, δ, hδ, fixed⟩ := hf.exists_pow_fixes p
  have hg : Fixes T p (δ * f ^ n) := ⟨(hf.pow n).deck_mul hδ, fixed⟩
  obtain ⟨q, pos', le', k, turns⟩ := hg.exists_turns
  refine ⟨n * q, Nat.mul_pos pos pos', Nat.mul_le_mul le le', _, ?_, (hg.steady_iff pos').2 turns⟩
  rw [pow_mul, mul_assoc]
  exact mul_mem (zpow_mem (T.loop_mem p) _) ((hf.pow n).pow_mul_inv_mem (by simpa) q)

end MappingClasses.Leaf
