import Vrf.Transparency.Main.Bytes
/-! # Pins of the byte-level system -/
noncomputable section
namespace Vrf.Transparency.Bytes
open Classical Common Vrf.Math Vrf.Vole Vrf.Nizk
/-- What each claim says. -/
theorem rel_pin (long p p' l) (k k' : Key long) :
    (rel (long, .key p) ⟨long, k, k'⟩ ↔ Nets.E k p.h = p.c ∧ k' = k) ∧
    (rel (long, .labels p l) ⟨long, k, k'⟩ ↔ Nets.E k p.h = p.c ∧ k' = k ∧ ∀ r ∈ l, (keys long).label k p r.1 = r.2) ∧
    (rel (long, .rotation p p' l) ⟨long, k, k'⟩ → Nets.E k p.h = p.c ∧ Nets.E k' p'.h = p'.c ∧ p.odd ≠ p'.odd ∧
      ∀ r ∈ l, ∃ u, (keys long).label k p u = r.1 ∧ (keys long).label k' p' u = r.2) ∧
    ∀ w, ¬ rel (long, .key p) ⟨!long, w⟩ := by
  have e (c) : rel (long, c) ⟨long, k, k'⟩ ↔ (Alternating.labelling (S := Word 127) Nets.E).rel c.says (k, k') := by simp [rel, pick]
  refine ⟨(e _).trans ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, nofun⟩⟩, e _, fun h => ?_, fun w => by cases long <;> simp [rel, pick]⟩
  obtain ⟨a, b, ⟨j, c, d⟩, f⟩ := (e _).1 h
  exact ⟨a, b, by rw [show p.odd = _ from c, show p'.odd = _ from d]; simp, f⟩
/-- Only one value of the seed's hash is refused. -/
theorem live_pin (long) : ∃ h₀, ∀ c : Claim, (∀ p ∈ c.says.pubs, p.h ≠ h₀) → Live (long, c) := by
  obtain ⟨h₀, e⟩ := (asconExact K (Word 127) long).2
  refine ⟨h₀, fun c n p m k z => n p m (e p k ?_)⟩
  have at' (i) (hi : i < keyBits long + 64 + 320) := congrFun z ⟨i, hi⟩
  have kb : 128 ≤ keyBits long ∧ keyBits long ≤ 136 := by cases long <;> simp [keyBits]
  have k0 : k = 0 := funext fun j => by
    have hj : j.val < keyBits long := j.2
    by_cases c : j.val < 128
    · have := at' j (by omega); simp only [keys, if_pos c, read] at this; rw [dif_pos j.2] at this; exact this
    · have := at' (j + 64) (by omega)
      simp only [keys] at this
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel] at this
      exact ((dif_pos j.2).symm.trans this :)
  subst k0
  funext x
  rcases x with j | j | ⟨i, j⟩
  · rfl
  · simp [asconKeys, Nets.word]; rfl
  · have hj := ZMod.val_lt j
    have := at' (keyBits long + 64 + (64 * i + j.val)) (by omega)
    simp only [keys] at this
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left, flat] at this
    have a : Fin.ofNat 5 ((64 * i.val + j.val) % 320 / 64) = i := Fin.ext (by simp; omega)
    have b : ((64 * i.val + j.val : ℕ) : ZMod 64) = j := by
      push_cast; rw [show (64 : ZMod 64) = 0 from rfl]; simp
    rw [a, b] at this; exact this
/-- The simulator serves what the prover serves. -/
theorem simulates (cap h D t c s l) (ok : (job (cap := cap) h D s.1 s.2).ok) (lv : Live s) : let A := job (cap := cap) h D s.1 s.2
    (system (cap := cap) h D t c).simulate s l = (do
      let m ← A.F.fresh.fake (A.F.faker c) (A.s, A.L.blank)
      pure (m.map fun m => A.F.encode (coins := 0) { m.π with }, ⟨s, m⟩ :: l)) := if_pos ⟨ok, lv⟩
/-- The error at 2^64 queries and 2^40 proofs of the largest shape. -/
theorem figure : let N : ℝ := 2 ^ 64 + 2 ^ 40 * most (2 ^ 16); 2 ^ 27 ≤ most (2 ^ 16) ∧ 3 * N / 2 ^ 128 + 7 * N ^ 2 / 2 ^ 256 ≤ 1 / 2 ^ 59 := by
  norm_num [most]
/-- The hiding term at 2^64 queries, 2^40 proofs of lookups of 3 labels or rotations, 2^20 counters and t = 2. -/
theorem figure_hides (cap) (hc : 137 ≤ cap) : let M : ℝ := 2 ^ 64 + 2 ^ 40 * 2 ^ 20 + 3 * 2 ^ 40 * most 3
    2 * M / 2 ^ 128 + (2 ^ 40 : ℕ).choose 3 / (2 ^ 128) ^ 2 + 2 ^ 40 * ((lookup (cap := cap) false 0 true).faker (2 ^ 20)).stuck + M ^ 2 / 2 ^ 256 ≤
      1 / 2 ^ 62 := by
  have h := givesUp cap (2 ^ 20) hc le_rfl (by norm_num)
  have c : ((2 ^ 40 : ℕ).choose 3 : ℝ) ≤ (2 ^ 40) ^ 3 := by exact_mod_cast Nat.choose_le_pow _ _
  generalize ((2 ^ 40 : ℕ).choose 3 : ℝ) = x at *
  generalize Faker.stuck _ = s at *
  norm_num [most] at *; linarith
end Vrf.Transparency.Bytes
