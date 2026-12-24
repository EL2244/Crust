import Shared.Complexity.DataMovement.Segments

/-!
# Multiselection

A circuit of linear size fetches `2 ^ v / v⁵` bits, at addresses that are part of its input, from a string of `2 ^ v` bits. This
is a weak form of a theorem of Holmgren and Rothblum, who have `v³` in place of `v⁵`. The string is cut into segments of about
`v³` bits. Each request fetches its segment, and then selects its bit with a multiplexer.
-/

noncomputable section
namespace Complexity
set_option synthInstance.maxSize 1024

variable {α : Type} {e : α → Tree} {v g q : α → ℕ}

/-- Selecting one bit from a string of `2 ^ g`, by comparing its address with every address. -/
theorem UCircO.select_bit (hg : PTime e g) (small : PBound e fun a => 2 ^ g a) :
    UCircO e (fun a (x : ((Fin (g a) → F2) → F2) × (Fin (g a) → F2)) => x.1 x.2) fun a => 2 ^ g a * (g a + 1) := by
  have hit := (UCircO.word_eq (e := ext e fun a => Fin (g a) → F2) hg.weaken).inputs
    (fun (p : Σ a, Fin (g a) → F2) (x : ((Fin (g p.1) → F2) → F2) × (Fin (g p.1) → F2)) => (x.2, p.2)) (by ptime)
  obtain ⟨C, term⟩ := (UCircO.fixed fun y : Bool × F2 => if y.1 then y.2 else 0).comp
    (hit.prodMk (g := fun p x => x.1 p.2) (UProj.bigO (by ptime)))
  exact ((UCirc.sum_univ (s := fun a => C * (g a + 1))
    (f := fun a b (x : ((Fin (g a) → F2) → F2) × (Fin (g a) → F2)) => if decide (x.2 = b) then x.1 b else 0) (.const _)
    (.cube hg small) term).bigO.congr (by simp)).of_le_mul (C + 1) fun a => by simp; grind

theorem pow_five_le_two_pow (v : ℕ) : v ^ 5 ≤ 5 ^ 5 * 2 ^ v :=
  calc v ^ 5 ≤ (5 * 2 ^ (v / 5)) ^ 5 := Nat.pow_le_pow_left (by have := @Nat.lt_two_pow_self (v / 5); omega) 5
    _ ≤ 5 ^ 5 * 2 ^ v := by
      rw [mul_pow, ← pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (Nat.div_mul_le_self v 5))

/-- The three costs: moving all segments, sorting the wanted ones, and selecting bits from them. Each is linear. -/
theorem multiselection_cost {v g r q : ℕ} (pos : 1 ≤ v) (split : g + r = v) (few : q * v ^ 5 ≤ 2 ^ v)
    (upper : 2 ^ g ≤ v ^ 3) (lower : v ^ 3 ≤ 5 ^ 5 * 2 ^ g) :
    2 ^ r * ((v + 1) ^ 3 + 2 ^ g) + (q + 1) * (v + 1) ^ 2 * (v + 1 + 2 ^ g) + q * (2 ^ g * (g + 1) + 1) ≤ 10 ^ 5 * 2 ^ v := by
  have succ_le : v + 1 ≤ 2 * v := by omega
  have le_cube : v ≤ v ^ 3 := Nat.le_self_pow (by norm_num) v
  have moving : 2 ^ r * ((v + 1) ^ 3 + 2 ^ g) ≤ 25001 * 2 ^ v :=
    calc 2 ^ r * ((v + 1) ^ 3 + 2 ^ g) ≤ 2 ^ r * ((2 * v) ^ 3 + 2 ^ g) := by gcongr
      _ ≤ 2 ^ r * (25001 * 2 ^ g) := Nat.mul_le_mul_left _ (by rw [mul_pow]; omega)
      _ = 25001 * 2 ^ v := by rw [← split]; ring
  have sorting : (q + 1) * (v + 1) ^ 2 * (v + 1 + 2 ^ g) ≤ 12 * (q * v ^ 5 + v ^ 5) :=
    calc (q + 1) * (v + 1) ^ 2 * (v + 1 + 2 ^ g) ≤ (q + 1) * (2 * v) ^ 2 * (3 * v ^ 3) := by gcongr; omega
      _ = 12 * (q * v ^ 5 + v ^ 5) := by ring
  have selecting : q * (2 ^ g * (g + 1) + 1) ≤ 3 * (q * v ^ 5) :=
    have : g + 1 ≤ 2 * v ^ 2 := by have := Nat.le_self_pow two_ne_zero v; omega
    have : 1 ≤ v ^ 5 := Nat.pow_pos pos
    calc q * (2 ^ g * (g + 1) + 1) ≤ q * (v ^ 3 * (2 * v ^ 2) + v ^ 5) := by gcongr q * (?_ * ?_ + ?_)
      _ = 3 * (q * v ^ 5) := by ring
  have := pow_five_le_two_pow v
  omega

/-- **Multiselection.** At most `2 ^ v / v⁵` bits of a string of `2 ^ v` bits are fetched with `O(2 ^ v)` gates. -/
theorem UCircO.multiselection (hv : PTime e v) (hq : PTime e q) (small : PBound e fun a => 2 ^ v a) (pos : ∀ a, 1 ≤ v a)
    (few : ∀ a, q a * v a ^ 5 ≤ 2 ^ v a) :
    UCircO e (fun a (x : ((Fin (v a) → F2) → F2) × (Fin (q a) → Fin (v a) → F2)) i => x.1 (x.2 i)) fun a => 2 ^ v a := by
  -- An address consists of `g` bits for the place in a segment, and `r` bits for the segment.
  obtain ⟨g, r, hg, hr, split, upper, lower⟩ : ∃ g r : α → ℕ, PTime e g ∧ PTime e r ∧ (∀ a, g a + r a = v a) ∧
      (∀ a, 2 ^ g a ≤ v a ^ 3) ∧ ∀ a, v a ^ 3 ≤ 5 ^ 5 * 2 ^ g a := by
    refine ⟨fun a => min (v a) (Nat.log 2 (v a ^ 3)), fun a => v a - Nat.log 2 (v a ^ 3), by ptime, by ptime,
      fun a => by dsimp only; omega, fun a => ?_, fun a => ?_⟩
    · exact (Nat.pow_le_pow_right two_pos (min_le_right ..)).trans (Nat.pow_log_le_self 2 (Nat.pow_pos (pos a)).ne')
    · rcases min_choice (v a) (Nat.log 2 (v a ^ 3)) with h | h <;> simp only [h]
      · exact (Nat.pow_le_pow_right (pos a) (by norm_num)).trans (pow_five_le_two_pow _)
      · have := Nat.lt_pow_succ_log_self one_lt_two (v a ^ 3)
        rw [Nat.pow_succ 2] at this
        omega
  obtain rfl : v = fun a => g a + r a := funext fun a => (split a).symm
  have smaller : PBound e fun a => 2 ^ g a := small.two_pow_of_le fun a => Nat.le_add_right ..
  have fits (a : α) : 2 ^ r a + q a ≤ 2 ^ (g a + r a + 1) := by
    have := (Nat.le_mul_of_pos_right (q a) (Nat.pow_pos (pos a))).trans (few a)
    have := Nat.pow_le_pow_right two_pos (Nat.le_add_left (r a) (g a))
    grind
  have segments := (UCircO.fetch_segments hr hq hv.succ (small.mul (.const 2)) fits (fun a => by omega)
    (.cube hg smaller)).inputs
    (fun a (x : ((Fin (g a + r a) → F2) → F2) × (Fin (q a) → Fin (g a + r a) → F2)) =>
      (fun segment place => x.1 (Fin.append place segment), fun i j => x.2 i (Fin.natAdd (g a) j))) (by ptime)
  have selections := UCircO.pi (.fin hq) (fun a => 2 ^ g a * (g a + 1))
    (f := fun a (z : (Fin (q a) → Fin (g a + r a) → F2) × (Fin (q a) → (Fin (g a) → F2) → F2)) i =>
      z.2 i fun j => z.1 i (Fin.castAdd (r a) j))
    (((UCircO.select_bit hg smaller).pull _ ptree_ext).inputs
      (fun (p : Σ a, Fin (q a)) (z : (Fin (q p.1) → Fin (g p.1 + r p.1) → F2) × (Fin (q p.1) → (Fin (g p.1) → F2) → F2)) =>
        (z.2 p.2, fun j => z.1 p.2 (Fin.castAdd (r p.1) j))) (by ptime))
  refine (((selections.mono fun a => Nat.le_add_left ..).comp (UProj.id.snd.bigO.prodMk
    (segments.mono fun a => Nat.le_add_right ..))).congr fun a x => ?_).of_le_mul (10 ^ 5) fun a => ?_
  · simp only [Fin.append_castAdd_natAdd]
  · simpa using multiselection_cost (pos a) rfl (few a) (upper a) (lower a)

end Complexity
