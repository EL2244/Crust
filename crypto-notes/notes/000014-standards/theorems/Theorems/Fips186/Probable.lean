import Theorems.Fips186.Numbers
import Mathlib.NumberTheory.Real.Irrational

/-! The range of the prime factors, B.9, and the searches of A.1.3 and A.1.6. -/
namespace Standards.Fips186
open Rfc8017 (Positive)

/-! ## The range of A.1.1 -/

/-- B.10, step 13: the bound in integers. -/
theorem floorRoot_lt_iff {L x : ℕ} : floorRoot L < x ↔ 2 * (2 ^ (L - 1)) ^ 2 < x ^ 2 := Nat.sqrt_lt'

/-- B.10, step 13. -/
theorem floorRoot_eq (L : ℕ) : floorRoot L = ⌊√2 * 2 ^ (L - 1)⌋₊ := by
  rw [floorRoot, ← Real.nat_floor_real_sqrt_eq_nat_sqrt]
  simp

/-- A.1.3, steps 4.4 and 5.4: the comparison with `√2 · 2^(L - 1)`. -/
theorem le_floorRoot_iff {L x : ℕ} : x ≤ floorRoot L ↔ (x : ℝ) < √2 * 2 ^ (L - 1) := by
  have : Irrational (√2 * (2 ^ (L - 1) : ℕ)) := irrational_sqrt_two.mul_natCast (by positivity)
  rw [floorRoot_eq, Nat.le_floor_iff (by positivity), le_iff_lt_or_eq, or_iff_left]
  simpa using (this.ne_nat x).symm

/-- A.1.1, 2 (b) and (c). -/
theorem inRange_iff {L x : ℕ} : InRange L x ↔ √2 * 2 ^ (L - 1) ≤ (x : ℝ) ∧ x ≤ 2 ^ L - 1 := by
  rw [InRange, ← not_le, le_floorRoot_iff, not_lt]

/-! ## B.9 -/

/-- B.9, step 7, and A.1.3, steps 4.5 and 5.6: `Y` passes both checks, or fails one. -/
def Accepts (test : Test) (e Y : ℕ) : Prop := (Y - 1).gcd e = 1 ∧ test Y = some true
def Rejects (test : Test) (e Y : ℕ) : Prop := (Y - 1).gcd e = 1 → test Y = some false

private theorem check {α} {test : Test} {e Y : ℕ} {x y : IfEnds α} {r : α} :
    ((if (Y - 1).gcd e = 1 then test Y else pure false) >>= fun b => if b = true then x else y) = some r ↔
      Accepts test e Y ∧ x = some r ∨ Rejects test e Y ∧ y = some r := by
  unfold Accepts Rejects
  split <;> rcases test Y with _ | _ | _ <;> simp [*]

private theorem check' {α} {test : Test} {e Y : ℕ} {x y : IfEnds α} {r : α} :
    (if (Y - 1).gcd e = 1 then test Y >>= fun b => if b = true then x else y else y) = some r ↔
      Accepts test e Y ∧ x = some r ∨ Rejects test e Y ∧ y = some r := by
  rw [← check]; split <;> simp

private theorem exists_succ {P : ℕ → Prop} : (∃ k, P k) ↔ P 0 ∨ ∃ k, P (k + 1) := Nat.or_exists_add_one.symm

namespace probablePrimeFactor
variable {test : ℕ → Test} {nlen e : ℕ} {c : Residue}

/-- B.9, step 2: both inverses exist after step 1. -/
theorem inverses {r₁ r₂ : ℕ} (h₁ : 0 < r₁) (h₂ : 1 < r₂) (h : (2 * r₁).gcd r₂ = 1) :
    (∃ u, inverse (r₂ % (2 * r₁)) (2 * r₁) = some u) ∧ ∃ v, inverse (2 * r₁ % r₂) r₂ = some v := by
  have key {z a : ℕ} (ha : 1 < a) (h : z.Coprime a) : ∃ u, inverse (z % a) a = some u := by
    obtain ⟨u, hu, e⟩ := Nat.exists_mul_mod_eq_one_of_coprime h ha
    rw [← Nat.mod_mul_mod] at e
    exact ⟨u, inverse_eq_some.2 ⟨Nat.pos_of_ne_zero fun h0 => by simp [h0] at e, Nat.mod_lt _ (by omega), hu, e⟩⟩
  exact ⟨key (by omega) (Nat.Coprime.symm h), key h₂ h⟩

/-- B.9, step 2: the comment. -/
theorem crt {r₁ r₂ u v : ℕ} (hu : inverse (r₂ % (2 * r₁)) (2 * r₁) = some u) (hv : inverse (2 * r₁ % r₂) r₂ = some v) :
    (u * r₂ - v * (2 * r₁) : ℤ) ≡ 1 [ZMOD 2 * r₁] ∧ (u * r₂ - v * (2 * r₁) : ℤ) ≡ -1 [ZMOD r₂] := by
  have key {z a u : ℕ} (h : inverse (z % a) a = some u) : (u * z : ℤ) ≡ 1 [ZMOD a] := by
    obtain ⟨_, _, _, e⟩ := inverse_eq_some.1 h
    rw [Nat.mod_mul_mod, mul_comm, ← Nat.mod_eq_of_lt (show 1 < a by omega)] at e
    exact_mod_cast Int.natCast_modEq_iff.2 e
  exact ⟨by simpa using (key hu).sub (Int.modEq_zero_iff_dvd.2 (dvd_mul_left _ (v : ℤ))),
    by simpa using (Int.modEq_zero_iff_dvd.2 (dvd_mul_left _ (u : ℤ))).sub (key hv)⟩

/-- B.9, step 4: the form of all candidates. -/
abbrev Fits (r₁ r₂ Y : ℕ) : Prop := Odd Y ∧ r₁ ∣ Y - 1 ∧ r₂ ∣ Y + 1

private theorem fits_of {r₁ r₂ Y : ℕ} {R : ℤ} (hR : R ≡ 1 [ZMOD 2 * r₁] ∧ R ≡ -1 [ZMOD r₂])
    (h : Y ≡ R [ZMOD 2 * r₁ * r₂]) : Fits r₁ r₂ Y := by
  have h1 := ((h.of_mul_right _).trans hR.1).symm.dvd
  have h2 := ((h.of_mul_left _).trans hR.2).symm.dvd
  have odd : Y % 2 = 1 := by have := (dvd_mul_right ..).trans h1; omega
  refine ⟨Nat.odd_iff.2 odd, Int.natCast_dvd_natCast.1 ?_, Int.natCast_dvd_natCast.1 (by simpa using h2)⟩
  rw [Nat.cast_sub (by omega)]; exact (dvd_mul_left ..).trans h1

private theorem of_fits {r₁ r₂ Y : ℕ} {R : ℤ} (hR : R ≡ 1 [ZMOD 2 * r₁] ∧ R ≡ -1 [ZMOD r₂]) (odd : Odd r₁)
    (co : (2 * r₁).gcd r₂ = 1) (h : Fits r₁ r₂ Y) : Y ≡ R [ZMOD 2 * r₁ * r₂] := by
  obtain ⟨h0, h1, h2⟩ := h
  have := Nat.odd_iff.1 h0
  have h1 := Int.natCast_dvd_natCast.2 (odd.coprime_two_left.mul_dvd_of_dvd_of_dvd (by omega) h1)
  rw [Nat.cast_sub (by omega)] at h1
  refine (Int.modEq_and_modEq_iff_modEq_mul (by simpa [Int.natAbs_mul] using co)).1
    ⟨(Int.modEq_iff_dvd.2 (by exact_mod_cast h1)).symm.trans hR.1.symm,
     (Int.modEq_iff_dvd.2 (by simpa using Int.natCast_dvd_natCast.2 h2)).symm.trans hR.2.symm⟩

private theorem step4_modEq (R : ℤ) (X m : ℕ) [NeZero m] : (X + ((R - X) mod m).val : ℕ) ≡ R [ZMOD m] := by
  push_cast; rw [coe_mod]; simpa using (Int.mod_modEq (R - X) m).add_left X

/-- B.9, step 4: the comment. -/
theorem step4 {r₁ r₂ : Positive} {R : ℤ} (hR : R ≡ 1 [ZMOD 2 * r₁] ∧ R ≡ -1 [ZMOD r₂]) (odd : Odd r₁.val)
    (co : (2 * r₁.val).gcd r₂ = 1) (X : ℕ) :
    IsLeast {Y | X ≤ Y ∧ Fits r₁ r₂ Y} (X + ((R - X) mod (2 * r₁ * r₂)).val) := by
  have h := step4_modEq R X (2 * r₁ * r₂)
  refine ⟨⟨by omega, fits_of hR (by exact_mod_cast h)⟩, fun Y ⟨hX, hY⟩ => le_of_not_gt fun lt => ?_⟩
  have := (Nat.modEq_iff_dvd' lt.le).1 (Int.natCast_modEq_iff.1
    (Int.ModEq.trans (by exact_mod_cast of_fits hR odd co hY) h.symm))
  have := Nat.le_of_dvd (by omega) this
  have := ((R - X) mod (2 * r₁ * r₂)).isLt
  omega

/-- B.9, step 4.1: exactly one of the four values has the residue. -/
theorem step4_1 {r₁ r₂ Y c : ℕ} (h₁ : Odd r₁) (h₂ : Odd r₂) (hY : Odd Y) (hc : c ∈ [1, 3, 5, 7]) :
    ∃! Y' ∈ [Y, Y + 2 * r₁ * r₂, Y + 4 * r₁ * r₂, Y + 6 * r₁ * r₂], Y' % 8 = c := by
  have := Nat.odd_iff.1 (h₁.mul h₂)
  have := Nat.odd_iff.1 hY
  simp only [mul_assoc, List.mem_cons, List.not_mem_nil, or_false] at *
  generalize r₁ * r₂ = m at *
  refine existsUnique_of_exists_of_unique ?_ (by omega)
  simp only [or_and_right, exists_or, exists_eq_left]
  rcases show m % 4 = 1 ∨ m % 4 = 3 by omega with _ | _ <;>
    rcases show Y % 8 = 1 ∨ Y % 8 = 3 ∨ Y % 8 = 5 ∨ Y % 8 = 7 by omega with _ | _ | _ | _ <;> omega

/-- B.9, step 10. -/
abbrev step (r₁ r₂ : ℕ) (c : Residue) : ℕ := if c.isSome then 8 * r₁ * r₂ else 2 * r₁ * r₂

/-- B.9, steps 6 to 11: the first candidate that is accepted is returned, if it is in range and among the first
`20 (nlen/2)`. -/
theorem scan_success {r₁ r₂ Y i p : ℕ} (hi : i < 20 * (nlen / 2)) :
    scan test r₁ r₂ nlen e c Y i = some (.success p) ↔ ∃ k, i + k < 20 * (nlen / 2) ∧ p = Y + k * step r₁ r₂ c ∧
      p < 2 ^ (nlen / 2) ∧ Accepts (test (i + k)) e p ∧
      ∀ j < k, Rejects (test (i + j)) e (Y + j * step r₁ r₂ c) := by
  induction h : 20 * (nlen / 2) - i generalizing Y i with
  | zero => omega
  | succ n ih =>
    rw [scan, exists_succ, ← apply_ite (Y + ·), ← step]
    simp only [Nat.forall_lt_succ_left, add_one_mul]
    generalize step r₁ r₂ c = s at *
    split
    · simp; grind
    rw [check']
    split
    · simp; grind
    · rw [ih (by omega) (by omega), ← exists_and_left]
      exact or_congr (by simp; grind) (exists_congr fun k => by simp [add_assoc, add_comm s, add_comm 1]; tauto)

/-- B.9, step 9: FAILURE follows `20 (nlen/2)` rejected candidates. -/
theorem scan_failure {r₁ r₂ Y i : ℕ} (hi : i < 20 * (nlen / 2)) :
    scan test r₁ r₂ nlen e c Y i = some .failure ↔ ∀ j, i + j < 20 * (nlen / 2) →
      Y + j * step r₁ r₂ c < 2 ^ (nlen / 2) ∧ Rejects (test (i + j)) e (Y + j * step r₁ r₂ c) := by
  induction h : 20 * (nlen / 2) - i generalizing Y i with
  | zero => omega
  | succ n ih =>
    rw [scan, ← Nat.and_forall_add_one, ← apply_ite (Y + ·), ← step]
    simp only [add_one_mul]
    generalize step r₁ r₂ c = s at *
    split
    · simp; grind
    rw [check']
    split
    · simp; grind
    · rw [ih (by omega) (by omega)]; simp [add_assoc, add_comm s, add_comm 1]; grind

variable {r₁ r₂ : Positive} {R : ℤ} {starts : Starts nlen}

/-- How the search ends: with the scan from a value `Y` of step 4.1, or for want of such a value. -/
private def Outcome (r₁ r₂ : Positive) (e : ℕ) (c : Residue) (R : ℤ) (starts : Starts nlen)
    (result : Option (ℕ × ℕ)) : Prop :=
  ∃ j, ∃ Y : ℕ, (starts j).X ≤ Y ∧ Y ≡ R [ZMOD 2 * r₁ * r₂] ∧
    ((∀ c' ∈ c, Y % 8 = c') ∧ (result = none ∧ scan (starts j).test r₁ r₂ nlen e c Y 0 = some .failure ∨
      ∃ p, result = some (p, (starts j).X.val) ∧ scan (starts j).test r₁ r₂ nlen e c Y 0 = some (.success p)) ∨
    result = none ∧ ∃ c' ∈ c, ∀ Y' ∈ [Y, Y + 2 * r₁ * r₂, Y + 4 * r₁ * r₂, Y + 6 * r₁ * r₂], Y' % 8 ≠ c')

private theorem search_some {j result} (h : search r₁ r₂ nlen e c R starts j = some result) :
    Outcome r₁ r₂ e c R starts result := by
  refine search.partial_correctness r₁ r₂ nlen e c R starts
    (fun _ result => Outcome r₁ r₂ e c R starts result) ?_ j result h
  intro next ih j result h
  have hY := step4_modEq R (starts j).X (2 * r₁ * r₂)
  dsimp only at h
  generalize hY' : (starts j).X.val + _ = Y₀ at h hY
  push_cast at hY
  split at h
  next Y found =>
    have ⟨h1, h2, h3⟩ : (starts j).X ≤ Y ∧ Y ≡ R [ZMOD 2 * r₁ * r₂] ∧ ∀ c' ∈ c, Y % 8 = c' := by
      split at found
      · cases found; exact ⟨by omega, hY, nofun⟩
      · have mem := List.mem_of_find?_eq_some found
        obtain ⟨k, rfl⟩ : ∃ k, Y = Y₀ + 2 * r₁ * r₂ * k := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
          rcases mem with rfl | rfl | rfl | rfl
          exacts [⟨0, rfl⟩, ⟨1, by ring⟩, ⟨2, by ring⟩, ⟨3, by ring⟩]
        exact ⟨by omega, by push_cast; simpa using hY.add (Int.modEq_zero_iff_dvd.2 (dvd_mul_right _ (k : ℤ))),
          by simpa using List.find?_some found⟩
    obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
    cases s
    · exact ih _ _ h
    · cases h; exact ⟨j, Y, h1, h2, .inl ⟨h3, .inl ⟨rfl, hs⟩⟩⟩
    · cases h; exact ⟨j, Y, h1, h2, .inl ⟨h3, .inr ⟨_, rfl, hs⟩⟩⟩
  next missing =>
    cases h
    refine ⟨j, Y₀, by omega, hY, .inr ⟨rfl, ?_⟩⟩
    split at missing
    · exact (missing _ rfl).elim
    · exact ⟨_, rfl, fun Y hY => of_decide_eq_false (Bool.eq_false_iff.2
        (List.find?_eq_none.1 (Option.eq_none_iff_forall_ne_some.2 missing) Y hY))⟩

private theorem outcome {result} (h : probablePrimeFactor r₁ r₂ nlen e c starts = some result) :
    result = none ∧ ((2 * r₁.val).gcd r₂ ≠ 1 ∨ r₂.val = 1) ∨
    ∃ R, (R ≡ 1 [ZMOD 2 * r₁] ∧ R ≡ -1 [ZMOD r₂]) ∧ Outcome r₁ r₂ e c R starts result := by
  unfold probablePrimeFactor at h
  split at h
  · cases h; exact .inl ⟨rfl, .inl ‹_›⟩
  dsimp only at h
  split at h
  next u v huv => exact .inr ⟨_, crt (Prod.mk.inj huv).1 (Prod.mk.inj huv).2, search_some h⟩
  next missing =>
    cases h
    refine .inl ⟨rfl, .inr (by_contra fun h => ?_)⟩
    obtain ⟨⟨u, hu⟩, v, hv⟩ := inverses r₁.2 (show 1 < r₂.val by have := r₂.2; omega) (by omega)
    exact missing u v (Prod.ext hu hv)

private theorem positive (starts : Starts nlen) : 0 < 20 * (nlen / 2) := by
  obtain ⟨X, h1, h2⟩ := (starts 0).X
  by_contra h
  rw [show nlen / 2 = 0 by omega] at h2; omega

/-- B.9: what SUCCESS implies. -/
theorem success {Y X : ℕ} (h : probablePrimeFactor r₁ r₂ nlen e c starts = some (some (Y, X))) :
    InRange (nlen / 2) Y ∧ Fits r₁ r₂ Y ∧ (∀ c' ∈ c, Y % 8 = c') ∧ X ≤ Y ∧
      ∃ j i, X = (starts j).X ∧ Accepts ((starts j).test i) e Y := by
  obtain ⟨⟨⟩, -⟩ | ⟨R, hR, j, Y₀, hX, hY, ⟨hc, ⟨⟨⟩, -⟩ | ⟨p, ⟨⟩, hs⟩⟩ | ⟨⟨⟩, -⟩⟩ := outcome h
  obtain ⟨k, -, rfl, lt, accepts, -⟩ := (scan_success (positive starts)).1 hs
  have := (starts j).X.2.1
  refine ⟨⟨by omega, by omega⟩, fits_of hR ?_, fun c' hc' => ?_, by omega, j, _, rfl, accepts⟩
  · refine (Int.modEq_iff_dvd.2 ?_).symm.trans hY
    unfold step; split <;> push_cast
    exacts [⟨k * 4, by ring⟩, ⟨k, by ring⟩]
  · rw [← hc c' hc', step, if_yes (Option.isSome_of_mem hc'), mul_assoc, mul_left_comm, Nat.add_mul_mod_self_left]

/-- B.9: for odd `r₁` and `r₂ > 1`, FAILURE comes from step 1 or step 9 only. -/
theorem failure (h₁ : Odd r₁.val) (h₂ : Odd r₂.val) (one : 1 < r₂.val)
    (h : probablePrimeFactor r₁ r₂ nlen e c starts = some none) :
    (2 * r₁.val).gcd r₂ ≠ 1 ∨
      ∃ j Y, Fits r₁ r₂ Y ∧ ∀ i < 20 * (nlen / 2), Rejects ((starts j).test i) e (Y + i * step r₁ r₂ c) := by
  obtain ⟨-, h | h⟩ | ⟨R, hR, j, Y, -, hY, ⟨-, ⟨-, h⟩ | ⟨p, ⟨⟩, -⟩⟩ | ⟨-, c, -, h⟩⟩ := outcome h
  · exact .inl h
  · omega
  · exact .inr ⟨j, Y, fits_of hR hY, fun i hi => by simpa using ((scan_failure (positive starts)).1 h i (by omega)).2⟩
  · obtain ⟨Y', hY', -⟩ := step4_1 h₁ h₂ (fits_of hR hY).1 c.2
    exact (h Y' hY'.1 hY'.2).elim

end probablePrimeFactor

/-! ## A.1.3 -/

/-- A.1.3, steps 4.3 and 5.3: the least number from `p` on that is odd and has the residue. -/
theorem adjust_isLeast (a : Residue) (p : ℕ) : IsLeast {x | p ≤ x ∧ Odd x ∧ ∀ c ∈ a, x % 8 = c} (adjust a p) := by
  simp only [IsLeast, lowerBounds, Nat.odd_iff, Set.mem_ofPred]
  rcases a with _ | ⟨c, hc⟩ <;> simp [adjust] at * <;> grind

/-- A.1.3, steps 4.3 and 5.3: a `k`-bit number stays below `2^k`, or becomes `2^k + a` with `a ≠ 7`. -/
theorem adjust_bound (a : Residue) {k p : ℕ} (hk : 3 ≤ k) (h : p < 2 ^ k) :
    adjust a p < 2 ^ k ∨ ∃ c ∈ a, c.val ≠ 7 ∧ adjust a p = 2 ^ k + c := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add] at *
  rcases a with _ | ⟨c, hc⟩ <;> simp [adjust] at * <;> grind

/-- A.1.3, steps 4.3 and 5.3: the second case occurs. -/
theorem adjust_leaves {c k : ℕ} (hc : c ∈ [1, 3, 5, 7]) (h7 : c ≠ 7) (hk : 3 ≤ k) :
    adjust (some ⟨c, hc⟩) (2 ^ k - 1) = 2 ^ k + c := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have := Nat.two_pow_pos m
  simp only [adjust, pow_add, val_mod]
  simp at hc
  generalize 2 ^ m = M at *
  omega

variable {test : ℕ → Test} {nlen e : ℕ}

/-- A.1.3, steps 4.2, 4.3, 5.2 and 5.3: the candidate from the `j`-th string. -/
abbrev candidate (a : Residue) (DRBG : Candidates nlen) (j : ℕ) : ℕ := adjust a (bitStringToInteger (DRBG j).string)

/-- A.1.3: `p` is the first accepted number among those of `x 0, x 1, …` that are `Tested`, and fewer than `limit`
are tested before it. `test n` serves `x n`. -/
def First (test : ℕ → Test) (e : ℕ) (x : ℕ → ℕ) (Tested : ℕ → Prop) [DecidablePred Tested] (limit p : ℕ) : Prop :=
  ∃ n, p = x n ∧ Tested p ∧ Accepts (test n) e p ∧ (∀ m < n, Tested (x m) → Rejects (test m) e (x m)) ∧
    Nat.count (fun m => Tested (x m)) n < limit

/-- A loop of the form of steps 4.2 to 4.7 and 5.2 to 5.8. -/
private def loop (test : ℕ → Test) (e : ℕ) (x : ℕ → ℕ) (Tested : ℕ → Prop) [DecidablePred Tested] (limit : ℕ)
    (next : ℕ → ℕ → IfEnds (Option ℕ)) (i j : ℕ) : IfEnds (Option ℕ) :=
  if ¬Tested (x j) then next i (j + 1) else
    (if (x j - 1).gcd e = 1 then test j (x j) else pure false) >>= fun b =>
      if b = true then pure (some (x j)) else if i + 1 ≥ limit then pure none else next (i + 1) (j + 1)

section
variable {x : ℕ → ℕ} {Tested : ℕ → Prop} [DecidablePred Tested] {limit : ℕ} {next : ℕ → ℕ → IfEnds (Option ℕ)}

private theorem loop_sound
    (ih : ∀ i j r, next i j = some r → ∀ p ∈ r, i < limit →
      First (fun m => test (j + m)) e (fun m => x (j + m)) Tested (limit - i) p) :
    ∀ i j r, loop test e x Tested limit next i j = some r →
      ∀ p ∈ r, i < limit → First (fun m => test (j + m)) e (fun m => x (j + m)) Tested (limit - i) p := by
  rintro i j _ h p rfl hi
  have step {i'} (h : next i' (j + 1) = some (some p)) (hi' : i' < limit)
      (h0 : Tested (x j) → Rejects (test j) e (x j)) (e' : i' = i + if Tested (x j) then 1 else 0) :
      First (fun m => test (j + m)) e (fun m => x (j + m)) Tested (limit - i) p := by
    obtain ⟨n, h1, h2, h3, h4, h5⟩ := ih _ _ _ h p rfl hi'
    simp only [add_assoc, add_comm 1] at h1 h3 h4 h5
    exact ⟨n + 1, h1, h2, h3, Nat.forall_lt_succ_left.2 ⟨h0, h4⟩, by rw [Nat.count_succ']; simp only [add_zero]; omega⟩
  unfold loop at h
  split at h
  next h0 => exact step h hi (absurd · h0) (by simp [h0])
  next h0 =>
    obtain ⟨ha, ⟨⟩⟩ | ⟨hr, h⟩ := check.1 h
    · exact ⟨0, rfl, not_not.1 h0, ha, nofun, by simp; omega⟩
    · split at h
      · cases h
      · exact step h (by omega) (fun _ => hr) (by simp [not_not.1 h0])

private theorem loop_complete (fix : ∀ i j, next i j = loop test e x Tested limit next i j) {i j p : ℕ}
    (h : First (fun m => test (j + m)) e (fun m => x (j + m)) Tested (limit - i) p) : next i j = some (some p) := by
  obtain ⟨n, h1, h2, h3, h4, h5⟩ := h
  dsimp only at h1 h3 h4 h5
  induction n generalizing i j with
  | zero => obtain rfl : p = x j := h1; rw [fix, loop, if_no (not_not.2 h2)]; exact check.2 (.inl ⟨h3, rfl⟩)
  | succ n ih =>
    rw [Nat.forall_lt_succ_left] at h4
    simp only [Nat.count_succ', add_zero] at h4 h5
    have ih {i} := @ih i (j + 1)
    simp only [add_assoc, add_comm 1] at ih
    rw [fix, loop]
    split
    · exact ih h1 h3 h4.2 (by omega)
    next h0 =>
      rw [if_yes (not_not.1 h0)] at h5
      exact check.2 (.inr ⟨h4.1 (not_not.1 h0), (if_no (by omega) ..).trans
        (ih h1 h3 h4.2 (by omega))⟩)

end

/-- A.1.3, step 4. -/
theorem probableP_eq_some {a : Residue} {DRBG : Candidates nlen} {p : ℕ} (h : 0 < nlen) :
    probableP nlen e a DRBG 0 0 = some (some p) ↔
      First (DRBG · |>.test) e (candidate a DRBG) (floorRoot (nlen / 2) < ·) (5 * nlen) p := by
  refine ⟨fun e => ?_, fun e => loop_complete (limit := 5 * nlen) (fun i j => ?_) (by simpa using e)⟩
  · simpa using probableP.partial_correctness nlen _ a DRBG _
      (fun next ih i j r h => loop_sound (test := (DRBG · |>.test)) (x := candidate a DRBG)
        (Tested := (floorRoot (nlen / 2) < ·))
        (limit := 5 * nlen) ih i j r (by simpa only [loop, not_lt] using h)) 0 0 _ e p rfl (by omega)
  · rw [probableP]; simp only [loop, not_lt]

/-- A.1.3, step 5. -/
theorem probableQ_eq_some {b : Residue} {DRBG : Candidates nlen} {p q : ℕ} (h : 0 < nlen) :
    probableQ nlen e b p DRBG 0 0 = some (some q) ↔
      First (DRBG · |>.test) e (candidate b DRBG) (fun q => floorRoot (nlen / 2) < q ∧ ¬close nlen p q)
        (10 * nlen) q := by
  have merge (q : ℕ) (x y : IfEnds (Option ℕ)) :
      (if q ≤ floorRoot (nlen / 2) then x else if close nlen p q then x else y) =
      if ¬(floorRoot (nlen / 2) < q ∧ ¬close nlen p q) then x else y := by grind
  refine ⟨fun e => ?_, fun e => loop_complete (limit := 10 * nlen)
    (Tested := fun q => floorRoot (nlen / 2) < q ∧ ¬close nlen p q) (fun i j => ?_) (by simpa using e)⟩
  · simpa using probableQ.partial_correctness nlen _ b p DRBG _
      (fun next ih i j r h => loop_sound (test := (DRBG · |>.test)) (x := candidate b DRBG)
        (Tested := fun q => floorRoot (nlen / 2) < q ∧ ¬close nlen p q)
        (limit := 10 * nlen) ih i j r ((merge ..).symm.trans h)) 0 0 _ e q rfl (by omega)
  · rw [probableQ]; exact merge ..

/-- A.1.3: each candidate is odd, has the residue, and is less than `2^(nlen/2)` or equal to `2^(nlen/2) + a`. -/
theorem candidate_spec (a : Residue) (DRBG : Candidates nlen) (j : ℕ) (h : 6 ≤ nlen) :
    Odd (candidate a DRBG j) ∧ (∀ c ∈ a, candidate a DRBG j % 8 = c) ∧
      (candidate a DRBG j < 2 ^ (nlen / 2) ∨ ∃ c ∈ a, c.val ≠ 7 ∧ candidate a DRBG j = 2 ^ (nlen / 2) + c) :=
  ⟨(adjust_isLeast ..).1.2.1, (adjust_isLeast ..).1.2.2,
    adjust_bound a (by omega) (by simpa using bitStringToInteger_lt (DRBG j).string)⟩

/-- A.1.3, step 4, does not ensure 2 (b) of A.1.1. For `nlen = 2220` and `a = 3`, a string of ones gives
`w = 2^1110 + 3`, which passes the rounds of B.3.1 with the bases 2 to 6. -/
theorem probableP_leaves_range {test : Test} :
    let w := 2 ^ 1110 + 3
    (test w = some true →
      probableP 2220 65537 (some ⟨3, by decide⟩) (fun _ => ⟨.replicate _ 1, test⟩) 0 0 = some (some w)) ∧
    ¬InRange 1110 w ∧ w - 1 = 2 ^ 1 * (2 ^ 1109 + 1) ∧
    ∀ b ∈ [2, 3, 4, 5, 6], MillerRabin.round w 1 (2 ^ 1109 + 1) b := by
  refine ⟨fun h => (probableP_eq_some (by omega)).2 ⟨0, by dsimp only [candidate]; decide +kernel,
    floorRoot_lt_iff.2 ?_, ⟨?_, h⟩, nofun, by simp⟩,
    fun h => absurd h.2 ?_, ?_, ?_⟩
  all_goals decide +kernel

/-! ## A.1.6 -/

/-- A.1.6, steps 4.2 and 5.2. -/
theorem firstPrime_eq_some {X p : Positive} {i : ℕ} : firstPrime test X i = some p ↔
    ∃ n, p.val = X + 2 * n ∧ test (i + n) p = some true ∧ ∀ m < n, test (i + m) (X + 2 * m) = some false := by
  constructor
  · refine firstPrime.partial_correctness test (fun X i p =>
      ∃ n, p.val = X + 2 * n ∧ test (i + n) p = some true ∧ ∀ m < n, test (i + m) (X + 2 * m) = some false) ?_ X i p
    intro next ih X i p h
    obtain ⟨_ | _, hb, h⟩ := Option.bind_eq_some_iff.1 h
    · obtain ⟨n, h1, h2, h3⟩ := ih _ _ _ h
      exact ⟨n + 1, by rw [h1]; ring, by rw [← h2]; ring_nf,
        Nat.forall_lt_succ_left.2 ⟨hb, fun m hm => by rw [← h3 m hm]; ring_nf⟩⟩
    · cases h; exact ⟨0, rfl, hb, nofun⟩
  · rintro ⟨n, h1, h2, h3⟩
    induction n generalizing X i with
    | zero => cases Subtype.ext h1; rw [firstPrime, show test i _ = _ from h2]; rfl
    | succ n ih =>
      rw [firstPrime, show test i X = _ from h3 0 (by omega)]
      exact ih (by rw [h1]; ring) (by rw [← h2]; ring_nf) fun m hm => by rw [← h3 (m + 1) (by omega)]; ring_nf

/-- A.1.6, steps 4.2 and 5.2: the probable prime is odd and at least as long as the start. -/
theorem firstPrime_length {bitlen : ℕ} {S : Search bitlen} {p : Positive} (h : S.prime = some p) :
    Odd p.val ∧ bitlen ≤ len p := by
  obtain ⟨⟨⟨X, pos⟩, odd, rfl⟩, test⟩ := S
  obtain ⟨n, h, -⟩ := firstPrime_eq_some.1 h
  dsimp only at h odd
  refine ⟨Nat.odd_iff.2 (by omega), ?_⟩
  simp only [len, if_no pos.ne', if_no p.2.ne', Nat.log2_eq_log_two]
  exact Nat.succ_le_succ (Nat.log_mono_right (by omega))

/-- A.1.6, steps 4.2 and 5.2: it can be longer, since the search can pass `2^bitlen`. The start
`2^141 - 1`, a multiple of 7, is an example. -/
theorem firstPrime_longer {bitlen : ℕ} {S : Search bitlen} {p : Positive} (hX : S.X.val.val = 2 ^ bitlen - 1)
    (no : S.test 0 S.X = some false) (h : S.prime = some p) : bitlen < len p := by
  obtain ⟨_ | n, h1, h2, -⟩ := firstPrime_eq_some.1 h
  · cases Subtype.ext h1; simp [no] at h2
  · exact (Nat.pow_lt_pow_iff_right one_lt_two).1 ((show _ ≤ p.val by omega).trans_lt (lt_two_pow_len p))

/-- A.1.6, steps 5 and 6. -/
theorem probableWithProbable.q_success {b : Residue} {bitlen₃ bitlen₄ p Xp j q : ℕ}
    {Xq₁ : ℕ → Search bitlen₃} {Xq₂ : ℕ → Search bitlen₄} {starts : ℕ → Starts nlen}
    (h : probableWithProbable.q nlen e b p Xp Xq₁ Xq₂ starts j = some (some q)) :
    ∃ j q₁ q₂ Xq, (Xq₁ j).prime = some q₁ ∧ (Xq₂ j).prime = some q₂ ∧
      probablePrimeFactor q₁ q₂ nlen e b (starts j) = some (some (q, Xq)) ∧
      ¬close nlen Xp Xq ∧ ¬close nlen p q := by
  refine probableWithProbable.q.partial_correctness nlen e b p Xp Xq₁ Xq₂ starts (fun _ r => ∀ q ∈ r,
    ∃ j q₁ q₂ Xq, (Xq₁ j).prime = some q₁ ∧ (Xq₂ j).prime = some q₂ ∧
      probablePrimeFactor q₁ q₂ nlen e b (starts j) = some (some (q, Xq)) ∧
      ¬close nlen Xp Xq ∧ ¬close nlen p q) ?_ j _ h q rfl
  rintro next ih j _ h q rfl
  obtain ⟨q₁, h₁, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨q₂, h₂, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_ | ⟨q, Xq⟩, h₃, h⟩ := Option.bind_eq_some_iff.1 h
  · cases h
  dsimp only at h
  split at h
  · exact ih _ _ h _ rfl
  next far => cases h; exact ⟨j, q₁, q₂, Xq, h₁, h₂, h₃, not_or.1 far⟩

end Standards.Fips186
