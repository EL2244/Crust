import Proof.Derive.Mixing

/-! # The inverse on mixed inputs: success, the third slot, and the text with tests for squares -/
namespace HashToGroup.Proof
open NistP Finset
open scoped Classical

variable {C : Curve}

namespace Consts
variable (k : Consts C)

theorem card_sampleMixed (P : C.Point) : #{c | (k.sampleMixed P c).isSome} = #{c | (k.sampleCore P c).isSome} := by
  simp only [sampleMixed, Option.isSome_map]

/-- The number of the 2p coins that succeed. -/
theorem sampleMixed_success {P : C.Point} (h : P ≠ 0) (hB : ¬k.IsP0 P) :
    C.p - 1 + 2 * min (trace C) 0 ≤ #{c | (k.sampleMixed P c).isSome} ∧
      (#{c | (k.sampleMixed P c).isSome} : ℤ) ≤ C.p - 1 + 2 * max (trace C) 1 := by
  rw [card_sampleMixed, k.card_sampleCore h hB]
  exact ⟨k.fibre_mapCore_ge h, k.fibre_mapCore_le_of_not_isP0 h hB⟩

/-- Except at O and P0, one try succeeds with probability within (|τ| + 1/2) / p of 1/2. -/
theorem success_le {P : C.Point} (h0 : P ≠ 0) (hB : ¬k.IsP0 P) :
    |(#{c | (k.sampleMixed P c).isSome} : ℝ) / (2 * C.p) - 1 / 2| ≤ (2 * |(trace C : ℝ)| + 1) / (2 * C.p) := by
  have hp : (0 : ℝ) < C.p := by exact_mod_cast C.p_prime.pos
  obtain ⟨l, u⟩ := k.sampleMixed_success h0 hB
  generalize #{c | (k.sampleMixed P c).isSome} = m at l u
  have e1 : (m : ℝ) / (2 * C.p) - 1 / 2 = (m - C.p) / (2 * C.p) := by field_simp
  have e2 : |(m : ℤ) - C.p| ≤ 2 * |trace C| + 1 := by
    rcases abs_cases (trace C) with e | e <;> rw [abs_le] <;> omega
  rw [e1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * C.p)]
  gcongr
  exact_mod_cast e2

/-! ## The sampler with a third slot -/

/-- Slots 0 and 1 are those of sampleCore; slot 2 serves the preimages of P0 with t = 0 and s not good. -/
noncomputable def sampleCore3 (P : C.Point) (c : Fin 3 × C.F) : Option (C.F × C.F) :=
  if c.1 = 0 then k.sampleCore P (false, c.2)
  else if c.1 = 1 then k.sampleCore P (true, c.2)
  else if k.IsP0 P ∧ ¬k.good c.2 then some (c.2, 0) else none

/-- The same for the mixed map. -/
noncomputable def sampleMixed3 (P : C.Point) (c : Fin 3 × C.F) : Option (C.F × C.F) :=
  (k.sampleCore3 P c).map unmix

theorem sampleCore_ne {P : C.Point} (h : P ≠ 0) (c : Bool × C.F) {s : C.F} (hs : ¬k.good s) :
    k.sampleCore P c ≠ some (s, 0) := by
  intro e
  obtain ⟨e1, e2⟩ := sound_aux k h e
  have hx := ((k.mapCore_t_zero_iff h hs).1 e1).1
  have hq : IsSquare (g C (k.x0 + k.eta * (0 : C.F) ^ 2)) := by simpa using k.isSquare_g_x0
  have hc : c = (false, s) := by
    rw [e2]; simp only [coin, hs, hq, ite_false, not_true, decide_false]
  rw [hc] at e
  simp only [sampleCore, Bool.false_eq_true, ite_false, hx, sub_self, zero_div, ne_eq, not_true,
    and_false, rootPar_zero] at e
  have key : ∀ o : Prop, ∀ [Decidable o], (if o then some ((0 : C.F), s) else none) = some (s, 0) → s = 0 := by
    intro o _ q
    split_ifs at q
    exact (Prod.mk.inj (Option.some.inj q)).2
  refine hs ?_
  rw [key _ e]
  unfold good; simpa using k.isSquare_g_x0

/-- For every finite point, successful coins correspond one to one to preimages. -/
theorem sampleCore3_exact {P : C.Point} (h : P ≠ 0) : ExactOn k.mapCore Set.univ P (k.sampleCore3 P) := by
  have s0 (w) : k.sampleCore3 P (0, w) = k.sampleCore P (false, w) := by simp [sampleCore3]
  have s1 (w) : k.sampleCore3 P (1, w) = k.sampleCore P (true, w) := by simp [sampleCore3]
  have s2 (w) : k.sampleCore3 P (2, w) = if k.IsP0 P ∧ ¬k.good w then some (w, 0) else none := by
    simp only [sampleCore3]
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  have cases3 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  refine ⟨?_, ?_⟩
  · rintro ⟨i, w⟩ a e
    refine ⟨trivial, ?_⟩
    rcases cases3 i with rfl | rfl | rfl
    · exact k.sampleCore_sound h (s0 w ▸ e)
    · exact k.sampleCore_sound h (s1 w ▸ e)
    · rw [s2] at e
      split_ifs at e with q
      cases e
      exact (k.mapCore_t_zero_iff h q.2).2 q.1
  · rintro ⟨s, t⟩ - e
    by_cases hs : ¬k.good s ∧ t = 0
    · obtain ⟨hs, rfl⟩ := hs
      refine ⟨(2, s), (s2 s).trans (ite_eq_left ⟨(k.mapCore_t_zero_iff h hs).1 e, hs⟩), ?_⟩
      rintro ⟨i, w⟩ e'
      rcases cases3 i with rfl | rfl | rfl
      · exact absurd (s0 w ▸ e') (k.sampleCore_ne h _ hs)
      · exact absurd (s1 w ▸ e') (k.sampleCore_ne h _ hs)
      · replace e' := (s2 _).symm.trans e'
        split_ifs at e' with q
        cases e'; rfl
    · have hc := complete_aux k h (fun a b => hs ⟨a, b⟩) e
      have uniq : ∀ c, k.sampleCore P c = some (s, t) → c = coin k s t := fun c hc => (sound_aux k h hc).2
      generalize coin k s t = c at hc uniq
      obtain ⟨side, w⟩ := c
      refine ⟨(if side then 1 else 0, w), ?_, ?_⟩
      · cases side
        · exact (s0 w).trans hc
        · exact (s1 w).trans hc
      · rintro ⟨i, w'⟩ e'
        rcases cases3 i with rfl | rfl | rfl
        · cases uniq _ (s0 w' ▸ e'); rfl
        · cases uniq _ (s1 w' ▸ e'); rfl
        · replace e' := (s2 _).symm.trans e'
          split_ifs at e' with q
          cases e'; exact absurd ⟨q.2, rfl⟩ hs

theorem sampleMixed3_exact {P : C.Point} (h : P ≠ 0) : ExactOn k.mapMixed Set.univ P (k.sampleMixed3 P) := by
  obtain ⟨h1, h2⟩ := k.sampleCore3_exact h
  refine ⟨fun ω a e => ⟨trivial, ?_⟩, fun a _ e => ?_⟩
  · obtain ⟨st, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [mapMixed, mix_unmix]; exact (h1 ω st e1).2
  · obtain ⟨ω, e1, hu⟩ := h2 (mix a) trivial e
    refine ⟨ω, by simp [sampleMixed3, e1, unmix_mix], fun ω' e' => hu ω' ?_⟩
    obtain ⟨st, e2, rfl⟩ := Option.map_eq_some_iff.1 e'
    rw [mix_unmix]; exact e2

/-! ## The sampler with tests for squares, for p = 7 mod 8 -/

/-- One try of the inverse, as in the specification. -/
noncomputable def trySpec (P : C.Point) (c : Bool × C.F) : Option (C.F × C.F) :=
  let x := xOf P
  let y := yOf P
  let z := c.2
  let W := if c.1 then k.eta / (k.x1 - x) else (x - k.x0) / k.eta
  let r := root W
  if r ^ 2 = W ∧ W ≠ 0 then
    let t := if c.1 then (if IsSquare (y * r) then r else -r) else (if odd r ↔ ¬IsSquare y then r else -r)
    if ¬IsSquare (g C (k.x0 - k.eta * z ^ 2)) then some (z, t) else none
  else
    let s := if odd r ↔ c.1 = true then r else -r
    let y0 := if c.1 then y * W * s else y
    if odd z ↔ ¬IsSquare y0 then some (s, z) else none

end Consts

theorem isSquare_root (hp : C.p % 8 = 7) (a : C.F) : IsSquare (root a) :=
  ⟨a ^ ((C.p + 1) / 8), by rw [root, ← pow_add]; congr 1; omega⟩

theorem root_neg (hp : C.p % 8 = 7) (a : C.F) : root (-a) = root a :=
  Even.neg_pow ⟨(C.p + 1) / 8, by omega⟩ a

/-- The principal root of y^2 is y exactly if y is a square. -/
theorem root_sq_eq_iff (hp : C.p % 8 = 7) (y : C.F) : root (y ^ 2) = y ↔ IsSquare y := by
  refine ⟨fun e => e ▸ isSquare_root hp _, fun h => ?_⟩
  rcases root_sq_eq_or y with e | e
  · exact e
  · by_cases h0 : y = 0
    · rw [e, h0, neg_zero]
    · exact absurd h ((isSquare_neg_iff h0).1 (e ▸ isSquare_root hp _))

theorem isSquare_mul_cube {y r : C.F} (hr : r ≠ 0) : IsSquare (y * r ^ 3) ↔ IsSquare (y * r) := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a / r, by field_simp; linear_combination ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a * r, by linear_combination r ^ 2 * ha⟩

namespace Consts
variable (k : Consts C)

theorem trySpec_eq (hp : C.p % 8 = 7) {P : C.Point} (h : P ≠ 0) (c : Bool × C.F) :
    k.trySpec P c = k.sampleCore P c := by
  obtain ⟨side, w⟩ := c
  have hY := yOf_ne_zero h
  cases side with
  | true =>
    obtain ⟨hW, -, -⟩ := other_facts k h
    simp only [trySpec, sampleCore, ite_true, root_sq_iff]
    generalize k.eta / (k.x1 - xOf P) = W at *
    by_cases hs : IsSquare W
    · rw [ite_eq_left ⟨hs, hW⟩, ite_eq_left hs, root_neg hp]
      simp only [root_sq_eq_iff hp, isSquare_mul_cube (root_ne_zero hW)]
      rw [ite_not]; unfold good; congr
    · rw [ite_eq_right (fun q => hs q.1), ite_eq_right hs]
      have h2 : rootPar W True ^ 2 = -W := by simpa [hs] using rootPar_sq (a := W) True
      have hu : (if odd (root W) ↔ True then root W else -root W) = rootPar W True := by
        unfold rootPar; congr
      simp only [root_sq_eq_iff hp, hu]
      generalize rootPar W True = u at *
      have hu0 : u ≠ 0 := by rintro rfl; exact hW (by simpa using h2.symm)
      have e : yOf P * W * u = -(yOf P * u ^ 3) := by linear_combination yOf P * u * h2
      rw [e]
      simp only [isSquare_neg_iff (mul_ne_zero hY (pow_ne_zero 3 hu0)), not_not]
  | false =>
    simp only [trySpec, sampleCore, Bool.false_eq_true, ite_false, root_sq_iff, ne_eq, root_sq_eq_iff hp,
      rootPar, good, ite_not]
    congr

end Consts
end HashToGroup.Proof
