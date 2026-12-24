import EKEX.Quantum.Prefix
import EKEX.Quantum.FilterCircuit
import EKEX.Quantum.SeekCircuit
import EKEX.Cost.Sizes

/-! # Testing for a zero amplitude, and searching for one

Both routines are given a coin, that is, a circuit with one bit of output. Its amplitude is the square root of the probability of `true`.
They tell an amplitude that is zero, or nearly, from one that is at least `a`. -/

noncomputable section
namespace EKEX
open Complexity Shared.Quantum
open Real (sin cos exp)
set_option exponentiation.threshold 3000
variable {G : GateSet} {α β : Type} [Bits α] [Bits β] {T : ℝ}

/-- The circuit behind a coin. -/
theorem Quantum.coin {K : LongHash → α → Law Bool} (h : Quantum G K T) (small : T ≤ 2 ^ 400) : letI := longModel G
    ∃ (R : LongHash → Raw α → Law Bool) (g q : ℝ), Gives g q R ∧ g + 2 ^ 10 * q ≤ T + 2 ^ 13 ∧ ∀ H x a, 1 / 2 ^ 400 ≤ a →
      ((K H x).mass true ≤ (a / 2 ^ 30) ^ 2 → (R H (bits x)).mass true ≤ (a / 2 ^ 29) ^ 2) ∧
      (a ^ 2 ≤ (K H x).mass true → (0.999999 * a) ^ 2 ≤ (R H (bits x)).mass true) := by
  letI := longModel G
  obtain ⟨g, q, h, size⟩ := h
  obtain ⟨g0, q0⟩ := h.nonneg
  obtain ⟨R, h, close⟩ := h.decode (by rw [len_bool]; omega)
  refine ⟨R, _, _, h, by linarith, fun H x a ha => ?_⟩
  obtain ⟨lower, upper⟩ := abs_le.1 (show |(R H (bits x)).mass true - (K H x).mass true| ≤ _ from close H x (· = true))
  have : g ^ 2 ≤ (2 ^ 400) ^ 2 := pow_le_pow_left₀ g0 (by linarith) 2
  have := pow_le_pow_left₀ (by positivity) ha 2
  constructor <;> intro _ <;> linarith

/-- A circuit that takes the second part of its input from a control register. -/
theorem gives_controlled [Model] {C O : Type} [Register C] [Register O] {R : Oracle → Raw (α × β) → Law O} {g q : ℝ} {s : ℕ} {f : C → β}
    (h : Gives g q R) (hf : HasCirc f s) :
    ∃ R' : Oracle → Raw α × C → Law O, Gives (8 * s + 2 ^ 9 * len β + g) q R' ∧ ∀ H x c, R' H (bits x, c) = R H (bits (x, f c)) := by
  have write : HasCirc (fun y : Raw α × C => (bits (f y.2) : Raw β)) s := hasCirc_bits.2 (hf.comp_proj IsProj.id.snd)
  have join : IsWiring (α := Raw α × Raw β) (β := Raw (α × β)) (Equiv.sumArrowEquivProdArrow (Idx α) (Idx β) F2).symm :=
    (IsWiring.cut (ι := Idx α) (κ := Idx β) (α := F2)).symm
  have aside := (IsWiring.assoc (α := Raw α) (β := C) (γ := Raw β)).trans ((IsWiring.refl.prod .comm).trans IsWiring.assoc.symm)
  have run := h.ignore (Y := (Raw α × C) × Raw β) (T := C) (aside.trans (join.prod .refl))
  have both := (Gives.of_circuit write).bind run
  refine ⟨_, both.mono ?_ (zero_add q).le, fun H x c =>
    (Law.pure_bind _ _).trans (congrArg (R H) (funext (by rintro (_ | _) <;> rfl)))⟩
  simp [Complexity.len_fun, len_F2, card_idx]

/-- **Chebyshev filter.** Accepts a coin that almost never shows `true`, and rejects one with amplitude at least `a`. -/
theorem Quantum.filter {K : LongHash → α → Law Bool} {a A : ℝ} (h : Quantum G K T) (large : 2 ^ 60 ≤ T) (small : T ≤ 2 ^ 400)
    (ha : 1 / 2 ^ 400 ≤ a) (ha' : a ≤ 1) (hA : 1 ≤ A) (hA' : A ≤ 100) :
    ∃ K' : LongHash → α → Law Bool, Quantum G K' ((1.01 * A / a + 4) * T) ∧ ∀ H x,
      ((K H x).mass true ≤ (a / 2 ^ 30) ^ 2 → 1 - 1 / 2 ^ 40 ≤ (K' H x).mass true) ∧
      (a ^ 2 ≤ (K H x).mass true → (K' H x).mass true ≤ 4 * exp (-2 * A)) := by
  letI := longModel G
  obtain ⟨R, g, q, h, size, near⟩ := h.coin small
  obtain ⟨g0, q0⟩ := h.nonneg
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have Z0 : 0 ≤ A / a := div_nonneg (by linarith) a0.le
  obtain ⟨n, enough, few⟩ : ∃ n : ℕ, 0.501 * (A / a) ≤ n ∧ n ≤ 0.501 * (A / a) + 1 := ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by linarith)).le⟩
  have n0 := Nat.cast_nonneg (α := ℝ) n
  have cancel := div_mul_cancel₀ A a0.ne'
  obtain ⟨R', h, filters⟩ := gives_filter h (a := 0.999999 * a) (by linarith) (by linarith) n
  refine ⟨_, ⟨_, _, h.draws, ?_⟩, fun H x => ?_⟩
  · rw [len_bool, mul_div_assoc]; push_cast
    linarith [mul_le_mul_of_nonneg_left (by linarith : 2 * (g + q) + 2 ^ 31 ≤ 2.001 * T) n0,
      mul_le_mul_of_nonneg_right few (by linarith : 0 ≤ T), mul_nonneg Z0 (by linarith : 0 ≤ T)]
  obtain ⟨θ, angle⟩ : ∃ θ, (R H (bits x)).mass true = sin θ ^ 2 := exists_angle _ _
  obtain ⟨amplitude, accepts, lowest, far⟩ := filters H _ θ angle
  obtain ⟨rare, common⟩ := near H x a ha
  rw [angle] at rare common
  rw [accepts]
  refine ⟨fun zero => ?_, fun nonzero => ?_⟩
  · have : 1 - 1 / 2 ^ 41 ≤ amplitude := lowest _ fun t ht => by
      have ht : (t : ℝ) ≤ n := by exact_mod_cast ht
      have grows : sin (t * θ) ^ 2 ≤ t ^ 2 * sin θ ^ 2 := by simpa using abs_amplified_sub_le t θ 0
      have : (t * a) ^ 2 ≤ 52 ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith [mul_le_mul_of_nonneg_right (ht.trans few) a0.le]) 2
      rw [mul_assoc, Real.cos_two_mul, Real.cos_sq']
      linarith [mul_le_mul_of_nonneg_left (rare zero) (sq_nonneg (t : ℝ))]
    linarith [sq_nonneg (amplitude - 1)]
  · have : |amplitude| ≤ 2 * exp (-A) := (far (common nonzero)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_right enough a0.le])) zero_le_two)
    rw [← sq_abs, show -2 * A = -A + -A by ring, Real.exp_add]
    linarith [pow_le_pow_left₀ (abs_nonneg _) this 2]

/-- **Search for a zero amplitude.** Among `m` coins, finds the one that almost never shows `true`. -/
theorem Quantum.seek {m : ℕ} {K : LongHash → α × Fin m → Law Bool} {a : ℝ} (h : Quantum G K T) (large : 2 ^ 60 ≤ T)
    (small : T ≤ 2 ^ 400) (ha : 1 / 2 ^ 400 ≤ a) (ha' : a ≤ 1) (hm : 256 ≤ m) (hm' : m ≤ 2 ^ 14) :
    ∃ K' : LongHash → α → Law (Fin m), Quantum G K' (((2.2 * √m + 6) / a + 4) * T) ∧ ∀ H x l,
      (K H (x, l)).mass true ≤ (a / 2 ^ 30) ^ 2 → (∀ l' ≠ l, a ^ 2 ≤ (K H (x, l')).mass true) →
        0.6 ≤ (K' H x).mass l := by
  letI := longModel G
  obtain ⟨R, g, q, h, size, near⟩ := h.coin small
  obtain ⟨g0, q0⟩ := h.nonneg
  obtain ⟨C, _, e, hot⟩ := exists_oneHot (Option (Fin m))
  rw [Fintype.card_option, Fintype.card_fin] at hot
  have length : len (Fin m) ≤ 15 := (Size.len_fin hm').trans (by decide)
  have name : HasCirc (fun c => (e.symm c).getD ⟨0, by omega⟩) (2 ^ 15 * 2 ^ 15) :=
    (HasCirc.table _).mono (Nat.mul_le_mul (by rw [hot.card]; omega) (by rw [hot.len]; omega))
  obtain ⟨R₁, h, same⟩ := gives_controlled h name
  have length : (len (Fin m) : ℝ) ≤ 15 := by exact_mod_cast length
  have count : (m : ℝ) ≤ 2 ^ 14 := by exact_mod_cast hm'
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have Z0 : 0 ≤ (2.2 * √m + 6) / a := by positivity
  have cancel := div_mul_cancel₀ (2.2 * √m + 6) a0.ne'
  generalize (2.2 * √m + 6) / a = Z at Z0 cancel ⊢
  obtain ⟨r, enough, few⟩ : ∃ r : ℕ, 0.499997 * Z ≤ r ∧ r ≤ 0.499997 * Z + 1 := ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by linarith)).le⟩
  have r0 := Nat.cast_nonneg (α := ℝ) r
  obtain ⟨R', h, finds⟩ := gives_seek (r := r) (a := 0.999999 * a) (h.mono (g' := g + 2 ^ 34) (by push_cast; linarith) le_rfl) hot (e none) hm
    (by linarith) (by linarith) (by linarith [mul_le_mul_of_nonneg_right enough a0.le, Real.sqrt_nonneg m])
  have write : Computes (2 ^ 34) fun c => bits ((e.symm c).getD ⟨0, by omega⟩) :=
    ⟨_, hasCirc_bits.2 name, by simp only [hot.len, Complexity.len_fun, len_F2, card_idx]; push_cast; linarith⟩
  refine ⟨fun H x => (R' H (bits x)).map fun c => (e.symm c).getD ⟨0, by omega⟩,
    ⟨_, _, ⟨_, h.map write, fun _ _ => .of_eq rfl (by positivity)⟩, ?_⟩, fun H x l zero others => ?_⟩
  · linarith [mul_le_mul_of_nonneg_left (by linarith : 2 * (g + 2 ^ 34) + 2 ^ 8 * q + 2 ^ 28 * (m + 1) ≤ 2.00001 * T) r0,
      mul_le_mul_of_nonneg_right few (by linarith : 0 ≤ T), mul_nonneg Z0 (by linarith : 0 ≤ T)]
  have found := finds H (bits x) (e (some l)) (by simp) fun c other real => by
    obtain ⟨_ | l', rfl⟩ := e.surjective c
    · exact (real rfl).elim
    · rw [same H x, e.symm_apply_apply]
      exact (near H (x, l') a ha).2 (others l' fun same => other (same ▸ rfl))
  rw [same H x, e.symm_apply_apply, Option.getD_some] at found
  have rare := (Real.sqrt_le_sqrt ((near H (x, l) a ha).1 zero)).trans_eq (Real.sqrt_sq (by positivity))
  have root : √m ≤ 128 := (Real.sqrt_le_sqrt (by linarith : (m : ℝ) ≤ 128 ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
  have amplitude : 0.776 ≤ √((R' H (bits x)).mass (e (some l))) := by
    linarith [mul_le_mul_of_nonneg_left rare r0, mul_le_mul_of_nonneg_right few a0.le]
  exact le_trans (by norm_num) (((pow_le_pow_left₀ (by norm_num) amplitude 2).trans_eq (Real.sq_sqrt (Law.mass_nonneg _ _))).trans
    ((Law.mass_le_pr _ (by simp)).trans_eq (Law.mass_map _ _ _).symm))

end EKEX
