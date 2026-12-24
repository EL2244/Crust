import ProjectedQuotients.KernelChecker
import ProjectedQuotients.SumBounds
/-! Soundness of the checker. -/
open Finset
namespace ProjQuotientTest
open PolyMultLevels (Points force asc ch force_eq asc_eq ch_eq)

lemma dF_eq (N m : ℕ) : dF N m = N.descFactorial m := by
  unfold dF
  split_ifs with h
  · rw [force_eq, asc_eq, ← Nat.add_descFactorial_eq_ascFactorial, Nat.sub_add_cancel h]
  · exact (Nat.descFactorial_eq_zero_iff_lt.2 (by omega)).symm

lemma omega_pow {Q n s c : ℕ} (hc : c ≠ 0) {cap : ℝ} (h : 0 ≤ cap) :
    omega Q n s c cap ^ c = w0 Q n s / cap / Q ^ (s * c) := by
  rw [omega, div_pow, one_div, Real.rpow_inv_natCast_pow (div_nonneg w0_pos'.le h) hc, ← pow_mul]
lemma omega_nn {Q n s c : ℕ} {cap : ℝ} (h : 0 ≤ cap) : 0 ≤ omega Q n s c cap :=
  div_nonneg (Real.rpow_nonneg (div_nonneg w0_pos'.le h) _) (by positivity)

lemma sp1_eq (Q ν : ℕ) (E : ℝ) : sp1 Q ν E = (Q / (Q - 1)) ^ 2 * E * Q ^ (2 * ν) := by unfold sp1; ring
lemma pow_ratio {Q : ℕ} (hQ : 2 ≤ Q) {a b a' b' : ℕ} (h : a + b' ≤ a' + b) :
    (Q : ℝ) ^ a / Q ^ b ≤ Q ^ a' / Q ^ b' := by
  have : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, ← pow_add]
  exact pow_le_pow_right₀ (by linarith) h
lemma sp1_mono {Q s ν ν' : ℕ} (hQ : 2 ≤ Q) (hs : s ≤ 2) (h : ν ≤ ν') {E E' : ℝ} (h0 : 0 ≤ E) (hE : E ≤ E') :
    sp1 Q ν E / Q ^ (s * ν) ≤ sp1 Q ν' E' / Q ^ (s * ν') := by
  rw [sp1_eq, sp1_eq, mul_div_assoc, mul_div_assoc]
  have := h0.trans hE
  have := pow_ratio hQ (show 2 * ν + s * ν' ≤ 2 * ν' + s * ν by interval_cases s <;> omega)
  gcongr
lemma spFine_mono {Q ℓ κ j ν ν' : ℕ} (hQ : 2 ≤ Q) (h : ν ≤ ν') {E E' : ℝ} (h0 : 0 ≤ E) (hE : E ≤ E') :
    spFine Q ℓ κ j ν E / Q ^ (1 * ν) ≤ spFine Q ℓ κ j ν' E' / Q ^ (1 * ν') := by
  have hQ' : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have : (0 : ℝ) ≤ Q / (Q - 1) := div_nonneg (by linarith) (by linarith)
  have := h0.trans hE
  have := pow_ratio hQ (show max ν (3 * ν + κ + 1 - j) + 1 * ν' ≤ max ν' (3 * ν' + κ + 1 - j) + 1 * ν by omega)
  rw [spFine, spFine, mul_right_comm _ _ E, mul_right_comm _ _ E', mul_div_assoc, mul_div_assoc]
  gcongr
lemma sp1_nn (Q ν : ℕ) {E : ℝ} (h : 0 ≤ E) : 0 ≤ sp1 Q ν E := by unfold sp1; positivity
lemma spFine_nn {Q : ℕ} (hQ : 2 ≤ Q) (ℓ κ j ν : ℕ) {E : ℝ} (h : 0 ≤ E) : 0 ≤ spFine Q ℓ κ j ν E := by
  have hQ' : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have : (0 : ℝ) ≤ Q / (Q - 1) := div_nonneg (by linarith) (by linarith)
  unfold spFine; positivity

lemma Ecl_le {ℓ tot prod : ℕ} {a : Fin ℓ → ℕ} (h1 : ∑ l, a l ≤ tot) (h2 : prod ≤ ∏ l, a l) (h3 : 0 < prod)
    (db : ℕ) {t : ℝ} {tq : ℚ} (h0 : 0 ≤ t) (ht : t ≤ tq) : Ecl a db t ≤ (Row.ecl ℓ tot prod db tq : ℚ) := by
  have h1' : ∑ l, (a l : ℝ) ≤ tot := by exact_mod_cast h1
  have h2' : (prod : ℝ) ≤ ∏ l, (a l : ℝ) := by exact_mod_cast h2
  have h3' : (0 : ℝ) < prod := by exact_mod_cast h3
  have := h0.trans ht
  unfold Ecl Row.ecl
  push_cast
  gcongr
lemma Ecl_nn {ℓ : ℕ} (a : Fin ℓ → ℕ) (db : ℕ) {t : ℝ} (h0 : 0 ≤ t) : 0 ≤ Ecl a db t := by
  unfold Ecl; positivity
lemma Ecl_mono' {ℓ : ℕ} (a : Fin ℓ → ℕ) {t : ℝ} (h0 : 0 ≤ t) : Monotone fun db => Ecl a db t := fun b b' h => by
  unfold Ecl; dsimp only; gcongr
lemma Eone_nn (ℓ c a db : ℕ) {t : ℝ} (h0 : 0 ≤ t) : 0 ≤ Eone ℓ c a db t := by unfold Eone; positivity
lemma Eone_mono' (ℓ c a : ℕ) {t : ℝ} (h0 : 0 ≤ t) : Monotone fun db => Eone ℓ c a db t := fun b b' h => by
  unfold Eone; dsimp only; gcongr

namespace Row
variable {x : Row}
lemma eone_ge {ℓ a₀ a : ℕ} (h1 : a₀ ≤ a) (h3 : 0 < a₀) (db : ℕ) {t : ℝ} {tq : ℚ} (h0 : 0 ≤ t) (ht : t ≤ tq) :
    Eone ℓ x.c a db t ≤ (x.eone ℓ a₀ db tq : ℚ) := by
  have h3' : (0 : ℝ) < a₀ := by exact_mod_cast h3
  have hq : 0 ≤ tq := by exact_mod_cast h0.trans ht
  have hd : (0 : ℝ) < tq.den := by exact_mod_cast tq.den_pos
  have e : (tq : ℝ) = (tq.num.natAbs : ℕ) / tq.den := by
    rw [Rat.cast_def, ← Int.cast_natCast tq.num.natAbs, Int.natAbs_of_nonneg (Rat.num_nonneg.2 hq)]
  unfold Eone eone
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, Nat.cast_prod, Nat.cast_pow, ← card_range ℓ, ← prod_const,
    card_range, ← prod_div_distrib]
  gcongr with l
  calc _ ≤ ((db + x.c * l : ℕ) : ℝ) / a₀ + tq := by gcongr
    _ = _ := by
      rw [e]; generalize tq.num.natAbs = z
      push_cast; field_simp

lemma p_cast (m : ℕ) : ((x.p m : ℚ) : ℝ) = (x.Q : ℝ) ^ m := by simp [p, Q, pow_mul]
lemma s1_cast (ν : ℕ) (E : ℚ) : ((x.s1 ν E : ℚ) : ℝ) = sp1 x.Q ν E := by simp [s1, sp1, p_cast]
lemma sFine_cast (ℓ κ j ν : ℕ) (E : ℚ) : ((x.sFine ℓ κ j ν E : ℚ) : ℝ) = spFine x.Q ℓ κ j ν E := by
  simp [sFine, spFine, p_cast, q1]
lemma bin_cast (ν J : ℕ) : ((x.bin ν J : ℚ) : ℝ) =
    x.n.choose (x.d + J) / (x.A - ν - 2).choose (x.A - x.d - J) := by simp [bin, ch_eq]
lemma tail_cast (m : ℕ) : ((x.tail m : ℚ) : ℝ) = tailR x.Q x.n x.d x.s x.A x.r x.h x.wb m := by
  unfold tail tailR farR far f q1 N
  split_ifs <;> simp [p_cast, dF_eq, div_div, div_pow, add_assoc]
lemma La_cast : ((x.La : ℚ) : ℝ) = x.n.choose (x.d + 1) / x.A.choose (x.d + 1) *
    (headR x.Q x.n x.d x.s x.A x.capb x.wb x.m₀ + tailR x.Q x.n x.d x.s x.A x.r x.h x.wb x.m₀) := by
  simp [La, B0, ch_eq, tail_cast, headR, cell, cellR, p_cast, dF_eq, N, Nat.descFactorial_self]

structure Pre (x : Row) : Prop where
  a : x.d + 1 + x.r ≤ x.A ∧ x.d + 2 ≤ x.A ∧ 2 ≤ x.c ∧ 2 ≤ x.c' ∧ x.n < x.Q ^ x.s ∧ 1 ≤ x.L ∧ x.s ≤ 2 ∧
    x.h * x.h ≤ x.Q ^ x.s ∧ x.A * x.h ≤ x.Q ^ x.s ∧ x.A ≤ x.Q ∧ x.d + x.m₀ ≤ x.A ∧ 1 ≤ x.ν ∧
    x.ν + 2 ≤ x.J₁ ∧ x.d + x.J₁ ≤ x.A ∧ x.ν + 1 ≤ x.J₂ ∧ x.d + x.J₂ ≤ x.A
  b : 0 < dy x.e₁ ∧ dy x.e₁ ≤ 1 ∧ 0 < dy x.e₂ ∧ x.om ≤ 1

variable (H : Pre x)
include H
lemma Pre.hQ : 2 ≤ x.Q := by have := H.a; omega
lemma Pre.w : w0 x.Q x.n x.s ≤ x.wb := (w0_le H.a.2.2.2.2.1).trans_eq (by simp only [wb, Rat.cast_div, Rat.cast_natCast])
lemma Pre.e1 : (0 : ℝ) < dy x.e₁ := by exact_mod_cast H.b.1
lemma Pre.e2 : (0 : ℝ) < dy x.e₂ := by exact_mod_cast H.b.2.2.1
lemma Pre.c1 : dy x.e₁ ≤ x.cap ∧ x.cap ≤ w0 x.Q x.n x.s ∧ x.cap ≤ x.capb := by
  have : (dy x.e₁ : ℝ) ≤ w0 x.Q x.n x.s :=
    le_trans (by exact_mod_cast H.b.2.1) (Real.one_le_exp (by positivity))
  unfold cap capb
  split_ifs
  exacts [⟨this, le_rfl, H.w⟩, ⟨le_rfl, this, le_rfl⟩]
lemma Pre.c0 : 0 ≤ x.cap := H.e1.le.trans H.c1.1
lemma Pre.om : x.ω ^ x.c ≤ x.om := by
  rw [ω, omega_pow (by have := H.a; omega) H.c0, Row.om, Rat.cast_div, p_cast]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  unfold cap
  split_ifs
  · simp [w0_pos'.ne']
  · rw [Rat.cast_div]; exact div_le_div_of_nonneg_right H.w H.e1.le
lemma Pre.fits : x.Fits := by
  obtain ⟨a1, a2, a3, a4, a5, -, -, -, -, -, -, -, b1, b2, b3, b4⟩ := H.a
  refine ⟨a1, a3, a4, a5.le, H.e1, H.e2, H.c1.1, H.c1.2.1, ?_, fun ν hν => ?_⟩
  · exact (pow_le_one_iff_of_nonneg (omega_nn H.c0) (by omega)).1 (H.om.trans (by exact_mod_cast H.b.2.2.2))
  · simp only [costs, mem_filter, mem_range] at hν
    unfold j Row.ν at *
    split_ifs <;> omega

lemma Pre.gen {col : ℕ → ℝ} {cq : ℕ → ℚ} (hm : Monotone col) (h0 : 0 ≤ col 0) (hc : ∀ m, col m ≤ cq m)
    {j : ℕ → ℕ} {sp : ℕ → ℝ} {sq : ℕ → ℕ → ℚ} (hp : ∀ ν, 0 ≤ sp ν) (j1 : j x.ν = x.J₁)
    (h1 : sp x.ν / x.Q ^ (x.s * x.ν) ≤ sq x.J₁ x.ν / x.Q ^ (x.s * x.ν))
    (h2 : ∀ ν < x.ν, sp ν / x.Q ^ (x.s * ν) ≤ sq x.J₂ (x.ν - 1) / x.Q ^ (x.s * (x.ν - 1)) ∧
      (x.n.choose (x.d + j ν) : ℝ) / (x.A - ν - 2).choose (x.A - x.d - j ν) ≤ x.bin (x.ν - 1) x.J₂) :
    epsLongG x.Q x.n x.d x.s x.A x.r (dy x.e₁) (dy x.e₂) x.cap col j sp ≤ x.all cq sq := by
  obtain ⟨a1, a2, -, -, -, -, a7, a8, a9, a10, a11, -⟩ := H.a
  have hh : 0 < x.h := Nat.two_pow_pos _
  have e2 := H.e2
  unfold epsLongG all
  push_cast
  refine add_le_add (pair_le (Lw_nn H.hQ H.c0) hm h0 ?_ ?_ (hc _) (hc _) _) (split_le a2 ?_ fun ν hν => ?_)
  · exact La_cast ▸ total_le H.hQ H.c0 H.w a7 a1 hh a8 a9 a10 H.c1.2.2 a11
  · refine (tail_le H.hQ H.c0 H.w a7 a1 hh a8 a9 a10 _).trans_eq ?_
    simp [B0, ch_eq, tail_cast]
  · show sp x.ν / (_ * _ ^ (x.s * x.ν)) * (_ / (x.A - x.ν - 2).choose (x.A - x.d - j x.ν)) ≤ _
    rw [show min x.r (x.A - x.d - 2) = x.ν from rfl, j1, bin_cast, p_cast, mul_comm (dy x.e₂ : ℝ), ← div_div, ← div_div]
    gcongr
  · rw [p_cast, mul_comm (dy x.e₂ : ℝ), mul_comm (dy x.e₂ : ℝ), ← div_div, ← div_div]
    have := hp ν
    exact mul_le_mul (div_le_div_of_nonneg_right (h2 ν hν).1 e2.le) (h2 ν hν).2 (by positivity)
      (div_nonneg (le_trans (by positivity) (h2 ν hν).1) e2.le)

lemma Pre.j2 {ν : ℕ} (h : ν < x.ν) : x.j ν = x.J₂ := if_neg h.ne
lemma Pre.binRatio {ν : ℕ} (h : ν < x.ν) :
    (x.n.choose (x.d + x.j ν) : ℝ) / (x.A - ν - 2).choose (x.A - x.d - x.j ν) ≤ x.bin (x.ν - 1) x.J₂ := by
  have := H.a
  rw [H.j2 h, bin_cast]
  refine div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast Nat.choose_pos (by omega)) ?_
  exact_mod_cast Nat.choose_le_choose _ (by omega)

lemma Pre.first {l : Law} (h : x.first l) : x.First l := by
  have j1 : x.j x.ν = x.J₁ := if_pos rfl
  have hs := H.a.2.2.2.2.2.2.1
  have ω0 : 0 ≤ x.ω ^ x.c := pow_nonneg (omega_nn H.c0) _
  have t1 : ∀ w : ℕ, (w : ℝ) / x.Q ^ x.c + x.ω ^ x.c ≤ (w / x.p x.c + x.om : ℚ) := fun w => by
    push_cast; rw [p_cast]; linarith [H.om]
  have t2 : ∀ w : ℕ, (w : ℝ) / x.Q ^ x.c ≤ (w / x.p x.c : ℚ) := fun w => by push_cast; rw [p_cast]
  cases l <;> simp only [Row.first, Bool.and_eq_true, decide_eq_true_eq] at h
  case long c₀ =>
    obtain ⟨⟨b1, b2, b3, b4, b6⟩, h⟩ := h
    refine ⟨b1, fun a ha => le_trans ?_ (Rat.cast_le.2 h)⟩
    rw [Rat.cast_add]
    refine add_le_add (le_trans ?_ (H.gen (col := fun _ => (x.d + 2 * x.r : ℕ) / a + c₀ / x.Q ^ x.c)
      (j := fun ν => ν + 2) (sp := fun ν => sp1 x.Q ν (c₀ / x.Q ^ x.c)) monotone_const (by positivity)
      (fun _ => ?_) (fun ν => sp1_nn _ _ (by positivity)) b3.symm ?_ fun ν hν => ⟨?_, ?_⟩))
      (by simp [p_cast])
    · rw [epsLong, epsLongG, sq (∑ t ∈ _, _), sum_mul_sum, mul_sum]
      simp only [sum_div, sum_mul]
      have m : ∀ t, Lw x.Q x.n x.d x.s x.A (dy x.e₁) t ≤ Lw x.Q x.n x.d x.s x.A x.cap t := fun t =>
        mul_le_mul_of_nonneg_left (min_le_min_right _ H.c1.1) (LL_nn H.hQ _ _)
      refine add_le_add (sum_le_sum fun t _ => sum_le_sum fun t' _ => mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul (m t) (m t') (Lw_nn H.hQ H.e1.le _) (Lw_nn H.hQ H.c0 _))
          (by positivity)) (by positivity)) (le_of_eq (sum_congr rfl fun ν hν => ?_))
      simp only [costs, mem_filter, mem_range] at hν
      rw [sp1_eq, bb, show x.A - x.d - (ν + 2) = x.A - ν - 2 - x.d by omega, Nat.choose_symm (by omega),
        Nat.sub_sub]
      ring
    · rw [Rat.cast_add, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
      refine add_le_add (div_le_div_of_nonneg_left (by positivity) ?_ ?_) (t2 _)
      · exact_mod_cast Nat.sub_pos_of_lt b6
      · exact_mod_cast (by omega)
    · rw [s1_cast]; exact sp1_mono H.hQ hs le_rfl (by positivity) (t2 _)
    · rw [s1_cast]; exact sp1_mono H.hQ hs (by omega) (by positivity) (t2 _)
    · have := H.a
      rw [bin_cast, b4, show x.A - x.d - (ν + 2) = x.A - ν - 2 - x.d by omega, Nat.choose_symm (by omega),
        show x.A - x.d - (x.ν + 1) = x.A - (x.ν - 1) - 2 - x.d by omega, Nat.choose_symm (by omega)]
      refine div_le_div₀ (by positivity) (Nat.cast_le.2 ?_) (by exact_mod_cast Nat.choose_pos (by omega))
        (by exact_mod_cast Nat.choose_le_choose _ (by omega))
      have k : ∀ b, x.d + (ν + 2) ≤ b → b ≤ x.n / 2 → x.n.choose (x.d + (ν + 2)) ≤ x.n.choose b := by
        intro b hb
        induction b, hb using Nat.le_induction with
        | base => exact fun _ => le_rfl
        | succ b hb ih => exact fun h => (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
      exact k _ (by omega) (by omega)
  case classes ℓ w' tot prod =>
    refine fun a h1 h2 => (H.gen (Ecl_mono' a (by positivity)) (Ecl_nn a _ (by positivity))
      (fun m => Ecl_le h1 h2 h.1 m (by positivity) (t1 _)) (fun ν => sp1_nn _ _ (Ecl_nn a _ (by positivity))) j1 ?_
      fun ν hν => ⟨?_, H.binRatio hν⟩).trans (Rat.cast_le.2 h.2)
    · rw [s1_cast, j1]
      exact sp1_mono H.hQ hs le_rfl (Ecl_nn a _ (by positivity)) (Ecl_le h1 h2 h.1 _ (by positivity) (t2 _))
    · rw [s1_cast, H.j2 hν]
      exact sp1_mono H.hQ hs (by omega) (Ecl_nn a _ (by positivity)) (Ecl_le h1 h2 h.1 _ (by positivity) (t2 _))
  case unpacked ℓ w' tot prod =>
    refine fun a h1 h2 => (H.gen (Ecl_mono' a (by positivity)) (Ecl_nn a _ (by positivity))
      (fun m => Ecl_le h1 h2 h.1.1 m (by positivity) (t1 _))
      (fun ν => spFine_nn H.hQ _ _ _ _ (Ecl_nn a _ (by positivity))) j1 ?_
      fun ν hν => ⟨?_, H.binRatio hν⟩).trans (Rat.cast_le.2 h.2)
    · rw [sFine_cast, j1, h.1.2]
      exact spFine_mono H.hQ le_rfl (Ecl_nn a _ (by positivity)) (Ecl_le h1 h2 h.1.1 _ (by positivity) (t2 _))
    · rw [sFine_cast, H.j2 hν, h.1.2]
      exact spFine_mono H.hQ (by omega) (Ecl_nn a _ (by positivity)) (Ecl_le h1 h2 h.1.1 _ (by positivity) (t2 _))
  case one ℓ w' a₀ =>
    refine fun a h1 => (H.gen (Eone_mono' _ _ a (by positivity)) (Eone_nn _ _ a _ (by positivity))
      (fun m => eone_ge h1 h.1.1 m (by positivity) (t1 _))
      (fun ν => spFine_nn H.hQ _ _ _ _ (Eone_nn _ _ a _ (by positivity))) j1 ?_
      fun ν hν => ⟨?_, H.binRatio hν⟩).trans (Rat.cast_le.2 h.2)
    · rw [sFine_cast, j1, h.1.2]
      exact spFine_mono H.hQ le_rfl (Eone_nn _ _ a _ (by positivity)) (eone_ge h1 h.1.1 _ (by positivity) (t2 _))
    · rw [sFine_cast, H.j2 hν, h.1.2]
      exact spFine_mono H.hQ (by omega) (Eone_nn _ _ a _ (by positivity)) (eone_ge h1 h.1.1 _ (by positivity) (t2 _))

omit H in
theorem sound (h : x.check) : x.Holds := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have H : Pre x := ⟨h1, h2⟩
  refine ⟨H.fits, H.first h3, le_trans ?_ (Rat.cast_le.2 h4), ?_⟩
  · have := H.w
    simp only [epsG, bb, Rat.cast_add, Rat.cast_div, p_cast, ch_eq, Rat.cast_natCast]
    gcongr
  · rw [Points.q_eq, PolyMultLevels.Fr.val]
    simpa only [Rat.cast_div, Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).2 h5

omit H in
theorem sound_all {l : List Row} (h : l.all check) : ∀ x ∈ l, x.Holds :=
  fun x hx => sound (List.all_eq_true.1 h x hx)
end Row
end ProjQuotientTest
