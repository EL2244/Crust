import ShiftConjugacy.PolynomialGraphs.Presentations
/-!
# The ring of convergent sequences

We need exact equations between polynomial matrices, so we cannot simply pass to the limit. Instead a convergent
sequence of matrices is treated as one matrix over the ring 𝒮 of convergent sequences of polynomials. The sequences with
limit 0 form the paper's ideal 𝔭.
-/
namespace ShiftConjugacy
open PowerSeries Matrix Finset Filter
noncomputable section
variable [Radius] {x : Series}

/-- Convergent sequences of polynomials, each paired with its limit. -/
def sequences : Subring ((ℕ → Series) × Series) where
  carrier := {p | (∀ n, p.1 n ∈ polys) ∧ Converges atTop p.1 p.2}
  zero_mem' := ⟨fun _ => zero_mem _, converges_const (zero_mem _)⟩
  one_mem' := ⟨fun _ => one_mem _, converges_const (one_mem _)⟩
  add_mem' h h' := ⟨fun n => add_mem (h.1 n) (h'.1 n), h.2.add h'.2⟩
  neg_mem' h := ⟨fun n => neg_mem (h.1 n), h.2.neg⟩
  mul_mem' h h' := ⟨fun n => mul_mem (h.1 n) (h'.1 n), h.2.mul h'.2⟩

/-- The ring 𝒮. The paper divides by the sequences that are eventually 0. Here the statements about terms say
"eventually" instead. -/
def 𝒮 : Type := sequences

instance : CommRing 𝒮 := inferInstanceAs (CommRing sequences)

/-- The limit of a sequence. -/
def 𝒮.lim : 𝒮 →+* Series := (RingHom.snd _ _).comp sequences.subtype

/-- One of its terms. -/
def 𝒮.term (n : ℕ) : 𝒮 →+* Series :=
  (Pi.evalRingHom (fun _ => Series) n).comp ((RingHom.fst _ _).comp sequences.subtype)

def 𝒮.mk (f : ℕ → Series) (x : Series) (hf : ∀ n, f n ∈ polys) (h : Converges atTop f x) : 𝒮 :=
  (⟨(f, x), hf, h⟩ : sequences)

@[simp] theorem 𝒮.lim_mk (f x hf h) : 𝒮.lim (𝒮.mk f x hf h) = x := rfl

@[simp] theorem 𝒮.term_mk (f x hf h n) : 𝒮.term n (𝒮.mk f x hf h) = f n := rfl

theorem 𝒮.term_mem (s : 𝒮) (n : ℕ) : 𝒮.term n s ∈ polys := (Subtype.property s).1 n

theorem 𝒮.conv (s : 𝒮) : Converges atTop (fun n => 𝒮.term n s) (𝒮.lim s) := (Subtype.property s).2

theorem 𝒮.lim_mem (s : 𝒮) : 𝒮.lim s ∈ 𝒪 := s.conv.mem

theorem 𝒮.ext {s s' : 𝒮} (h : ∀ n, 𝒮.term n s = 𝒮.term n s') (hl : 𝒮.lim s = 𝒮.lim s') : s = s' :=
  Subtype.ext (Prod.ext (funext h) hl)

theorem 𝒮.exists_lift (h : x ∈ 𝒪) : ∃ s : 𝒮, 𝒮.lim s = x :=
  ⟨𝒮.mk _ x (fun n => truncate_mem_polys n x) (converges_truncate h), rfl⟩

theorem 𝒮.exists_const (h : x ∈ polys) : ∃ s : 𝒮, 𝒮.lim s = x ∧ ∀ n, 𝒮.term n s = x :=
  ⟨𝒮.mk _ x (fun _ => h) (converges_const (mem_𝒪_of_polys h)), rfl, fun _ => rfl⟩

/-- The constant sequence t. -/
def 𝒮.t : 𝒮 := .mk (fun _ => X) X (fun _ => X_mem_polys) (converges_const X_mem_𝒪)

@[simp] theorem 𝒮.lim_t : 𝒮.lim 𝒮.t = X := rfl

@[simp] theorem 𝒮.term_t (n : ℕ) : 𝒮.term n 𝒮.t = X := rfl

/-! ## The ideals t^k 𝒮 and 𝔭 -/

variable {a b : 𝒮} {k : ℕ}

/-- The ideal of sequences whose limit is divisible by t^k. -/
def tIdeal (k : ℕ) : Ideal 𝒮 := Ideal.comap 𝒮.lim (Ideal.span {(X ^ k : Series)})

theorem mem_tIdeal : a ∈ tIdeal k ↔ X ^ k ∣ 𝒮.lim a := Ideal.mem_span_singleton

theorem t_pow_mem_tIdeal (k : ℕ) : 𝒮.t ^ k ∈ tIdeal k := by rw [mem_tIdeal, map_pow, 𝒮.lim_t]

/-- Reduction modulo t^k. -/
def 𝒮.mod (k : ℕ) : 𝒮 →+* 𝒮 ⧸ tIdeal k := Ideal.Quotient.mk _

theorem 𝒮.mod_eq_zero : 𝒮.mod k a = 0 ↔ X ^ k ∣ 𝒮.lim a := Ideal.Quotient.eq_zero_iff_mem.trans mem_tIdeal

theorem 𝒮.mod_mul_eq_zero (ha : a ∈ tIdeal 1) (hb : b ∈ tIdeal k) : 𝒮.mod (k + 1) (a * b) = 0 := by
  rw [𝒮.mod_eq_zero, map_mul, add_comm, pow_add]
  exact mul_dvd_mul (mem_tIdeal.1 ha) (mem_tIdeal.1 hb)

theorem 𝒮.exists_cofactor (h : X ^ k ∣ 𝒮.lim a) : ∃ b : 𝒮, 𝒮.lim a = X ^ k * 𝒮.lim b := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨B, hB⟩ := a.lim_mem
  rw [hx] at hB
  obtain ⟨b, hb⟩ := 𝒮.exists_lift hB.unshift.mem
  exact ⟨b, by rw [hb, hx]⟩

theorem sub_const_mem_tIdeal (a : 𝒮) : a - ((constantCoeff (𝒮.lim a) : ℤ) : 𝒮) ∈ tIdeal 1 := by
  rw [mem_tIdeal, pow_one, X_dvd_iff, map_sub, map_sub, map_intCast, map_intCast]; simp

/-- If x_n tends to 0, there are m_n → ∞ such that t^(m_n) divides x_n and |x_n| ≤ r^(2 m_n). -/
theorem exists_slow_orders {x : ℕ → Series} (h : Converges atTop x 0) : ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
    ∀ n, X ^ m n ∣ x n ∧ (m n ≠ 0 → NormLE (x n) (r ^ m n * r ^ m n)) := by
  classical
  let good (n m : ℕ) : Prop := X ^ m ∣ x n ∧ NormLE (x n) (r ^ m * r ^ m)
  refine ⟨fun n => Nat.findGreatest (good n) n, tendsto_atTop.2 fun k => ?_, fun n => ?_⟩
  · filter_upwards [h.dvd k, h.near _ (mul_pos (r_pow_pos k) (r_pow_pos k)), eventually_ge_atTop k] with n dvd near le
    rw [sub_zero] at dvd near
    exact Nat.le_findGreatest le ⟨dvd, near⟩
  · by_cases zero : Nat.findGreatest (good n) n = 0
    · simp [zero]
    · exact (Nat.findGreatest_of_ne_zero rfl zero : good n _).imp_right fun near _ => near

/-- **𝔭 = 𝔭²**, which is (7.1). A sequence x_n that tends to 0 is the product of t^(m_n) and x_n / t^(m_n), and both
tend to 0 if m_n grows slowly. -/
theorem null_is_product (h : 𝒮.lim a = 0) : ∃ x y : 𝒮, 𝒮.lim x = 0 ∧ 𝒮.lim y = 0 ∧ a = x * y := by
  obtain ⟨m, grows, slow⟩ := exists_slow_orders (h ▸ a.conv)
  choose y hy using fun n => exists_eq_mul_right_of_dvd (slow n).1
  have polynomial (n) : y n ∈ polys := by
    obtain ⟨K, hK⟩ := eventually_atTop.1 (mem_polys.1 (a.term_mem n))
    refine mem_polys.2 (eventually_atTop.2 ⟨K, fun k hk => ?_⟩)
    rw [← hK (k + m n) (by omega), hy, coeff_X_pow_mul]
  have null : Converges atTop y 0 := ⟨zero_mem _, fun ε hε => by
    filter_upwards [grows.eventually (r_pow_small hε), grows.eventually (eventually_ge_atTop 1)] with n small pos
    have near := (slow n).2 (by omega)
    rw [hy] at near
    exact near.unshift.cast (sub_zero _) (by rw [mul_div_cancel_right₀ _ (r_pow_pos _).ne']; exact small.le)⟩
  exact ⟨𝒮.mk (fun n => X ^ m n) 0 (fun n => pow_mem X_mem_polys _) (converges_X_pow.comp grows),
    𝒮.mk y 0 polynomial null, rfl, rfl, 𝒮.ext (fun n => by rw [map_mul]; exact hy n) (by simp [h])⟩

end
end ShiftConjugacy
