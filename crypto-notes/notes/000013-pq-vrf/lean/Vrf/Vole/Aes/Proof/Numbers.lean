import Vrf.Vole.Aes.Proof.Assemble
/-! # The parameter sets

The error terms are rational, and the kernel evaluates them. -/
namespace Vrf.Vole.Aes
open Finset Nat

def pQ : ℚ := 1 / (2 ^ 128 - 1024)
def qQ (c : ℕ) : ℚ := (2 ^ 128 / (2 ^ 128 - 1024)) ^ 2 / 2 ^ c
def crowdQ (c M : ℕ) : ℚ := 2 ^ c * (2 ^ 128 * qQ c) ^ (M + 1) / (M + 1)!
def twinsQ (M : ℕ) : ℚ := (2 ^ 128 * pQ * M) ^ 2
def wideQ (c M D : ℕ) : ℚ := crowdQ c M + 2 ^ D * twinsQ M * pQ ^ 2 * (M ^ 4 + 54 * (2 ^ 128 * pQ) + 24 * (2 ^ 128 * pQ) ^ 2)
def oddQ (c M x l D : ℕ) : ℚ := crowdQ c M + 2 ^ D * twinsQ M * pQ * (M ^ 2 + 6 * (2 ^ 128 * pQ)) +
  2 ^ D * 2 ^ l * (3 * (2 ^ 128 * pQ) ^ 2 * pQ * (twinsQ M ^ 2 + 2 * twinsQ M)) +
  2 * 2 ^ D * 4 ^ l * (3 * (2 ^ 128 * pQ) ^ 2 * pQ + 6 * (2 ^ 128 * pQ) ^ 2 * (2 ^ c * qQ c ^ 2) + 2 ^ 128 * 2 ^ c * qQ c ^ 3) +
  2 ^ D * 2 ^ 128 * ((2 ^ 128 * 2 ^ l * (2 ^ c * qQ c ^ 2)) ^ x / x !)
theorem wide_cast (c M D : ℕ) : (aes (2 ^ c : ℕ)).wide M D = wideQ c M D := by
  simp only [Rates.wide, Rates.crowd, Rates.twins, aes, wideQ, crowdQ, twinsQ, pQ, qQ]; push_cast; rfl
theorem odd_cast (c M x l D : ℕ) : (aes (2 ^ c : ℕ)).odd M x l D = oddQ c M x l D := by
  simp only [Rates.odd, Rates.crowd, Rates.twins, aes, oddQ, crowdQ, twinsQ, pQ, qQ]; push_cast; rfl

def dep (τ b i : ℕ) : ℕ := b / τ + if i < b % τ then 1 else 0
/-- Blocks of min(N/2, 512) leaves. -/
def blk (D : ℕ) : ℕ := min (D - 1) 9
/-- The check of one set. The shallower trees take x, and the deeper ones x'. B is in tenths of a bit. -/
def Check (τ b c M x x' B : ℕ) : Prop :=
  let X := fun D => if D ≤ b / τ then x else x'
  (0 < τ ∧ M < 1024 ∧ M ≤ x ∧ M ≤ x' ∧ x ≤ 512 ∧ x' ≤ 512 ∧ 3 ≤ b / τ ∧ b / τ < 128) ∧
  (∀ k : Fin τ, (6 * M * 2 ^ dep τ b k * ∏ i ∈ univ.erase k, usual M (X (dep τ b i)) (blk (dep τ b i)) (dep τ b i)) ^ 10 ≤ 2 ^ B) ∧
  ∀ D ∈ [b / τ, b / τ + 1], τ * wideQ c M D ≤ 1 / 2 ^ 141 ∧ (τ * oddQ c M (X D) (blk D) D) ^ 2 ≤ 1 / 2 ^ 140
instance (τ b c M x x' B : ℕ) : Decidable (Check τ b c M x x' B) := by unfold Check; infer_instance

theorem Check.mono {τ b c c' M x x' B : ℕ} (h : Check τ b c M x x' B) (l : c ≤ c') : Check τ b c' M x x' B := by
  have e (c k : ℕ) : 2 ^ c * qQ c ^ (k + 1) = qQ 0 ^ (k + 1) / (2 ^ c) ^ k := by
    simp only [qQ]; generalize ((2 : ℚ) ^ 128 / _) ^ 2 = g
    rw [div_pow, pow_zero, div_one, pow_succ (2 ^ c)]; field_simp
  have q0 (c : ℕ) : 0 ≤ qQ c := by unfold qQ; positivity
  have p0 : 0 ≤ pQ := by norm_num [pQ]
  have t0 : 0 ≤ twinsQ M := sq_nonneg _
  have m (k : ℕ) : 2 ^ c' * qQ c' ^ (k + 1) ≤ 2 ^ c * qQ c ^ (k + 1) := by
    rw [e, e]; have := q0 0; gcongr; norm_num
  have cr : crowdQ c' M ≤ crowdQ c M := by
    simp only [crowdQ, mul_pow, mul_left_comm (2 ^ _ : ℚ) ((2 ^ 128) ^ _)]; gcongr _ * ?_ / _; exact m M
  refine ⟨h.1, h.2.1, fun D hD => ⟨le_trans ?_ (h.2.2 D hD).1, le_trans ?_ (h.2.2 D hD).2⟩⟩
  · unfold wideQ; gcongr
  · have := q0 c; have := q0 c'; have := m 1; have := m 2
    have : 0 ≤ crowdQ c' M := by unfold crowdQ; positivity
    simp only [oddQ, mul_assoc (2 ^ 128 : ℚ) (2 ^ _) (qQ _ ^ 3)]
    gcongr (_ * (?_ + _ + _ + _ * (_ + _ * ?_ + _ * ?_) + _ * ((_ * ?_) ^ _ / _))) ^ 2
theorem pairs_le {τ : ℕ} (f : Fin τ → ℝ) : ∑ i, ∑ j with j < i, f i * f j ≤ (∑ i, f i) ^ 2 / 2 - (∑ i, f i ^ 2) / 2 := by
  have e : ∑ i, ∑ j with j < i, f i * f j = ∑ i, ∑ j with i < j, f i * f j := by
    simp only [sum_filter]; rw [sum_comm]; simp only [mul_comm]
  have s : ∀ i, f i * ∑ j, f j = ∑ j with j < i, f i * f j + ∑ j with i < j, f i * f j + f i ^ 2 := fun i => by
    rw [mul_sum, sum_filter, sum_filter, ← sum_add_distrib, sq, ← Fintype.sum_ite_eq i fun j => f i * f j, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, h.not_gt]
    · simp
    · simp [h, h.ne', h.not_gt]
  rw [sq, sum_mul, sum_congr rfl fun i _ => s i, sum_add_distrib, sum_add_distrib, ← e]; linarith
theorem Holds.mono {G Y W ε ε'} (h : Holds G Y W ε) (l : ε ≤ ε') : Holds G Y W ε' :=
  fun Tail Pad Com _ _ _ _ dm ln R cut hc hY =>
    have := h Tail Pad Com dm ln R cut hc hY
    ⟨this.1.trans l, fun Salt _ e σ => (this.2 Salt e σ).trans l⟩
theorem at_of {τ b c : ℕ} (M x x' B : ℕ) {B' : ℝ} (hB : B' = B / 10) (h : Check τ b c M x x' B) : At τ b c B' := by
  rintro G ⟨rfl, hn⟩ c' hc
  replace h := h.mono hc
  clear hc c; rename' c' => c
  obtain ⟨⟨t0, hM, m1, m2, x1, x2, d1, d2⟩, hW, hE⟩ := h
  have hn : ∀ i, G.n i + 1 = dep G.τ b i := hn
  have hd : ∀ i, G.n i + 1 ∈ [b / G.τ, b / G.τ + 1] := fun i => by rw [hn, dep]; split <;> simp
  refine (count G (2 ^ c) M (fun i => if G.n i + 1 ≤ b / G.τ then x else x') (fun i => blk (G.n i + 1)) _ t0 hM (fun i => ?_)
    fun k => ?_).mono ?_
  · have := hd i; simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    simp only [blk]; split <;> omega
  · simp only [hn]
    rw [hB, div_eq_mul_inv, Real.rpow_mul two_pos.le, Real.rpow_natCast, show (10 : ℝ)⁻¹ = ((10 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num), Real.rpow_natCast]
    exact_mod_cast hW k
  · have t : (0 : ℝ) < G.τ := cast_pos.2 t0
    simp only [err, wide_cast, odd_cast]
    set f : Fin G.τ → ℝ := fun i => oddQ c M (if G.n i + 1 ≤ b / G.τ then x else x') (blk (G.n i + 1)) (G.n i + 1)
    have a : ∑ i, (wideQ c M (G.n i + 1) : ℝ) ≤ 1 / 2 ^ 141 := by
      refine (sum_le_card_nsmul _ _ ((1 : ℝ) / 2 ^ 141 / G.τ) fun i _ => ?_).trans (by simp; field_simp; rfl)
      rw [le_div_iff₀' t]; simpa using (Rat.cast_le (K := ℝ)).2 (hE _ (hd i)).1
    have b : ∀ i, |f i| ≤ 1 / 2 ^ 70 / G.τ := fun i => by
      rw [le_div_iff₀' t, ← abs_of_pos t, ← abs_mul]
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |> abs_le.2
      rw [show ((1 : ℝ) / 2 ^ 70) ^ 2 = 1 / 2 ^ 140 by norm_num]
      simpa only [f, Rat.cast_pow, Rat.cast_mul, Rat.cast_natCast, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
        using (Rat.cast_le (K := ℝ)).2 (hE _ (hd i)).2
    have s : |∑ i, f i| ≤ 1 / 2 ^ 70 :=
      (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ => b i).trans (by simp; field_simp; rfl))
    have s2 := sq_le_sq' (abs_le.1 s).1 (abs_le.1 s).2
    have := pairs_le f
    have z : 0 ≤ ∑ i, f i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.rpow_neg two_pos.le, show (140 : ℝ) = (140 : ℕ) by norm_num, Real.rpow_natCast]
    refine (add_le_add a this).trans ?_
    norm_num at s2 ⊢; linarith
theorem crate : Crate := ⟨at_of 24 61 61 1225 (by norm_num) (by decide +kernel), at_of 11 12 12 1280 (by norm_num) (by decide +kernel),
  at_of 24 61 61 1187 (by norm_num) (by decide +kernel)⟩
theorem sets : Sets := by
  simp only [Sets, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨at_of 24 60 61 1263 (by norm_num) (by decide +kernel), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact at_of 24 62 62 1263 (by norm_num) (by decide +kernel)
theorem quick : Quick := ⟨at_of 11 12 12 1288 (by norm_num) (by decide +kernel),
  at_of 24 62 62 1288 (by norm_num) (by decide +kernel)⟩
def more (D : ℕ) : ℕ := if D ≤ 9 then 51 else if D = 10 then 60 else 63
theorem edge : Edge := fun τ h b h' => by
  have : ∀ τ < 13, ∀ b < 117, 3 ≤ b / τ → b ≤ 22 * τ → Check τ b 136 24 (more (b / τ)) (more (b / τ + 1)) 1288 := by decide +kernel
  exact fun d d' => at_of _ _ _ _ (by norm_num) (this τ (by omega) b (by omega) d d')
end Vrf.Vole.Aes
