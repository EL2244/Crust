import Mathlib
import TorusHashLemma
set_option linter.deprecated false
open Finset
noncomputable section
namespace FlatBatch

lemma eq_of_modEq_lt {M a b : ℤ} (h : a ≡ b [ZMOD M]) (hl : |(a:ℝ) - b| < M) : a = b := by
  have h2 : |b - a| < M := by
    have : (|b - a| : ℤ) = |a - b| := abs_sub_comm _ _
    rw [this]; exact_mod_cast hl
  have := Int.eq_zero_of_abs_lt_dvd h.dvd h2
  omega

/-- Gap at one modulus, integer form. -/
lemma gap_q {M S γ : ℤ} {b : ℝ} (h : S ≡ γ [ZMOD M]) (hS : 0 ≤ S) (hγ : |(γ:ℝ)| ≤ b) :
    S = γ ∨ (M:ℝ) - b ≤ S := by
  by_cases hl : (M:ℝ) - b ≤ S
  · exact Or.inr hl
  · left
    push Not at hl
    have hS' : (0:ℝ) ≤ S := by exact_mod_cast hS
    have := abs_le.mp hγ
    apply eq_of_modEq_lt h
    rw [abs_lt]; constructor <;> linarith

/-- Gap modulo P (second half of gap_matrix_form). -/
lemma gap_P {M S γ : ℤ} (h : S ≡ γ [ZMOD M]) (hS : 0 ≤ S) (h0 : 0 ≤ γ) (hγ : (γ:ℝ) < M) :
    S = γ ∨ (M:ℝ) ≤ S := by
  by_cases hl : (M:ℝ) ≤ S
  · exact Or.inr hl
  · left
    push Not at hl
    have hS' : (0:ℝ) ≤ S := by exact_mod_cast hS
    have h0' : (0:ℝ) ≤ γ := by exact_mod_cast h0
    apply eq_of_modEq_lt h
    rw [abs_lt]; constructor <;> linarith

lemma scale {θ M v : ℝ} (h4 : 1/4 ≤ θ) (hM : 0 < M) (hv : 0 < v) (h2 : 2 * v ≤ M) :
    ∃ x : ℕ, θ ≤ 2^x * v / M ∧ 2^x * v / M ≤ 2 * θ := by
  have ex : ∃ x : ℕ, θ ≤ 2^x * v / M := by
    obtain ⟨x, hx⟩ := pow_unbounded_of_one_lt (θ * M / v) (by norm_num : (1:ℝ) < 2)
    refine ⟨x, ?_⟩
    rw [div_lt_iff₀ hv] at hx
    rw [le_div_iff₀ hM]; linarith
  classical
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  rcases h : Nat.find ex with _ | x
  · rw [div_le_iff₀ hM]; simp; nlinarith
  · have := Nat.find_min ex (m := x) (by omega)
    push Not at this
    have e : (2:ℝ)^(x+1) * v / M = 2 * (2^x * v / M) := by ring
    rw [e]; linarith

lemma split_sum {t : ℕ} (f : Fin t → ℤ) (j : Fin t) :
    ∑ i, f i = ∑ i ∈ univ.filter (· < j), f i + f j + ∑ i ∈ univ.filter (j < ·), f i := by
  have : f j = ∑ i, if i = j then f i else 0 := by simp
  rw [this, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne, not_lt.mpr h.le]
  · simp [h]
  · simp [h, h.ne', not_lt.mpr h.le]

lemma cs {A : Type*} [Fintype A] (c b : A → ℤ) {ρ β : ℝ} (hρ : 0 ≤ ρ) (hβ : 0 ≤ β)
    (hc : ∑ a, (c a : ℝ)^2 ≤ ρ^2) (hb : ((∑ a, b a ^ 2 : ℤ) : ℝ) ≤ β^2) :
    |((∑ a, c a * b a : ℤ) : ℝ)| ≤ ρ * β := by
  push_cast at hb ⊢
  apply abs_le_of_sq_le_sq _ (by positivity)
  calc _ ≤ _ := sum_mul_sq_le_sq_mul_sq univ (fun a => (c a : ℝ)) (fun a => (b a : ℝ))
    _ ≤ ρ^2 * β^2 := mul_le_mul hc hb (by positivity) (by positivity)
    _ = _ := by ring

lemma tail {t : ℕ} (f : Fin t → ℤ) (s : Finset (Fin t)) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ j ∈ s, |(f j : ℝ)| ≤ b) : |((∑ j ∈ s, f j : ℤ) : ℝ)| ≤ t * b := by
  push_cast
  calc _ ≤ ∑ j ∈ s, |(f j : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ s.card • b := sum_le_card_nsmul _ _ _ h
    _ ≤ t * b := by
      rw [nsmul_eq_mul]
      have : s.card ≤ t := by simpa using card_le_univ s
      have : (s.card : ℝ) ≤ t := by exact_mod_cast this
      gcongr

/-- Either every bottom block is short, or the last long block gives a defect event; used once modulo q and once modulo P. -/
lemma level {R A : Type*} [Fintype A] [Nonempty A] {t : ℕ} (M : ℤ) (hM : 0 < M)
    (top z : R → ℤ) (bot : Fin t → A → ℤ) (C : Fin t → R → A → ℤ)
    {ζ β ρ η θ D : ℝ} (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) (hη : 0 < η) (hη1 : η ≤ 1) (hD1 : 1 ≤ D)
    (hD : ζ + t * (ρ * β) ≤ D) (h4 : 1/4 ≤ θ) (h3 : θ ≤ 1/3)
    (hC : ∀ j r, ∑ a, (C j r a : ℝ)^2 ≤ ρ^2) (hz : ∀ r, |(z r : ℝ)| ≤ ζ)
    (hb : ∀ j a, 2 * |bot j a| ≤ M)
    (h1 : ∀ r, top r + ∑ j, ∑ a, C j r a * bot j a ≡ z r [ZMOD M])
    (S : Fin t → Prop) (hS : ∀ j, S j → ((∑ a, bot j a ^ 2 : ℤ) : ℝ) ≤ β^2)
    (gap : ∀ j, S j ∨ Fintype.card A * (2 * D / η)^2 ≤ ((∑ a, bot j a ^ 2 : ℤ) : ℝ)) :
    (∀ j, S j) ∨ ∃ (j : Fin t) (a : A) (x : ℕ), (2:ℤ)^x < M ∧
      θ ≤ |2^x * (bot j a : ℝ) / M| ∧ |2^x * (bot j a : ℝ) / M| ≤ 2 * θ ∧
      ∀ r, ∃ n : ℤ, |2^x * ((top r + ∑ i ∈ univ.filter (· < j), ∑ a, C i r a * bot i a : ℤ) : ℝ) / M
        + ∑ a', (C j r a' : ℝ) * (2^x * (bot j a' : ℝ) / M) - n| ≤ η * θ := by
  classical
  by_cases hall : ∀ j, S j
  · exact Or.inl hall
  right
  have hne : (univ.filter (fun j => ¬ S j)).Nonempty := by
    push Not at hall
    obtain ⟨j, hj⟩ := hall
    exact ⟨j, by simp [hj]⟩
  set j := (univ.filter (fun j => ¬ S j)).max' hne with hj
  have hjn : ¬ S j := by simpa using max'_mem _ hne
  have hlater : ∀ i, j < i → S i := by
    intro i hi
    by_contra hc
    exact absurd (le_max' _ i (by simp [hc])) (not_le.mpr hi)
  have hlong := (gap j).resolve_left hjn
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  have hpos : 2 ≤ 2 * D / η := by rw [le_div_iff₀ hη]; nlinarith
  obtain ⟨a, -, ha⟩ : ∃ a ∈ (univ : Finset A), (2 * D / η)^2 ≤ (bot j a : ℝ)^2 := by
    apply exists_le_of_sum_le univ_nonempty
    push_cast at hlong
    simpa using hlong
  have hv : 2 * D / η ≤ |(bot j a : ℝ)| := by
    have := abs_le_of_sq_le_sq (a := 2 * D / η) (b := |(bot j a : ℝ)|) (by rwa [sq_abs]) (abs_nonneg _)
    exact le_trans (le_abs_self _) this
  have hb' : 2 * |(bot j a : ℝ)| ≤ M := by exact_mod_cast hb j a
  obtain ⟨x, hx1, hx2⟩ := scale h4 hMr (by linarith : 0 < |(bot j a : ℝ)|) hb'
  have habs : |2^x * (bot j a : ℝ) / M| = 2^x * |(bot j a : ℝ)| / M := by
    rw [abs_div, abs_mul, abs_of_pos hMr, abs_of_pos (by positivity : (0:ℝ) < 2^x)]
  have hp : (0:ℝ) < 2^x := by positivity
  rw [div_le_iff₀ hMr] at hx2
  refine ⟨j, a, x, ?_, by rwa [habs], by rw [habs, div_le_iff₀ hMr]; exact hx2, fun r => ?_⟩
  · have : (2:ℝ)^x < M := by nlinarith
    exact_mod_cast this
  · obtain ⟨n, hn⟩ := (h1 r).symm.dvd
    rw [split_sum _ j] at hn
    set u := top r + ∑ i ∈ univ.filter (· < j), ∑ a, C i r a * bot i a with hu
    set l := ∑ i ∈ univ.filter (j < ·), ∑ a, C i r a * bot i a with hl
    have hlb : |(l:ℝ)| ≤ t * (ρ * β) :=
      tail (fun i => ∑ a, C i r a * bot i a) _ (by positivity) fun i hi =>
        cs _ _ hρ hβ (hC i r) (hS i (hlater i (by simpa using hi)))
    have e1 : u + ∑ a, C j r a * bot j a - M * n = z r - l := by rw [hu]; linarith
    have e2 : (u:ℝ) + ∑ a, (C j r a : ℝ) * bot j a - M * n = z r - l := by exact_mod_cast e1
    refine ⟨2^x * n, ?_⟩
    have e3 : 2^x * (u:ℝ) / M + ∑ a', (C j r a' : ℝ) * (2^x * (bot j a' : ℝ) / M) - ((2^x * n : ℤ) : ℝ)
        = 2^x * ((z r : ℝ) - l) / M := by
      have : ∑ a', (C j r a' : ℝ) * (2^x * (bot j a' : ℝ) / M) = 2^x / M * ∑ a, (C j r a : ℝ) * bot j a := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      rw [this, ← e2]; push_cast; field_simp
    rw [e3, abs_div, abs_mul, abs_of_pos hMr, abs_of_pos hp, div_le_iff₀ hMr]
    have hd : |(z r : ℝ) - l| ≤ D := le_trans (abs_sub _ _) (by linarith [hz r])
    rw [div_le_iff₀ hη] at hv
    calc 2^x * |(z r : ℝ) - l| ≤ 2^x * (|(bot j a : ℝ)| * η / 2) := by gcongr; linarith
      _ = η / 2 * (2^x * |(bot j a : ℝ)|) := by ring
      _ ≤ η / 2 * (2 * θ * M) := by gcongr
      _ = _ := by ring

lemma lin_bound {R A : Type*} [Fintype R] [Fintype A] {t : ℕ} (Lt xt : R → ℤ) (Lb xb : Fin t → A → ℤ)
    {l D : ℝ} (hD : 0 ≤ D) (hl : ∑ r, |(Lt r : ℝ)| + ∑ j, ∑ a, |(Lb j a : ℝ)| ≤ l)
    (ht : ∀ r, |(xt r : ℝ)| ≤ D) (hb : ∀ j a, |(xb j a : ℝ)| ≤ D) :
    |((∑ r, Lt r * xt r + ∑ j, ∑ a, Lb j a * xb j a : ℤ) : ℝ)| ≤ l * D := by
  push_cast
  calc _ ≤ ∑ r, |(Lt r : ℝ)| * D + ∑ j, ∑ a, |(Lb j a : ℝ)| * D := by
        refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
        · refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun r _ => ?_)
          rw [abs_mul]; gcongr; exact ht r
        · refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun j _ => ?_)
          refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun a _ => ?_)
          rw [abs_mul]; gcongr; exact hb j a
    _ = (∑ r, |(Lt r : ℝ)| + ∑ j, ∑ a, |(Lb j a : ℝ)|) * D := by
        simp only [add_mul, sum_mul]
    _ ≤ _ := by gcongr

lemma coord_le {A : Type*} [Fintype A] (b : A → ℤ) {β : ℝ} (hβ : 0 ≤ β)
    (hb : ((∑ a, b a ^ 2 : ℤ) : ℝ) ≤ β^2) (a : A) : |(b a : ℝ)| ≤ β := by
  push_cast at hb
  apply abs_le_of_sq_le_sq _ hβ
  exact le_trans (single_le_sum (f := fun a => (b a : ℝ)^2) (fun _ _ => sq_nonneg _) (mem_univ a)) hb

lemma sq_bound {R : Type*} [Fintype R] (x : R → ℤ) {D : ℝ} (h : ∀ r, |(x r : ℝ)| ≤ D) :
    ((∑ r, x r ^ 2 : ℤ) : ℝ) ≤ Fintype.card R * D^2 := by
  push_cast
  calc _ ≤ ∑ _r : R, D^2 := sum_le_sum fun r _ => by
        rw [← sq_abs]; gcongr; exact h r
    _ = _ := by simp

/-- If all bottom blocks are short, the response equation holds over Z and the top is short. -/
lemma exact_top {R A : Type*} [Fintype A] {t : ℕ} (M : ℤ)
    (top z : R → ℤ) (bot : Fin t → A → ℤ) (C : Fin t → R → A → ℤ)
    {ζ β ρ D : ℝ} (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) (hD : ζ + t * (ρ * β) ≤ D) (hDM : 2 * D < M)
    (hC : ∀ j r, ∑ a, (C j r a : ℝ)^2 ≤ ρ^2) (hz : ∀ r, |(z r : ℝ)| ≤ ζ)
    (ht : ∀ r, 2 * |top r| ≤ M)
    (h1 : ∀ r, top r + ∑ j, ∑ a, C j r a * bot j a ≡ z r [ZMOD M])
    (hS : ∀ j, ((∑ a, bot j a ^ 2 : ℤ) : ℝ) ≤ β^2) (r : R) :
    top r + ∑ j, ∑ a, C j r a * bot j a = z r ∧
    ∀ s : Finset (Fin t), |((top r + ∑ j ∈ s, ∑ a, C j r a * bot j a : ℤ) : ℝ)| ≤ D := by
  classical
  have tl : ∀ s : Finset (Fin t), |((z r - ∑ j ∈ s, ∑ a, C j r a * bot j a : ℤ) : ℝ)| ≤ D := by
    intro s
    have := tail (fun i => ∑ a, C i r a * bot i a) s (b := ρ * β) (by positivity) fun i _ =>
        cs _ _ hρ hβ (hC i r) (hS i)
    rw [Int.cast_sub]
    exact le_trans (abs_sub _ _) (by linarith [hz r])
  have e : top r = z r - ∑ j, ∑ a, C j r a * bot j a := by
    apply eq_of_modEq_lt (M := M)
    · simpa using (h1 r).sub_right (∑ j, ∑ a, C j r a * bot j a)
    · have : 2 * |(top r : ℝ)| ≤ M := by exact_mod_cast ht r
      exact lt_of_le_of_lt (abs_sub _ _) (by linarith [tl univ])
  refine ⟨by linarith, fun s => ?_⟩
  have := tl sᶜ
  have e2 := sum_add_sum_compl s (fun j => ∑ a, C j r a * bot j a)
  have : top r + ∑ j ∈ s, ∑ a, C j r a * bot j a = z r - ∑ j ∈ sᶜ, ∑ a, C j r a * bot j a := by
    linarith
  rwa [this]

/-- The multipliers a reduction may plant: 2^x (q-phase) or round(2^x q/P) (P-phase). -/
def IsMul (q P mul : ℤ) : Prop :=
  (∃ x : ℕ, 2^x < q ∧ mul = 2^x) ∨ (∃ x : ℕ, 2^x < P ∧ mul = round ((2:ℝ)^x * q / P))

lemma modEq_sum {ι : Type*} (s : Finset ι) {M : ℤ} {f g : ι → ℤ} (h : ∀ i, f i ≡ g i [ZMOD M]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD M] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha]; exact (h a).add ih

set_option maxHeartbeats 1600000 in
theorem sound_int {R A Rw : Type*} [Fintype R] [Fintype A] [Nonempty A] {t : ℕ} (q P : ℤ)
    (φt wt zq zp : R → ℤ) (φb wb : Fin t → A → ℤ) (C : Fin t → R → A → ℤ)
    (γq γp : Fin t → ℤ) (γ0q γ0p yq : ℤ) (Lt : Rw → R → ℤ) (Lb : Rw → Fin t → A → ℤ)
    (τq τp : Rw → ℤ) {k1 ζ ρ η θ l NA NR N B DP Dq : ℝ}
    (hNA : NA = Fintype.card A) (hNR : NR = Fintype.card R) (hN : N = NR + t * NA)
    (hB : B = k1 * √NA) (hDP : ζ + t * (ρ * √NA) ≤ DP) (hDq : k1 * ζ + t * (ρ * B) ≤ Dq)
    (hk1 : 1 ≤ k1) (hζ : 1 ≤ ζ) (hρ : 1 ≤ ρ) (hη : 0 < η) (hη1 : η ≤ 1) (hl0 : 0 ≤ l)
    (h4 : 1/4 ≤ θ) (h3 : θ ≤ 1/3)
    (hPgap : NA * (2 * DP / η)^2 ≤ P) (hPwrap : NR * DP^2 + 2 * N + 2 * l < P)
    (hqgap : NA * (2 * Dq / η)^2 ≤ q - B^2) (hqwrap : NR * (Dq^2 + k1^2) + (N + l) * (Dq + k1) < q)
    (hC : ∀ j r, ∑ a, (C j r a : ℝ)^2 ≤ ρ^2)
    (hL : ∀ w, ∑ r, |(Lt w r : ℝ)| + ∑ j, ∑ a, |(Lb w j a : ℝ)| ≤ l)
    (cφt : ∀ r, 2 * |φt r| ≤ q) (cφb : ∀ j a, 2 * |φb j a| ≤ q)
    (cwt : ∀ r, 2 * |wt r| ≤ P) (cwb : ∀ j a, 2 * |wb j a| ≤ P)
    (mt : ∀ r, φt r ≡ wt r [ZMOD P]) (mb : ∀ j a, φb j a ≡ wb j a [ZMOD P])
    (bzq : ∀ r, |(zq r : ℝ)| ≤ k1 * ζ) (bzp : ∀ r, |(zp r : ℝ)| ≤ ζ) (mz : ∀ r, zq r ≡ zp r [ZMOD P])
    (bγq : ∀ j, |(γq j : ℝ)| ≤ k1 * (k1 * NA)) (bγp : ∀ j, 0 ≤ γp j ∧ (γp j : ℝ) ≤ NA)
    (mγ : ∀ j, γq j ≡ γp j [ZMOD P])
    (bγ0q : |(γ0q : ℝ)| ≤ k1 * (k1 * NR)) (bγ0p : 0 ≤ γ0p ∧ (γ0p : ℝ) ≤ NR) (mγ0 : γ0q ≡ γ0p [ZMOD P])
    (byq : |(yq : ℝ)| ≤ k1 * N) (my : yq ≡ γ0p + ∑ j, γp j [ZMOD P])
    (bτq : ∀ w, |(τq w : ℝ)| ≤ k1 * l) (bτp : ∀ w, |(τp w : ℝ)| ≤ l) (mτ : ∀ w, τq w ≡ τp w [ZMOD P])
    (V1 : ∀ r, φt r + ∑ j, ∑ a, C j r a * φb j a ≡ zq r [ZMOD q])
    (V2 : ∀ j, ∑ a, φb j a ^ 2 ≡ γq j [ZMOD q]) (V2top : ∑ r, φt r ^ 2 ≡ γ0q [ZMOD q])
    (V3 : ∑ r, φt r + ∑ j, ∑ a, φb j a ≡ yq [ZMOD q])
    (V4 : ∀ w, ∑ r, Lt w r * φt r + ∑ j, ∑ a, Lb w j a * φb j a ≡ τq w [ZMOD q]) :
    ((∀ r, wt r = 0 ∨ wt r = 1) ∧ (∀ j a, wb j a = 0 ∨ wb j a = 1) ∧
      ∀ w, ∑ r, Lt w r * wt r + ∑ j, ∑ a, Lb w j a * wb j a = τp w) ∨
    ∃ (j : Fin t) (a : A) (mul : ℤ) (y : A → ℝ), (IsMul q P mul ∧ ∃ x : ℕ,
      (∀ c, y c = 2^x * (φb j c : ℝ) / q) ∨ (∀ c, y c = 2^x * (wb j c : ℝ) / P)) ∧ θ ≤ |y a| ∧ |y a| ≤ 2 * θ ∧
      ∀ r, ∃ n : ℤ, |mul * ((φt r + ∑ i ∈ univ.filter (· < j), ∑ a, C i r a * φb i a : ℤ) : ℝ) / q
        + ∑ a', (C j r a' : ℝ) * y a' - n| ≤ η * θ + η / 8 := by
  have NA1 : 1 ≤ NA := by rw [hNA]; exact_mod_cast Fintype.card_pos
  have NR0 : 0 ≤ NR := by rw [hNR]; positivity
  have t0 : (0:ℝ) ≤ t := by positivity
  have sA : 0 ≤ √NA := Real.sqrt_nonneg _
  have sA2 : √NA ^ 2 = NA := Real.sq_sqrt (by linarith)
  have B0 : 0 ≤ B := by rw [hB]; positivity
  have B2 : B^2 = k1 * (k1 * NA) := by rw [hB, mul_pow, sA2]; ring
  have ρ0 : 0 ≤ ρ := by linarith
  have tρs : 0 ≤ t * (ρ * √NA) := by positivity
  have tρB : 0 ≤ t * (ρ * B) := by positivity
  have DP1 : 1 ≤ DP := by linarith
  have Dq1 : 1 ≤ Dq := by nlinarith
  have tNA : 0 ≤ t * NA := by positivity
  have key : ∀ D : ℝ, 1 ≤ D → 4 * D / η ≤ (2 * D / η)^2 ∧ 4 * D ≤ 4 * D / η := by
    intro D hD
    have a1 : 2 * D ≤ 2 * D / η := by rw [le_div_iff₀ hη]; nlinarith
    have a2 : 4 * D / η = 2 * (2 * D / η) := by ring
    constructor <;> nlinarith
  obtain ⟨kq1, kq2⟩ := key Dq Dq1
  obtain ⟨kp1, kp2⟩ := key DP DP1
  have q4 : 4 * Dq / η ≤ q := by nlinarith [sq_nonneg B]
  have P4 : 4 * DP ≤ P := by nlinarith
  have PA : NA < P := by nlinarith
  have qr : (0:ℝ) < q := by linarith
  have Pr : (0:ℝ) < P := by linarith
  have shortq : ∀ j, ∑ a, φb j a ^ 2 = γq j → ((∑ a, φb j a ^ 2 : ℤ) : ℝ) ≤ B^2 := by
    intro j h; rw [h, B2]; exact le_trans (le_abs_self _) (bγq j)
  rcases level q (by exact_mod_cast qr) φt zq φb C ρ0 B0 hη hη1 Dq1 hDq h4 h3 hC bzq cφb V1
    (fun j => ∑ a, φb j a ^ 2 = γq j) shortq
    (fun j => (gap_q (V2 j) (sum_nonneg fun _ _ => sq_nonneg _) (bγq j)).imp id
      fun h => by rw [← hNA]; linarith) with Sq | ⟨j, a, x, hx, y1, y2, hr⟩
  swap
  · refine Or.inr ⟨j, a, 2^x, fun a' => 2^x * (φb j a' : ℝ) / q, ⟨Or.inl ⟨x, hx, rfl⟩, x, Or.inl fun _ => rfl⟩, y1, y2, fun r => ?_⟩
    obtain ⟨n, hn⟩ := hr r
    refine ⟨n, ?_⟩
    rw [Int.cast_pow, Int.cast_ofNat]; linarith
  have Eq := exact_top q φt zq φb C ρ0 B0 hDq (by linarith) hC bzq cφt V1 fun j => shortq j (Sq j)
  have mC : ∀ r (s : Finset (Fin t)), φt r + ∑ j ∈ s, ∑ a, C j r a * φb j a ≡
      wt r + ∑ j ∈ s, ∑ a, C j r a * wb j a [ZMOD P] := fun r s =>
    (mt r).add (modEq_sum _ fun j => modEq_sum _ fun a => (mb j a).mul_left _)
  have W1 : ∀ r, wt r + ∑ j, ∑ a, C j r a * wb j a ≡ zp r [ZMOD P] := fun r =>
    (mC r univ).symm.trans ((Eq r).1 ▸ mz r)
  have W2 : ∀ j, ∑ a, wb j a ^ 2 ≡ γp j [ZMOD P] := fun j =>
    (modEq_sum _ fun a => ((mb j a).pow 2).symm).trans ((Sq j) ▸ mγ j)
  have shortp : ∀ j, ∑ a, wb j a ^ 2 = γp j → ((∑ a, wb j a ^ 2 : ℤ) : ℝ) ≤ √NA^2 := by
    intro j h; rw [h, sA2]; exact (bγp j).2
  rcases level P (by exact_mod_cast Pr) wt zp wb C ρ0 sA hη hη1 DP1 hDP h4 h3 hC bzp cwb W1
    (fun j => ∑ a, wb j a ^ 2 = γp j) shortp
    (fun j => (gap_P (W2 j) (sum_nonneg fun _ _ => sq_nonneg _) (bγp j).1
      (by linarith [(bγp j).2])).imp id
      fun h => by rw [← hNA]; linarith) with Sp | ⟨j, a, x, hx, y1, y2, hr⟩
  swap
  · refine Or.inr ⟨j, a, _, fun a' => 2^x * (wb j a' : ℝ) / P, ⟨Or.inr ⟨x, hx, rfl⟩, x, Or.inr fun _ => rfl⟩, y1, y2, fun r => ?_⟩
    obtain ⟨n, hn⟩ := hr r
    obtain ⟨d, hd⟩ := (mC r (univ.filter (· < j))).symm.dvd
    have hu := (Eq r).2 (univ.filter (· < j))
    set u := φt r + ∑ i ∈ univ.filter (· < j), ∑ a, C i r a * φb i a
    set u' := wt r + ∑ i ∈ univ.filter (· < j), ∑ a, C i r a * wb i a
    have hd' : (u' : ℝ) = u - P * d := by
      have : u' = u - P * d := by linarith
      exact_mod_cast this
    have hround := abs_sub_round ((2:ℝ)^x * q / P)
    set mul := round ((2:ℝ)^x * q / P)
    set Y := ∑ a', (C j r a' : ℝ) * (2^x * (wb j a' : ℝ) / P)
    refine ⟨n + 2^x * d, ?_⟩
    have e : (mul:ℝ) * u / q + Y - ((n + 2^x * d : ℤ) : ℝ) =
        (2^x * (u':ℝ) / P + Y - n) - (2^x * q / P - mul) * u / q := by
      rw [hd']; push_cast; field_simp; ring
    rw [e]
    refine le_trans (abs_sub _ _) (add_le_add hn ?_)
    rw [abs_div, abs_mul, abs_of_pos qr, div_le_iff₀ qr]
    rw [div_le_iff₀ hη] at q4
    calc _ ≤ 1/2 * Dq := by gcongr
      _ ≤ _ := by linarith
  left
  have Ep := exact_top P wt zp wb C ρ0 sA hDP (by linarith) hC bzp cwt W1 fun j => shortp j (Sp j)
  have bφt : ∀ r, |(φt r : ℝ)| ≤ Dq := fun r => by simpa using (Eq r).2 ∅
  have bwt : ∀ r, |(wt r : ℝ)| ≤ DP := fun r => by simpa using (Ep r).2 ∅
  have bφb : ∀ j a, |(φb j a : ℝ)| ≤ Dq := fun j a => by
    have h1 := coord_le _ B0 (shortq j (Sq j)) a
    have : (1:ℝ) ≤ t := by exact_mod_cast j.pos
    have h2 : B ≤ ρ * B := by nlinarith
    have h3 : ρ * B ≤ t * (ρ * B) := by nlinarith
    nlinarith
  have N0 : 0 ≤ N := by linarith
  have p1 : 0 ≤ N * (Dq + k1) := by positivity
  have p2 : 0 ≤ l * (Dq + k1) := by positivity
  have p3 : 0 ≤ NR * (Dq^2 + k1^2) := by positivity
  have p4 : 0 ≤ NR * DP^2 := by positivity
  have E0 : ∑ r, φt r ^ 2 = γ0q := by
    apply eq_of_modEq_lt V2top
    have h1 := sq_bound φt bφt
    have h2 : (0:ℝ) ≤ ((∑ r, φt r ^ 2 : ℤ) : ℝ) := by push_cast; positivity
    rw [← hNR] at h1
    refine lt_of_le_of_lt (abs_sub _ _) ?_
    rw [abs_of_nonneg h2]; linarith
  have F0 : ∑ r, wt r ^ 2 = γ0p := by
    apply eq_of_modEq_lt ((modEq_sum _ fun r => ((mt r).pow 2).symm).trans (E0 ▸ mγ0))
    have h1 := sq_bound wt bwt
    have h2 : (0:ℝ) ≤ ((∑ r, wt r ^ 2 : ℤ) : ℝ) := by push_cast; positivity
    have h3 : (0:ℝ) ≤ γ0p := by exact_mod_cast bγ0p.1
    rw [← hNR] at h1
    rw [abs_lt]; constructor <;> linarith [bγ0p.2]
  have E3 : ∑ r, φt r + ∑ j, ∑ a, φb j a = yq := by
    apply eq_of_modEq_lt V3
    have := lin_bound (fun _ => 1) φt (fun _ _ => 1) φb (l := N) (by linarith : 0 ≤ Dq)
      (by simp [hN, hNA, hNR]) bφt bφb
    simp only [one_mul] at this
    exact lt_of_le_of_lt (abs_sub _ _) (by linarith)
  have n1 : ∀ x : ℤ, 0 ≤ x^2 - x := fun x => by
    rcases le_or_gt x 0 with h | h <;> nlinarith
  have n2 : ∀ x : ℤ, 0 ≤ x^2 + x := fun x => by have := n1 (-x); linarith [neg_sq x]
  have sγ : ∑ j, γp j = ∑ j, ∑ a, wb j a ^ 2 := sum_congr rfl fun j _ => (Sp j).symm
  have a1 : 0 ≤ ∑ r, (wt r ^ 2 - wt r) := sum_nonneg fun _ _ => n1 _
  have a2 : 0 ≤ ∑ j, ∑ a, (wb j a ^ 2 - wb j a) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => n1 _
  have a3 : 0 ≤ ∑ r, (wt r ^ 2 + wt r) := sum_nonneg fun _ _ => n2 _
  have a4 : 0 ≤ ∑ j, ∑ a, (wb j a ^ 2 + wb j a) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => n2 _
  have F3 : ∑ r, wt r + ∑ j, ∑ a, wb j a = γ0p + ∑ j, γp j := by
    apply eq_of_modEq_lt (((modEq_sum _ fun r => (mt r).symm).add
      (modEq_sum _ fun j => modEq_sum _ fun a => (mb j a).symm)).trans (E3 ▸ my))
    simp only [sum_sub_distrib, sum_add_distrib] at a1 a2 a3 a4
    rw [F0] at a1 a3; rw [← sγ] at a2 a4
    have hy : ((γ0p + ∑ j, γp j : ℤ) : ℝ) ≤ N := by
      push_cast
      have : ∑ j, (γp j : ℝ) ≤ ∑ _j : Fin t, NA := sum_le_sum fun j _ => (bγp j).2
      simp at this; linarith [bγ0p.2]
    set Y := γ0p + ∑ j, γp j with hY
    set X := ∑ r, wt r + ∑ j, ∑ a, wb j a with hX
    have b1 : (X:ℝ) ≤ Y := by exact_mod_cast (by linarith : X ≤ Y)
    have b2 : -(Y:ℝ) ≤ X := by exact_mod_cast (by linarith : -Y ≤ X)
    rw [abs_lt]; constructor <;> linarith
  have z12 : ∑ r, (wt r ^ 2 - wt r) + ∑ j, ∑ a, (wb j a ^ 2 - wb j a) = 0 := by
    simp only [sum_sub_distrib]; rw [F0, ← sγ]; linarith
  have bin : ∀ x : ℤ, x^2 - x = 0 → x = 0 ∨ x = 1 := fun x h => by
    have : x * (x - 1) = 0 := by linarith [sq x, mul_sub x x 1]
    rcases mul_eq_zero.mp this with h | h <;> omega
  have bt : ∀ r, wt r = 0 ∨ wt r = 1 := fun r =>
    bin _ ((sum_eq_zero_iff_of_nonneg fun _ _ => n1 _).mp (by linarith) r (mem_univ _))
  have bb : ∀ j a, wb j a = 0 ∨ wb j a = 1 := fun j a =>
    bin _ ((sum_eq_zero_iff_of_nonneg fun _ _ => n1 _).mp
      ((sum_eq_zero_iff_of_nonneg (f := fun j => ∑ a, (wb j a ^ 2 - wb j a))
        fun _ _ => sum_nonneg fun _ _ => n1 _).mp (by linarith) j (mem_univ _)) a (mem_univ _))
  refine ⟨bt, bb, fun w => ?_⟩
  have E4 : ∑ r, Lt w r * φt r + ∑ j, ∑ a, Lb w j a * φb j a = τq w := by
    apply eq_of_modEq_lt (V4 w)
    have := lin_bound (Lt w) φt (Lb w) φb (by linarith : 0 ≤ Dq) (hL w) bφt bφb
    exact lt_of_le_of_lt (abs_sub _ _) (by linarith [bτq w])
  apply eq_of_modEq_lt (((modEq_sum _ fun r => ((mt r).mul_left _).symm).add
      (modEq_sum _ fun j => modEq_sum _ fun a => ((mb j a).mul_left _).symm)).trans (E4 ▸ mτ w))
  have := lin_bound (Lt w) wt (Lb w) wb (D := 1) zero_le_one (hL w)
    (fun r => by rcases bt r with h | h <;> simp [h]) (fun j a => by rcases bb j a with h | h <;> simp [h])
  exact lt_of_le_of_lt (abs_sub _ _) (by linarith [bτp w])

open Matrix

/-- Reduction of an integer matrix modulo q. -/
def cM (q : ℕ) {a b : Type*} (X : Matrix a b ℤ) : Matrix a b (ZMod q) := X.map Int.cast
/-- Extractor: centred phase mod q, then centred mod P. -/
def ext {q : ℕ} (P : ℕ) (x : ZMod q) : ℤ := ((x.valMinAbs : ℤ) : ZMod P).valMinAbs

/-- The defect vector is explicit: ±2^x φ/q or ±2^x w*/P on the phases φ (so the events below are decided
from s and the proof by trying O(log q) values). -/
def Expl {q : ℕ} (P : ℕ) {B : Type*} (φ : B → ZMod q) (y : B → ℝ) : Prop :=
  ∃ (x : ℕ) (e : ℝ), (e = 1 ∨ e = -1) ∧ ((∀ c, y c = e * (2^x * ((φ c).valMinAbs : ℝ) / q)) ∨
    (∀ c, y c = e * (2^x * (ext P (φ c) : ℝ) / P)))

lemma two_abs {q : ℕ} [NeZero q] (x : ZMod q) : 2 * |x.valMinAbs| ≤ (q:ℤ) := by
  have := ZMod.natAbs_valMinAbs_le x
  rw [Int.abs_eq_natAbs]; omega

lemma pair {κ : Type*} [Fintype κ] [DecidableEq κ] (P : ℕ) (i : κ) (e kap v : κ → ℤ) {χ b : ℝ}
    (hk : ∀ x, kap x = (if x = i then 1 else 0) + P * e x) (he : ∀ x, |(e x : ℝ)| ≤ χ)
    (hv : ∀ x, |(v x : ℝ)| ≤ b) :
    |((∑ x, kap x * v x : ℤ) : ℝ)| ≤ (1 + P * Fintype.card κ * χ) * b ∧
    ∑ x, kap x * v x ≡ v i [ZMOD P] := by
  have e1 : ∑ x, kap x * v x = v i + P * ∑ x, e x * v x := by
    simp only [hk, add_mul, sum_add_distrib, mul_sum, mul_assoc]; simp
  rw [e1]
  refine ⟨?_, by simp [Int.ModEq]⟩
  push_cast
  have hχ : 0 ≤ χ := le_trans (abs_nonneg _) (he i)
  have : |∑ x, (e x : ℝ) * v x| ≤ Fintype.card κ * (χ * b) := by
    calc _ ≤ ∑ _x : κ, χ * b := le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun x _ => by
          rw [abs_mul]; exact mul_le_mul (he x) (hv x) (abs_nonneg _) hχ)
      _ = _ := by simp
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ P)]
  have h2 := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ P)
  nlinarith [hv i]

lemma gram {q : ℕ} {n κ A : Type*} [Fintype n] [Fintype κ] [Fintype A]
    (K : Matrix n κ (ZMod q)) (s : n → ZMod q) (kap : κ → ℤ) (hs : s ᵥ* K = fun x => (kap x : ZMod q))
    (W : Matrix n A (ZMod q)) (g : Matrix κ κ ℤ) (h : W * Wᵀ = K * cM q g * Kᵀ) :
    ∑ a, ((s ᵥ* W) a).valMinAbs ^ 2 ≡ ∑ x, kap x * ∑ y, kap y * g y x [ZMOD q] := by
  have h1 : (s ᵥ* W) ⬝ᵥ (s ᵥ* W) = ((s ᵥ* K) ᵥ* cM q g) ⬝ᵥ (s ᵥ* K) := by
    have := congrArg (fun X => (s ᵥ* X) ⬝ᵥ s) h
    simp only [← vecMul_vecMul] at this
    rwa [← dotProduct_mulVec _ Wᵀ, ← dotProduct_mulVec _ Kᵀ, mulVec_transpose, mulVec_transpose] at this
  rw [hs] at h1
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  simp only [sq]
  refine h1.trans ?_
  show ∑ x, (∑ y, (kap y : ZMod q) * (g y x : ZMod q)) * (kap x : ZMod q) = _
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma lin {q : ℕ} {n R A : Type*} [Fintype n] [Fintype A] {t : ℕ} (s : n → ZMod q)
    (X : Matrix n R (ZMod q)) (Wb : Fin t → Matrix n A (ZMod q)) (C : Fin t → Matrix R A ℤ)
    (S : Finset (Fin t)) (r : R) :
    (s ᵥ* (X + ∑ j ∈ S, Wb j * (cM q (C j))ᵀ)) r =
      (s ᵥ* X) r + ∑ j ∈ S, ∑ a, (C j r a : ZMod q) * (s ᵥ* Wb j) a := by
  rw [vecMul_add, vecMul_sum, Pi.add_apply, Finset.sum_apply]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [← vecMul_vecMul]
  generalize s ᵥ* Wb j = v
  simp [vecMul, dotProduct, cM, mul_comm]

lemma linK {q : ℕ} {n κ R : Type*} [Fintype n] [Fintype κ] (K : Matrix n κ (ZMod q)) (s : n → ZMod q)
    (kap : κ → ℤ) (hs : s ᵥ* K = fun x => (kap x : ZMod q)) (Z : Matrix κ R ℤ) (r : R) :
    (s ᵥ* (K * cM q Z)) r = ((∑ x, kap x * Z x r : ℤ) : ZMod q) := by
  rw [← vecMul_vecMul, hs]; simp [vecMul, dotProduct, cM]

/-- **Gap lemma, matrix form.** -/
theorem gap_matrix_form {q P : ℕ} [NeZero q] [NeZero P] {n κ A : Type*} [Fintype n] [Fintype κ] [DecidableEq κ]
    [Fintype A] (K : Matrix n κ (ZMod q)) (s : n → ZMod q) (i : κ) (e kap : κ → ℤ) {χ ν : ℝ}
    (hk : ∀ x, kap x = (if x = i then 1 else 0) + P * e x) (he : ∀ x, |(e x : ℝ)| ≤ χ)
    (hs : s ᵥ* K = fun x => (kap x : ZMod q)) (W : Matrix n A (ZMod q)) (g : Matrix κ κ ℤ)
    (hg : ∀ x y, 0 ≤ g x y ∧ (g x y : ℝ) ≤ ν) (hν : ν < P) (h : W * Wᵀ = K * cM q g * Kᵀ) :
    (q:ℝ) - (1 + P * Fintype.card κ * χ)^2 * ν ≤ ((∑ a, ((s ᵥ* W) a).valMinAbs ^ 2 : ℤ) : ℝ) ∨
    (((∑ a, ((s ᵥ* W) a).valMinAbs ^ 2 : ℤ) : ℝ) ≤ (1 + P * Fintype.card κ * χ)^2 * ν ∧
      (∑ a, ext P ((s ᵥ* W) a) ^ 2 = g i i ∨ (P:ℝ) ≤ ((∑ a, ext P ((s ᵥ* W) a) ^ 2 : ℤ) : ℝ))) := by
  have ab : ∀ x y, |(g x y : ℝ)| ≤ ν := fun x y => by
    rw [abs_of_nonneg (by exact_mod_cast (hg x y).1)]; exact (hg x y).2
  have p1 := fun x => pair P i e kap (fun y => g y x) hk he (fun y => ab y x)
  have p2 := pair P i e kap (fun x => ∑ y, kap y * g y x) hk he (fun x => (p1 x).1)
  rcases gap_q (gram K s kap hs W g h) (sum_nonneg fun _ _ => sq_nonneg _) p2.1 with E | E
  · right
    refine ⟨by rw [E]; linarith [le_abs_self ((∑ x, kap x * ∑ y, kap y * g y x : ℤ) : ℝ), p2.1], ?_⟩
    have m : ∑ a, ext P ((s ᵥ* W) a) ^ 2 ≡ g i i [ZMOD P] := by
      refine (modEq_sum _ fun a => Int.ModEq.pow 2 ?_).trans (E ▸ p2.2.trans (p1 i).2)
      rw [← ZMod.intCast_eq_intCast_iff]; simp [ext]
    simpa using gap_P m (sum_nonneg fun _ _ => sq_nonneg _) (hg i i).1
      (by push_cast; linarith [(hg i i).2])
  · left; push_cast at E ⊢; linarith

/-- The verification checks for a general challenge pattern: step j adds Wb j * (C j)^T. -/
structure Accept (q : ℕ) {n κ R A Rw : Type*} [Fintype n] [Fintype κ] [Fintype R] [Fintype A] {t : ℕ}
    (K : Matrix n κ (ZMod q)) (Lt : Matrix Rw R ℤ) (Lb : Fin t → Matrix Rw A ℤ) (T : Matrix κ Rw ℤ)
    (ζ : ℝ) (I : κ → Prop) (C : Fin t → Matrix R A ℤ)
    (Wt : Matrix n R (ZMod q)) (Wb : Fin t → Matrix n A (ZMod q))
    (g0 : Matrix κ κ ℤ) (g : Fin t → Matrix κ κ ℤ) (Z : Matrix κ R ℤ) (y : κ → ℤ) : Prop where
  V1 : Wt + ∑ j, Wb j * (cM q (C j))ᵀ = K * cM q Z
  V1b : ∀ x r, |(Z x r : ℝ)| ≤ ζ
  V2 : ∀ j, Wb j * (Wb j)ᵀ = K * cM q (g j) * Kᵀ
  V2b : ∀ j x x', |g j x x'| ≤ Fintype.card A
  V2d : ∀ j x, I x → 0 ≤ g j x x
  V2top : Wt * Wtᵀ = K * cM q g0 * Kᵀ
  V2topb : ∀ x x', |g0 x x'| ≤ Fintype.card R
  V2topd : ∀ x, I x → 0 ≤ g0 x x
  V3 : Wt *ᵥ 1 + ∑ j, Wb j *ᵥ 1 = K *ᵥ fun x => (y x : ZMod q)
  V3b : ∀ x, |y x| ≤ Fintype.card R + t * Fintype.card A
  V3d : ∀ x, I x → y x = g0 x x + ∑ j, g j x x
  V4 : Wt * (cM q Lt)ᵀ + ∑ j, Wb j * (cM q (Lb j))ᵀ = K * cM q T

/-- **Soundness reduction, general form.** Any challenge matrices with rows of l2 norm ≤ ρ. -/
theorem sound {q P : ℕ} [NeZero q] [NeZero P] {n κ R A Rw : Type*} [Fintype n] [Fintype κ]
    [DecidableEq κ] [Fintype R] [Fintype A] [Nonempty A] {t : ℕ}
    (K : Matrix n κ (ZMod q)) (s : n → ZMod q) (i : κ) (e kap : κ → ℤ)
    {χ k1 ζ ρ η θ l NA NR N B DP Dq : ℝ}
    (hk : ∀ x, kap x = (if x = i then 1 else 0) + P * e x) (he : ∀ x, |(e x : ℝ)| ≤ χ)
    (hs : s ᵥ* K = fun x => (kap x : ZMod q)) (hk1 : k1 = 1 + P * Fintype.card κ * χ)
    (hNA : NA = Fintype.card A) (hNR : NR = Fintype.card R) (hN : N = NR + t * NA)
    (hB : B = k1 * √NA) (hDP : ζ + t * (ρ * √NA) ≤ DP) (hDq : k1 * ζ + t * (ρ * B) ≤ Dq)
    (hζ : 1 ≤ ζ) (hρ : 1 ≤ ρ) (hη : 0 < η) (hη1 : η ≤ 1) (hl0 : 0 ≤ l)
    (h4 : 1/4 ≤ θ) (h3 : θ ≤ 1/3)
    (hPgap : NA * (2 * DP / η)^2 ≤ P) (hPwrap : NR * DP^2 + 2 * N + 2 * l < P)
    (hqgap : NA * (2 * Dq / η)^2 ≤ q - B^2) (hqwrap : NR * (Dq^2 + k1^2) + (N + l) * (Dq + k1) < q)
    (Lt : Matrix Rw R ℤ) (Lb : Fin t → Matrix Rw A ℤ) (T : Matrix κ Rw ℤ)
    (hL : ∀ w, ∑ r, |(Lt w r : ℝ)| + ∑ j, ∑ a, |(Lb j w a : ℝ)| ≤ l) (hT : ∀ x w, |(T x w : ℝ)| ≤ l)
    (C : Fin t → Matrix R A ℤ) (hC : ∀ j r, ∑ a, (C j r a : ℝ)^2 ≤ ρ^2)
    (Wt : Matrix n R (ZMod q)) (Wb : Fin t → Matrix n A (ZMod q))
    (g0 : Matrix κ κ ℤ) (g : Fin t → Matrix κ κ ℤ) (Z : Matrix κ R ℤ)
    (yy : κ → ℤ) (I : κ → Prop) (hI : I i)
    (acc : Accept q K Lt Lb T ζ I C Wt Wb g0 g Z yy) :
    ((∀ r, ext P ((s ᵥ* Wt) r) = 0 ∨ ext P ((s ᵥ* Wt) r) = 1) ∧
      (∀ j a, ext P ((s ᵥ* Wb j) a) = 0 ∨ ext P ((s ᵥ* Wb j) a) = 1) ∧
      ∀ w, ∑ r, Lt w r * ext P ((s ᵥ* Wt) r) + ∑ j, ∑ a, Lb j w a * ext P ((s ᵥ* Wb j) a) = T i w) ∨
    ∃ (j : Fin t) (a : A) (mul : ℤ) (y : A → ℝ), (IsMul q P mul ∧ Expl P (s ᵥ* Wb j) y) ∧ θ ≤ |y a| ∧ |y a| ≤ 2 * θ ∧
      ∀ r, ∃ n : ℤ,
        |mul * (((s ᵥ* (Wt + ∑ i ∈ univ.filter (· < j), Wb i * (cM q (C i))ᵀ)) r).val : ℝ) / q
          + ∑ a', (C j r a' : ℝ) * y a' - n| ≤ η * θ + η / 8 := by
  have hχ : 0 ≤ χ := le_trans (abs_nonneg _) (he i)
  have pr : ∀ (v : κ → ℤ) {b : ℝ}, (∀ x, |(v x : ℝ)| ≤ b) →
      |((∑ x, kap x * v x : ℤ) : ℝ)| ≤ k1 * b ∧ ∑ x, kap x * v x ≡ v i [ZMOD P] :=
    fun v b hv => hk1 ▸ pair P i e kap v hk he hv
  have me : ∀ x : ZMod q, x.valMinAbs ≡ ext P x [ZMOD P] := fun x => by
    rw [← ZMod.intCast_eq_intCast_iff]; simp [ext]
  have ga : ∀ j x y, |(g j x y : ℝ)| ≤ NA := fun j x y => by rw [hNA]; exact_mod_cast acc.V2b j x y
  have g0a : ∀ x y, |(g0 x y : ℝ)| ≤ NR := fun x y => by rw [hNR]; exact_mod_cast acc.V2topb x y
  have ya : ∀ x, |(yy x : ℝ)| ≤ N := fun x => by rw [hN, hNA, hNR]; exact_mod_cast acc.V3b x
  have p1 := fun j x => pr (fun y => g j y x) (fun y => ga j y x)
  have p2 := fun j => pr (fun x => ∑ y, kap y * g j y x) (fun x => (p1 j x).1)
  have p01 := fun x => pr (fun y => g0 y x) (fun y => g0a y x)
  have p02 := pr (fun x => ∑ y, kap y * g0 y x) (fun x => (p01 x).1)
  have pz := fun r => pr (fun x => Z x r) (fun x => acc.V1b x r)
  have pt := fun w => pr (fun x => T x w) (fun x => hT x w)
  have py := pr _ ya
  have main := sound_int (q:ℤ) (P:ℤ) (fun r => ((s ᵥ* Wt) r).valMinAbs) (fun r => ext P ((s ᵥ* Wt) r))
    (fun r => ∑ x, kap x * Z x r) (fun r => Z i r)
    (fun j a => ((s ᵥ* Wb j) a).valMinAbs) (fun j a => ext P ((s ᵥ* Wb j) a)) (fun j r a => C j r a)
    (fun j => ∑ x, kap x * ∑ y, kap y * g j y x) (fun j => g j i i)
    (∑ x, kap x * ∑ y, kap y * g0 y x) (g0 i i) (∑ x, kap x * yy x)
    (fun w r => Lt w r) (fun w j a => Lb j w a) (fun w => ∑ x, kap x * T x w) (fun w => T i w)
    hNA hNR hN hB hDP hDq (by rw [hk1]; have : (0:ℝ) ≤ P * Fintype.card κ * χ := by positivity
                              linarith)
    hζ hρ hη hη1 hl0 h4 h3 (by simpa using hPgap) (by simpa using hPwrap) (by simpa using hqgap)
    (by simpa using hqwrap) hC hL (fun _ => two_abs _) (fun _ _ => two_abs _) (fun _ => two_abs _)
    (fun _ _ => two_abs _) (fun _ => me _) (fun _ _ => me _)
    (fun r => (pz r).1) (fun r => acc.V1b i r) (fun r => (pz r).2)
    (fun j => (p2 j).1) (fun j => ⟨acc.V2d j i hI, le_trans (le_abs_self _) (ga j i i)⟩) (fun j => (p2 j).2.trans (p1 j i).2)
    p02.1 ⟨acc.V2topd i hI, le_trans (le_abs_self _) (g0a i i)⟩ (p02.2.trans (p01 i).2) py.1 (acc.V3d i hI ▸ py.2)
    (fun w => (pt w).1) (fun w => hT i w) (fun w => (pt w).2)
    (fun r => by
      have := congrArg (fun X => (s ᵥ* X) r) acc.V1
      simp only [lin, linK K s kap hs] at this
      rw [← ZMod.intCast_eq_intCast_iff, ← this]; simp)
    (fun j => gram K s kap hs _ _ (acc.V2 j)) (gram K s kap hs _ _ acc.V2top)
    (by
      have := congrArg (fun v => s ⬝ᵥ v) acc.V3
      simp only [dotProduct_add, dotProduct_sum, dotProduct_mulVec, hs] at this
      rw [← ZMod.intCast_eq_intCast_iff]
      simpa [dotProduct] using this)
    (fun w => by
      have := congrArg (fun X => (s ᵥ* X) w) acc.V4
      simp only [lin, linK K s kap hs] at this
      rw [← ZMod.intCast_eq_intCast_iff, ← this, ← vecMul_vecMul]
      generalize s ᵥ* Wt = v
      simp [vecMul, dotProduct, cM, mul_comm])
  refine main.imp id ?_
  rintro ⟨j, a, mul, y, ⟨h1, x, hx⟩, h2, h3, h4⟩
  refine ⟨j, a, mul, y, ⟨h1, x, 1, Or.inl rfl, by simpa using hx⟩, h2, h3, fun r => ?_⟩
  obtain ⟨m, hm⟩ := h4 r
  set u : ℤ := ((s ᵥ* Wt) r).valMinAbs +
    ∑ i ∈ univ.filter (· < j), ∑ a, C i r a * ((s ᵥ* Wb i) a).valMinAbs with hu
  set U := (s ᵥ* (Wt + ∑ i ∈ univ.filter (· < j), Wb i * (cM q (C i))ᵀ)) r with hU
  have hm2 : u ≡ (U.val : ℤ) [ZMOD q] := by
    rw [← ZMod.intCast_eq_intCast_iff, hU, lin, hu]; simp
  obtain ⟨d, hd⟩ := hm2.dvd
  have hd' : (U.val : ℝ) = u + q * d := by
    have : (U.val : ℤ) = u + q * d := by linarith
    exact_mod_cast this
  have q0 : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  refine ⟨m + mul * d, ?_⟩
  convert hm using 2
  rw [hd']; push_cast; field_simp; ring

section Block
variable {q : ℕ} {n κ A Rw : Type*} [Fintype n] [Fintype κ] [Fintype A] {m t u : ℕ}

/-- Statement and proof: m top blocks, t bottom blocks of u sub-blocks, all of ν = |A| columns; y is sent. -/
structure Pf (q : ℕ) (n κ A Rw : Type*) (m t u : ℕ) where
  Lt : Fin m → Matrix Rw A ℤ
  Lb : Fin t → Fin u → Matrix Rw A ℤ
  T : Matrix κ Rw ℤ
  Wt : Fin m → Matrix n A (ZMod q)
  Wb : Fin t → Fin u → Matrix n A (ZMod q)
  g0 : Matrix κ κ ℤ
  g : Fin t → Matrix κ κ ℤ
  Z : Fin m → Matrix κ A ℤ
  y : κ → ℤ

/-- U^(j+1)_r = U^j_r + H(U^j)_r Σ_l Γ_rl W_(j,l). -/
def accum (Γ : Fin m → Fin u → ℤ) (H : (Fin m → Matrix n A (ZMod q)) → Fin m → ℤ)
    (Wt : Fin m → Matrix n A (ZMod q))
    (Wb : Fin t → Fin u → Matrix n A (ZMod q)) : ℕ → Fin m → Matrix n A (ZMod q)
  | 0 => Wt
  | j + 1 => fun r => accum Γ H Wt Wb j r +
      if h : j < t then H (accum Γ H Wt Wb j) r • ∑ l, Γ r l • Wb ⟨j, h⟩ l else 0

omit [Fintype n] [Fintype A] in
lemma accum_eq (Γ : Fin m → Fin u → ℤ) (H : (Fin m → Matrix n A (ZMod q)) → Fin m → ℤ)
    (Wt : Fin m → Matrix n A (ZMod q))
    (Wb : Fin t → Fin u → Matrix n A (ZMod q)) (j : ℕ) (r : Fin m) :
    accum Γ H Wt Wb j r = Wt r + ∑ i ∈ univ.filter (fun i : Fin t => i.val < j),
      H (accum Γ H Wt Wb i) r • ∑ l, Γ r l • Wb i l := by
  induction j with
  | zero => simp [accum]
  | succ j ih =>
    rw [accum]; dsimp only
    split_ifs with h
    · have : univ.filter (fun i : Fin t => i.val < j + 1) =
          insert ⟨j, h⟩ (univ.filter (fun i : Fin t => i.val < j)) := by
        ext i; simp [Fin.ext_iff]; omega
      rw [this, sum_insert (by simp)]
      conv_lhs => rw [ih]
      abel
    · have : univ.filter (fun i : Fin t => i.val < j + 1) = univ.filter (fun i : Fin t => i.val < j) := by
        ext i; have := i.isLt; simp; omega
      rw [this, add_zero, ih]

/-- Verify: bounds on L, T; two-sided g, y sent
(I = the rows that carry an instance). -/
structure Verify (K : Matrix n κ (ZMod q)) (I : κ → Prop) (Γ : Fin m → Fin u → ℤ)
    (H : (Fin m → Matrix n A (ZMod q)) → Fin m → ℤ) (l : ℝ) (π : Pf q n κ A Rw m t u) : Prop where
  hL : ∀ w, ∑ r, ∑ a, |(π.Lt r w a : ℝ)| + ∑ j, ∑ c, ∑ a, |(π.Lb j c w a : ℝ)| ≤ l
  hT : ∀ x w, |(π.T x w : ℝ)| ≤ l
  V1 : ∀ r, accum Γ H π.Wt π.Wb t r = K * cM q (π.Z r)
  V1b : ∀ r x a, |π.Z r x a| ≤ t * u + 1
  V2 : ∀ j, ∑ c, π.Wb j c * (π.Wb j c)ᵀ = K * cM q (π.g j) * Kᵀ
  V2b : ∀ j x y, |π.g j x y| ≤ u * Fintype.card A
  V2d : ∀ j x, I x → 0 ≤ π.g j x x
  V2top : ∑ r, π.Wt r * (π.Wt r)ᵀ = K * cM q π.g0 * Kᵀ
  V2topb : ∀ x y, |π.g0 x y| ≤ m * Fintype.card A
  V2topd : ∀ x, I x → 0 ≤ π.g0 x x
  V3 : ∑ r, π.Wt r *ᵥ 1 + ∑ j, ∑ c, π.Wb j c *ᵥ 1 = K *ᵥ fun x => (π.y x : ZMod q)
  V3b : ∀ x, |π.y x| ≤ (m + t * u) * Fintype.card A
  V3d : ∀ x, I x → π.y x = π.g0 x x + ∑ j, π.g j x x
  V4 : ∑ r, π.Wt r * (cM q (π.Lt r))ᵀ + ∑ j, ∑ c, π.Wb j c * (cM q (π.Lb j c))ᵀ = K * cM q π.T

/-- The extracted vector is binary and satisfies L w = τ_i over Z. -/
def Good (P : ℕ) (s : n → ZMod q) (i : κ) (π : Pf q n κ A Rw m t u) : Prop :=
  (∀ r a, ext P ((s ᵥ* π.Wt r) a) = 0 ∨ ext P ((s ᵥ* π.Wt r) a) = 1) ∧
  (∀ j c a, ext P ((s ᵥ* π.Wb j c) a) = 0 ∨ ext P ((s ᵥ* π.Wb j c) a) = 1) ∧
  ∀ w, ∑ r, ∑ a, π.Lt r w a * ext P ((s ᵥ* π.Wt r) a) +
    ∑ j, ∑ c, ∑ a, π.Lb j c w a * ext P ((s ᵥ* π.Wb j c) a) = π.T i w

/-- Mode i with the two parameter conditions (C1) and (C2), for blocks of u sub-blocks; the page has u = 1. -/
structure Mode [DecidableEq κ] (P : ℕ) (K : Matrix n κ (ZMod q)) (s : n → ZMod q) (i : κ)
    (ν m t u l η : ℝ) : Prop where
  ex : ∃ (e kap : κ → ℤ) (χ k1 B DP Dq : ℝ),
    (∀ x, kap x = (if x = i then 1 else 0) + P * e x) ∧ (∀ x, |(e x : ℝ)| ≤ χ) ∧
    (s ᵥ* K = fun x => (kap x : ZMod q)) ∧ k1 = 1 + P * Fintype.card κ * χ ∧ B = k1 * √(u * ν) ∧
    DP = t * u + 1 + t * u * √ν ∧ Dq = k1 * (t * u + 1) + t * √u * B ∧
    u * ν * (2 * DP / η)^2 ≤ P ∧ m * ν * DP^2 + 2 * ((m + t * u) * ν) + 2 * l < P ∧
    u * ν * (2 * Dq / η)^2 ≤ q - B^2 ∧ m * ν * (Dq^2 + k1^2) + ((m + t * u) * ν + l) * (Dq + k1) < q

def fl {α β : Type*} (X : Fin m → Matrix β A α) : Matrix β (Fin m × A) α := Matrix.of fun x p => X p.1 x p.2

omit [Fintype n] [Fintype κ] in
lemma fl_mul {β γ : Type*} (X : Fin m → Matrix β A (ZMod q)) (Y : Fin m → Matrix γ A (ZMod q)) :
    fl X * (fl Y)ᵀ = ∑ r, X r * (Y r)ᵀ := by
  ext x y; simp [fl, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

omit [Fintype n] [Fintype κ] in
lemma fl_one {β : Type*} (X : Fin m → Matrix β A (ZMod q)) : fl X *ᵥ 1 = ∑ r, X r *ᵥ 1 := by
  ext x; simp [fl, mulVec, dotProduct, Fintype.sum_prod_type]

/-- **Soundness reduction**: Γ and challenges in {-1,0,1}, θ ∈ [1/4,1/3]. -/
theorem det {P : ℕ} [NeZero q] [NeZero P] [NeZero u] [DecidableEq κ] [Nonempty A]
    (K : Matrix n κ (ZMod q)) (s : n → ZMod q) (i : κ) (I : κ → Prop) (hI : I i) {l η θ : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hl0 : 0 ≤ l) (h4 : 1/4 ≤ θ) (h3 : θ ≤ 1/3)
    (md : Mode P K s i (Fintype.card A) m t u l η)
    (Γ : Fin m → Fin u → ℤ) (hΓ : ∀ r c, |Γ r c| ≤ 1)
    (H : (Fin m → Matrix n A (ZMod q)) → Fin m → ℤ) (hH : ∀ U r, |H U r| ≤ 1)
    (π : Pf q n κ A Rw m t u) (v : Verify K I Γ H l π) :
    Good P s i π ∨
    ∃ (j : Fin t) (a : A) (mul : ℤ) (y : Fin u → ℝ),
      (IsMul q P mul ∧ Expl P (fun c => (s ᵥ* π.Wb j c) a) y) ∧ (∃ c, θ ≤ |y c| ∧ |y c| ≤ 2 * θ) ∧
      ∀ r, ∃ z : ℤ, |mul * (((s ᵥ* accum Γ H π.Wt π.Wb j r) a).val : ℝ) / q
          + H (accum Γ H π.Wt π.Wb j) r * ∑ c, Γ r c * y c - z| ≤ η * θ + η / 8 := by
  classical
  obtain ⟨e, kap, χ, k1, B, DP, Dq, hk, he, hs, hk1, hB, hDP, hDq, c1, c2, c3, c4⟩ := md.ex
  let C : Fin t → Matrix (Fin m × A) (Fin u × A) ℤ := fun j =>
    Matrix.of fun p p' => if p.2 = p'.2 then H (accum Γ H π.Wt π.Wb j) p.1 * Γ p.1 p'.1 else 0
  have hU : ∀ S : Finset (Fin t), fl π.Wt + ∑ j ∈ S, fl (π.Wb j) * (cM q (C j))ᵀ =
      fl fun r => π.Wt r + ∑ j ∈ S, H (accum Γ H π.Wt π.Wb j) r • ∑ c, Γ r c • π.Wb j c := by
    intro S; ext x p
    simp only [fl, C, cM, Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.transpose_apply, Matrix.map_apply, Matrix.smul_apply, Fintype.sum_prod_type]
    simp [mul_comm, mul_sum, mul_left_comm, mul_assoc]
  have t0 : (0:ℝ) ≤ t * u := by positivity
  have u1 : (1:ℝ) ≤ u := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne u)
  have su : √(u:ℝ) * √(u * (Fintype.card A : ℝ)) = u * √(Fintype.card A : ℝ) := by
    rw [Real.sqrt_mul (by positivity), ← mul_assoc, Real.mul_self_sqrt (by positivity)]
  have main := sound (P := P) (R := Fin m × A) (A := Fin u × A) (ζ := t * u + 1) (ρ := √u) (η := η)
    (θ := θ) (l := l) (NA := u * Fintype.card A)
    (NR := m * Fintype.card A) (N := (m + t * u) * Fintype.card A) (DP := DP) (Dq := Dq)
    K s i e kap hk he hs hk1 (by simp) (by simp) (by ring) hB (by rw [hDP, su]; linarith)
    (by rw [hDq]; linarith)
    (by linarith) (Real.one_le_sqrt.2 u1) hη hη1 hl0 h4 h3 c1 c2 c3 c4 (fl π.Lt) (fun j => fl (π.Lb j)) π.T
    (fun w => by simpa [fl, Fintype.sum_prod_type] using v.hL w) v.hT C
    (fun j p => by
      rw [Real.sq_sqrt (by positivity), Fintype.sum_prod_type]
      refine le_trans (sum_le_sum (g := fun _ => 1) fun c _ => ?_) (by simp)
      have h1 : |(H (accum Γ H π.Wt π.Wb j) p.1 : ℝ)| ≤ 1 := by exact_mod_cast hH _ _
      have h2 : |(Γ p.1 c : ℝ)| ≤ 1 := by exact_mod_cast hΓ _ _
      simpa [C] using mul_le_one₀ h1 (abs_nonneg _) h2)
    (fl π.Wt) (fun j => fl (π.Wb j)) π.g0 π.g (fl π.Z) π.y I hI
    { V1 := by
        rw [hU]; ext x p
        have := congrFun (congrFun (v.V1 p.1) x) p.2
        rw [accum_eq] at this
        simpa [fl, cM, Matrix.mul_apply] using this
      V1b := fun x p => by exact_mod_cast v.V1b p.1 x p.2
      V2 := fun j => by rw [fl_mul]; exact v.V2 j
      V2b := fun j x y => by simpa using v.V2b j x y
      V2d := v.V2d
      V2top := by rw [fl_mul]; exact v.V2top
      V2topb := fun x y => by simpa using v.V2topb x y
      V2topd := v.V2topd
      V3 := by simp only [fl_one]; exact v.V3
      V3b := fun x => by have := v.V3b x; simp; linarith
      V3d := v.V3d
      V4 := by
        rw [← v.V4, ← fl_mul]
        simp only [← fl_mul]; rfl }
  have fv : ∀ (X : Fin m → Matrix n A (ZMod q)) p, (s ᵥ* fl X) p = (s ᵥ* X p.1) p.2 := fun _ _ => rfl
  rcases main with ⟨h1, h2, h3⟩ | ⟨j, a, mul, y, h1, h2, h3, h4⟩
  · left
    refine ⟨fun r a => h1 (r, a), fun j c a => h2 j (c, a), fun w => ?_⟩
    have := h3 w
    simp only [Fintype.sum_prod_type] at this
    exact this
  · right
    refine ⟨j, a.2, mul, fun c => y (c, a.2), ⟨h1.1, h1.2.imp fun x hx => hx.imp fun e he =>
      ⟨he.1, he.2.imp (fun h c => h (c, a.2)) (fun h c => h (c, a.2))⟩⟩, ⟨a.1, h2, h3⟩, fun r => ?_⟩
    obtain ⟨z, hz⟩ := h4 (r, a.2)
    refine ⟨z, ?_⟩
    rw [hU, fv] at hz
    rw [accum_eq Γ H π.Wt π.Wb j r]
    simpa [C, Fintype.sum_prod_type, mul_sum, mul_assoc] using hz

omit [Fintype n] in
/-- **Perfect completeness**: entries in {-1,0,1},
instance rows binary, w L^T = T. -/
theorem complete (K : Matrix n κ (ZMod q)) (I : κ → Prop) (Γ : Fin m → Fin u → ℤ) (hΓ : ∀ r c, |Γ r c| ≤ 1)
    (H : (Fin m → Matrix n A (ZMod q)) → Fin m → ℤ) (hH : ∀ U r, |H U r| ≤ 1) (l : ℝ)
    (Lt : Fin m → Matrix Rw A ℤ) (Lb : Fin t → Fin u → Matrix Rw A ℤ) (T : Matrix κ Rw ℤ)
    (wt : Fin m → Matrix κ A ℤ) (wb : Fin t → Fin u → Matrix κ A ℤ)
    (hL : ∀ w, ∑ r, ∑ a, |(Lt r w a : ℝ)| + ∑ j, ∑ c, ∑ a, |(Lb j c w a : ℝ)| ≤ l)
    (hT : ∀ x w, |(T x w : ℝ)| ≤ l)
    (at' : ∀ r x a, |wt r x a| ≤ 1) (ab : ∀ j c x a, |wb j c x a| ≤ 1)
    (bt : ∀ r x a, I x → wt r x a = 0 ∨ wt r x a = 1)
    (bb : ∀ j c x a, I x → wb j c x a = 0 ∨ wb j c x a = 1)
    (hw : ∀ x w, ∑ r, ∑ a, Lt r w a * wt r x a + ∑ j, ∑ c, ∑ a, Lb j c w a * wb j c x a = T x w) :
    Verify K I Γ H l ⟨Lt, Lb, T, fun r => K * cM q (wt r), fun j c => K * cM q (wb j c),
      ∑ r, wt r * (wt r)ᵀ, fun j => ∑ c, wb j c * (wb j c)ᵀ,
      fun r => wt r + ∑ j : Fin t,
        H (accum Γ H (fun r => K * cM q (wt r)) (fun j c => K * cM q (wb j c)) j) r • ∑ c, Γ r c • wb j c,
      fun x => ∑ r, ∑ a, wt r x a + ∑ j, ∑ c, ∑ a, wb j c x a⟩ := by
  have sb : ∀ {k : ℕ} (f : Fin k → ℤ) (b : ℤ), (∀ x, |f x| ≤ b) → |∑ x, f x| ≤ k * b := fun f b h =>
    le_trans (abs_sum_le_sum_abs _ _) (le_trans (sum_le_sum fun x _ => h x) (by simp))
  have sa : ∀ (f : A → ℤ), (∀ x, |f x| ≤ 1) → |∑ x, f x| ≤ Fintype.card A := fun f h =>
    le_trans (abs_sum_le_sum_abs _ _) (le_trans (sum_le_sum fun x _ => h x) (by simp))
  have m1 : ∀ a b : ℤ, |a| ≤ 1 → |b| ≤ 1 → |a * b| ≤ 1 := fun a b h1 h2 => by
    rw [abs_mul]; exact mul_le_one₀ h1 (abs_nonneg _) h2
  have cmul' : ∀ (X Y : Matrix κ A ℤ), cM q X * (cM q Y)ᵀ = cM q (X * Yᵀ) := by
    intro X Y; ext x y; simp [cM, Matrix.mul_apply]
  have gr : ∀ X : Matrix κ A ℤ, K * cM q X * (K * cM q X)ᵀ = K * cM q (X * Xᵀ) * Kᵀ := by
    intro X; rw [transpose_mul, ← cmul']; simp only [Matrix.mul_assoc]
  have grs : ∀ {k : ℕ} (X : Fin k → Matrix κ A ℤ),
      ∑ r, K * cM q (X r) * (K * cM q (X r))ᵀ = K * cM q (∑ r, X r * (X r)ᵀ) * Kᵀ := by
    intro k X
    simp only [gr, ← Matrix.sum_mul, ← Matrix.mul_sum]
    congr 2; ext x y; simp [cM, Matrix.sum_apply]
  have gb : ∀ {k : ℕ} (X : Fin k → Matrix κ A ℤ), (∀ r x a, |X r x a| ≤ 1) → ∀ x y,
      |(∑ r, X r * (X r)ᵀ) x y| ≤ k * Fintype.card A := by
    intro k X hX x y
    simp only [Matrix.sum_apply, Matrix.mul_apply, transpose_apply]
    exact sb _ _ fun r => sa _ fun a => m1 _ _ (hX _ _ _) (hX _ _ _)
  have gd : ∀ {k : ℕ} (X : Fin k → Matrix κ A ℤ) x, 0 ≤ (∑ r, X r * (X r)ᵀ) x x := by
    intro k X x
    simp only [Matrix.sum_apply, Matrix.mul_apply, transpose_apply]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _
  have dg : ∀ {k : ℕ} (X : Fin k → Matrix κ A ℤ) x, (∀ r a, X r x a = 0 ∨ X r x a = 1) →
      ∑ r, ∑ a, X r x a = (∑ r, X r * (X r)ᵀ) x x := by
    intro k X x hX
    simp only [Matrix.sum_apply, Matrix.mul_apply, transpose_apply]
    exact sum_congr rfl fun r _ => sum_congr rfl fun a _ => by rcases hX r a with h | h <;> simp [h]
  refine ⟨hL, hT, fun r => ?_, fun r x a => ?_, fun j => grs _, fun j => gb _ (ab j), fun j x _ => gd _ x,
    grs _, gb _ at', fun x _ => gd _ x, ?_, fun x => ?_, fun x hx => ?_, ?_⟩
  · dsimp only
    rw [accum_eq]
    simp only [Fin.is_lt, filter_true, ← Matrix.mul_smul, ← Matrix.mul_sum, ← Matrix.mul_add]
    congr 1; ext x a; simp [cM, Matrix.sum_apply]
  · simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine le_trans (abs_add_le _ _) ?_
    rw [add_comm]
    refine add_le_add (sb _ _ fun j => ?_) (at' _ _ _)
    rw [mul_sum]
    exact le_trans (sb _ 1 fun c => m1 _ _ (hH _ _) (m1 _ _ (hΓ _ _) (ab _ _ _ _))) (by simp)
  · simp only [← mulVec_mulVec, ← mulVec_sum, ← mulVec_add]
    congr 1; ext x
    simp [cM, mulVec, dotProduct]
  · have h1 := sb (fun r => ∑ a, wt r x a) _ fun r => sa _ fun a => at' r x a
    have h2 := sb (fun j => ∑ c, ∑ a, wb j c x a) _ fun j => sb _ _ fun c => sa _ fun a => ab j c x a
    exact le_trans (abs_add_le _ _) (by linarith)
  · dsimp only
    rw [dg wt x fun r a => bt r x a hx]
    congr 1
    exact sum_congr rfl fun j _ => dg (wb j) x fun c a => bb j c x a hx
  · simp only [Matrix.mul_assoc, ← Matrix.mul_sum, ← Matrix.mul_add]
    congr 1; ext x w
    have := congrArg (Int.cast : ℤ → ZMod q) (hw x w)
    simp only [cM, Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, transpose_apply, Matrix.map_apply]
    rw [← this]; push_cast; simp only [mul_comm]
end Block

section EndToEnd
open CoinlessHash
variable {q : ℕ} {n κ A Rw : Type*} [Fintype n] [Fintype κ] [Fintype A] {m t u : ℕ}

/-- bits(U): binary digits of every entry of the accumulators. -/
def bits (k : ℕ) (U : Fin m → Matrix n A (ZMod q)) (p : (Fin m × A) × n × Fin k) : ℤ :=
  (((U p.1.1 p.2.1 p.1.2).val / 2 ^ p.2.2.val % 2 : ℕ) : ℤ)

lemma digits (x k : ℕ) : x % 2^k = ∑ d : Fin k, 2^d.val * (x / 2^d.val % 2) := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih => rw [Fin.sum_univ_castSucc, Nat.mod_pow_succ, ih]; simp

/-- Index set of the hashed bits. -/
abbrev Ix (m : ℕ) (A n : Type*) (k : ℕ) := (Fin m × A) × n × Fin k

/-- H(U) = dec(Hk bits(U) + b), dec any rounding of the torus. -/
def hash (dec : T → ℤ) {q' : ℕ} (k : ℕ) (Hk : Matrix (Fin m) (Ix m A n k) (ZMod q')) (b : Fin m → ZMod q')
    (U : Fin m → Matrix n A (ZMod q)) (r : Fin m) : ℤ :=
  dec (pt ((Hk.mulVec (fun p => (bits k U p : ZMod q')) + b) r))

open Classical in
def fr (k : ℕ) (s : n → ZMod q) (γ : ℤ × A) : Matrix (Fin m) ((Fin m × A) × n × Fin k) ℝ :=
  Matrix.of fun r p => if p.1 = (r, γ.2) then
    Int.fract ((γ.1 * ((s p.2.1).val : ℤ) * ((2:ℤ) ^ p.2.2.val : ℤ) : ℝ) / q) else 0

/-- The payload F_γ. -/
def pay (q' k : ℕ) (s : n → ZMod q) (γ : ℤ × A) : Matrix (Fin m) ((Fin m × A) × n × Fin k) ℤ :=
  Matrix.of fun r p => round (q' * fr k s γ r p)

open Classical in
/-- Uniform probability on a finite type. -/
def pr {α : Type*} [Fintype α] (p : α → Prop) : ℝ := ((univ.filter p).card : ℝ) / Fintype.card α

open Classical in
/-- The set of guesses γ = (mul, a). -/
def Gam (q P : ℕ) (A : Type*) [Fintype A] : Finset (ℤ × A) :=
  ((range (Nat.clog 2 q)).image (fun x => (2:ℤ)^x) ∪
    (range (Nat.clog 2 P)).image (fun x => round ((2:ℝ)^x * q / P))) ×ˢ univ

lemma Gam_card (q P : ℕ) : (Gam q P A).card ≤ (Nat.clog 2 q + Nat.clog 2 P) * Fintype.card A := by
  classical
  unfold Gam
  rw [card_product, card_univ]
  gcongr
  refine le_trans (card_union_le _ _) (add_le_add ?_ ?_) <;>
    exact le_trans card_image_le (by simp)

lemma mem_Gam {q P : ℕ} {mul : ℤ} (h : IsMul q P mul) (a : A) : (mul, a) ∈ Gam q P A := by
  unfold Gam
  simp only [mem_product, mem_union, mem_image, mem_range, mem_univ, and_true]
  rcases h with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · exact Or.inl ⟨x, (Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by exact_mod_cast hx), rfl⟩
  · exact Or.inr ⟨x, (Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by exact_mod_cast hx), by simp⟩

lemma fr_read [NeZero q] (k : ℕ) (hk : q ≤ 2^k) (s : n → ZMod q) (γ : ℤ × A)
    (U : Fin m → Matrix n A (ZMod q)) (r : Fin m) :
    ((∑ p, fr k s γ r p * bits k U p : ℝ) : T) = ((γ.1 * (((s ᵥ* U r) γ.2).val : ℝ) / q : ℝ) : T) := by
  classical
  have e : (∑ p, fr k s γ r p * bits k U p : ℝ) = ∑ i : n × Fin k,
      Int.fract ((γ.1 * ((s i.1).val : ℤ) * ((2:ℤ) ^ i.2.val : ℤ) : ℝ) / q) * bits k U ((r, γ.2), i) := by
    rw [Fintype.sum_prod_type, sum_eq_single (r, γ.2)]
    · simp [fr]
    · intro b _ hb; simp [fr, hb]
    · simp
  rw [e, payload q γ.1 (fun x => ((s x).val : ℤ)) (fun x => ((U r x γ.2).val : ℤ)) (fun d : Fin k => (2:ℤ)^d.val)
    (fun i => bits k U ((r, γ.2), i)) (fun x => by
      have := digits (U r x γ.2).val k
      rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (ZMod.val_lt _) hk)] at this
      unfold bits; exact_mod_cast this)]
  have hm : ((((s ᵥ* U r) γ.2).val : ℕ) : ℤ) ≡ ∑ x, ((s x).val : ℤ) * ((U r x γ.2).val : ℤ) [ZMOD q] := by
    rw [← ZMod.intCast_eq_intCast_iff]; simp [vecMul, dotProduct]
  obtain ⟨d, hd⟩ := hm.dvd
  have q0 : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have : ((γ.1 * ∑ x, ((s x).val : ℤ) * ((U r x γ.2).val : ℤ) : ℤ) : ℝ) / q =
      γ.1 * (((s ᵥ* U r) γ.2).val : ℝ) / q + ((γ.1 * d : ℤ) : ℝ) := by
    rw [show (∑ x, ((s x).val : ℤ) * ((U r x γ.2).val : ℤ)) = (((s ᵥ* U r) γ.2).val : ℤ) + q * d by linarith]
    rw [Int.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    field_simp
  rw [this, AddCircle.coe_add, coe_int, add_zero]

/-- The event E_γ (reads s, the code and the proof; not S); Y is the set of admissible defects. -/
def Ev (P : ℕ) (Y : (Fin u → ℝ) → Prop) (s : n → ZMod q) (η : ℝ) (γ : ℤ × A) (Γ : Fin m → Fin u → ℤ)
    (H : (Fin m → Matrix n A (ZMod q)) → Fin m → ℤ) (π : Pf q n κ A Rw m t u) : Prop :=
  ∃ (j : Fin t) (y : Fin u → ℝ), Expl P (fun c => (s ᵥ* π.Wb j c) γ.2) y ∧ Y y ∧ ∀ r, ∃ z : ℤ,
    |γ.1 * (((s ᵥ* accum Γ H π.Wt π.Wb j r) γ.2).val : ℝ) / q +
      H (accum Γ H π.Wt π.Wb j) r * ∑ c, Γ r c * y c - z| ≤ η / 2

/-- Uniform average. -/
def avg {α : Type*} [Fintype α] (f : α → ℝ) : ℝ := (∑ x, f x) / Fintype.card α

/-- A prover is ANY kernel from keys (M, b) to finitely many outputs: classical, randomised or quantum. -/
structure Prover (Mx Bt Pi Cn : Type*) [Fintype Cn] where
  w : Mx → Bt → Cn → ℝ
  out : Cn → Pi
  w0 : ∀ M b c, 0 ≤ w M b c
  w1 : ∀ M b, ∑ c, w M b c = 1

open Classical in
/-- Probability that the prover's output on key (M, b) satisfies p. -/
def Prover.P {Mx Bt Pi Cn : Type*} [Fintype Cn] (adv : Prover Mx Bt Pi Cn) (p : Mx → Bt → Pi → Prop)
    (M : Mx) (b : Bt) : ℝ := ∑ c, adv.w M b c * if p M b (adv.out c) then 1 else 0

/-- The LWE hop as a hypothesis: the test D tells uniform from the law (wt, M) with SIGNED advantage ≤ δ
(so the bound can be averaged over K and s). -/
def Hop {Mx Bt Ω : Type*} [Fintype Mx] [Fintype Bt] [Fintype Ω] (wt : Ω → ℝ) (M : Ω → Mx) (δ : ℝ)
    (D : Mx → Bt → ℝ) : Prop :=
  avg (fun x => avg (D x)) ≤ δ + ∑ ω, wt ω * avg (D (M ω))

lemma glue {Mx Bt Ω G Pi Cn : Type*} [AddCommGroup Mx] [Fintype Mx] [Fintype Bt] [Fintype Ω] [Fintype Cn]
    (wt : Ω → ℝ) (w0 : ∀ ω, 0 ≤ wt ω) (w1 : ∑ ω, wt ω = 1) (M : Ω → Mx) (δ : G → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (Γs : Finset G) (N : ℕ) (hN : Γs.card ≤ N) (F : G → Mx) (adv : Prover Mx Bt Pi Cn)
    (Win : Mx → Bt → Pi → Prop) (E : G → Mx → Bt → Pi → Prop)
    (cover : ∀ x b π, Win x b π → ∃ γ ∈ Γs, E γ x b π)
    (hop : ∀ γ ∈ Γs, Hop wt M (δ γ) (fun x b => adv.P (E γ) (x + F γ) b))
    (rare : ∀ γ ω, pr (fun b => ∃ π, E γ (M ω + F γ) b π) ≤ ε) :
    avg (fun x => avg (adv.P Win x)) ≤ ∑ γ ∈ Γs, δ γ + N * ε := by
  classical
  have each : ∀ γ ∈ Γs, avg (fun x => avg (adv.P (E γ) x)) ≤ δ γ + ε := by
    intro γ hγ
    refine le_trans (le_of_eq ?_) ((hop γ hγ).trans ?_)
    · unfold avg
      congr 1
      exact (Equiv.sum_comp (Equiv.addRight (F γ)) fun x => (∑ b, adv.P (E γ) x b) / Fintype.card Bt).symm
    · gcongr
      calc _ ≤ ∑ ω, wt ω * ε := sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
            (le_trans ?_ (rare γ ω)) (w0 ω)
        _ = ε := by rw [← sum_mul, w1, one_mul]
      unfold avg pr
      gcongr
      rw [card_filter, Nat.cast_sum]
      refine sum_le_sum fun b _ => ?_
      unfold Prover.P
      split_ifs with h
      · rw [Nat.cast_one, ← adv.w1 (M ω + F γ) b]
        refine sum_le_sum fun c _ => ?_
        have := adv.w0 (M ω + F γ) b c
        split_ifs <;> simp [this, adv.w1]
      · push Not at h; simp [h]
  have pt : ∀ x b, adv.P Win x b ≤ ∑ γ ∈ Γs, adv.P (E γ) x b := by
    intro x b
    unfold Prover.P
    rw [sum_comm]
    refine sum_le_sum fun c _ => ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (adv.w0 _ _ _)
    split_ifs with h
    · obtain ⟨γ, hγ, he⟩ := cover _ _ _ h
      refine le_trans ?_ (single_le_sum (f := fun γ => if E γ x b (adv.out c) then (1:ℝ) else 0)
        (fun _ _ => by positivity) hγ)
      simp [he]
    · positivity
  calc _ ≤ ∑ γ ∈ Γs, avg (fun x => avg (adv.P (E γ) x)) := by
        unfold avg
        simp only [← sum_div]
        gcongr
        refine le_trans (sum_le_sum fun x _ => sum_le_sum fun b _ => pt x b) (le_of_eq ?_)
        rw [sum_comm (s := Γs)]
        exact sum_congr rfl fun x _ => sum_comm
    _ ≤ ∑ γ ∈ Γs, (δ γ + ε) := sum_le_sum each
    _ ≤ _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul]; gcongr

omit [Fintype n] [Fintype A] in
lemma bits01 (k : ℕ) (U : Fin m → Matrix n A (ZMod q)) (p) : bits k U p = 0 ∨ bits k U p = 1 := by
  unfold bits; omega

/-- **Extraction in Theorem 2(a)**: u = 1, and the hash is the top bit. -/
theorem thm_binary {P q' n' : ℕ} [NeZero q] [NeZero P] [NeZero q']
    [DecidableEq κ] [DecidableEq n] [DecidableEq A] [Nonempty A] (k : ℕ) (hk : q ≤ 2^k)
    [Nonempty (Ix m A n k)]
    (K : Matrix n κ (ZMod q)) (s : n → ZMod q) (i : κ) (I : κ → Prop) (hI : I i) {l η χ' : ℝ} (δ : ℤ × A → ℝ)
    (hη : 0 < η) (hη1 : η ≤ 1) (hl0 : 0 ≤ l) (hχ : 0 ≤ χ')
    (md : Mode P K s i (Fintype.card A) m t (1:ℕ) l η)
    (hErr : 3 * Fintype.card (Ix m A n k) * (χ' + 1) ≤ q' * η)
    {Ω : Type*} [Fintype Ω] (wt : Ω → ℝ) (w0 : ∀ ω, 0 ≤ wt ω) (w1 : ∑ ω, wt ω = 1)
    (S : Ω → Matrix (Fin m) (Fin n') (ZMod q')) (A' : Ω → Matrix (Fin n') (Ix m A n k) (ZMod q'))
    (E : Ω → Matrix (Fin m) (Ix m A n k) ℤ) (hE : ∀ ω r p, |(E ω r p : ℝ)| ≤ χ')
    {Cn : Type*} [Fintype Cn] (adv : Prover (Matrix (Fin m) (Ix m A n k) (ZMod q'))
      (Fin m → ZMod q') (Pf q n κ A Rw m t 1) Cn)
    (hLWE : ∀ γ ∈ Gam q P A, Hop wt (fun ω => S ω * A' ω + cM q' (E ω)) (δ γ) fun M b =>
      adv.P (fun M b π => Ev P (fun y => 1/3 ≤ |y 0| ∧ |y 0| ≤ 2/3) s η γ (fun _ _ => 1)
        (hash round2 k M b) π) (M + cM q' (pay q' k s γ)) b) :
    avg (fun M => avg (adv.P (fun M b π =>
      Verify K I (fun _ _ => 1) (hash round2 k M b) l π ∧ ¬ Good P s i π) M))
      ≤ ∑ γ ∈ Gam q P A, δ γ + ((Nat.clog 2 q + Nat.clog 2 P) * Fintype.card A : ℕ) *
        (2 * (q' : ℝ) ^ n' * (2/3 + 2 * η) ^ m) := by
  classical
  refine glue wt w0 w1 _ δ (by positivity) (Gam q P A) _ (Gam_card q P) (fun γ => cM q' (pay q' k s γ))
    adv _ _ (fun M w π hx => ?_) hLWE (fun γ ω => ?_)
  · obtain ⟨j, a, mul, y, h1, ⟨c, h2, h3⟩, h4⟩ := (det K s i I hI (θ := 1/3) hη hη1 hl0 (by norm_num) le_rfl md _
      (fun r c => by simp) _
      (fun U r => by unfold hash; rcases round2_cases _ with h | h <;> rw [h.1] <;> simp) _ hx.1).resolve_left hx.2
    obtain rfl : c = 0 := Subsingleton.elim _ _
    exact ⟨(mul, a), mem_Gam h1.1 a, j, y, h1.2, ⟨h2, by linarith⟩, fun r => (h4 r).imp fun z hz => by linarith⟩
  · have key := fewKeys q' m n' (S ω) (A' ω) (E ω) (pay q' k s γ) (fr k s γ) χ' η hχ (hE ω)
      (fun r p => by rw [abs_sub_comm]; exact abs_sub_round _) hErr
    unfold pr
    rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
    refine le_trans (le_trans ?_ key) (by simp)
    refine Nat.cast_le.2 (card_le_card fun w hw => ?_)
    simp only [mem_filter] at hw ⊢
    obtain ⟨-, π, j, y, -, ⟨y1, y2⟩, h⟩ := hw
    generalize accum _ _ _ _ (j:ℕ) = U at h
    obtain ⟨y', a1, a2, a3⟩ : ∃ y' : ℝ, 1/3 ≤ y' ∧ y' ≤ 2/3 ∧ (y' : T) = (y 0 : T) := by
      rcases le_or_gt 0 (y 0) with hy | hy
      · rw [abs_of_nonneg hy] at y1 y2; exact ⟨y 0, y1, y2, rfl⟩
      · rw [abs_of_neg hy] at y1 y2
        exact ⟨y 0 + 1, by linarith, by linarith, by simp⟩
    refine ⟨mem_univ _, bits k U, y', bits01 k U, a1, a2, fun r => ?_⟩
    rw [fr_read k hk, a3, ← AddCircle.coe_zsmul, ← AddCircle.coe_add, near_iff, zsmul_eq_mul]
    obtain ⟨z, hz⟩ := h r
    refine ⟨z, le_trans (le_of_eq ?_) hz⟩
    congr 2
    simp only [Fin.sum_univ_one, Int.cast_one, one_mul]
    rfl

end EndToEnd
section Hybrid
variable {σ α V : Type*} [Fintype σ] [Fintype α] {m : ℕ}

lemma resample (p : σ → ℝ) (p1 : ∑ s, p s = 1) (i : Fin m) (F : (Fin m → σ) → ℝ) :
    ∑ s, p s * ∑ f : Fin m → σ, (∏ r, p (f r)) * F (Function.update f i s) =
      ∑ f : Fin m → σ, (∏ r, p (f r)) * F f := by
  classical
  let sw : σ × (Fin m → σ) → σ × (Fin m → σ) := fun x => (x.2 i, Function.update x.2 i x.1)
  have inv : Function.Involutive sw := fun x => by simp [sw]
  calc _ = ∑ x : σ × (Fin m → σ), p x.1 * ((∏ r, p (x.2 r)) * F (Function.update x.2 i x.1)) := by
        rw [Fintype.sum_prod_type]; simp only [mul_sum]
    _ = ∑ x : σ × (Fin m → σ), p x.1 * ((∏ r, p (x.2 r)) * F x.2) := by
        refine Fintype.sum_bijective sw inv.bijective _ _ fun x => ?_
        simp only [sw]
        rw [← mul_assoc, ← mul_assoc, ← mul_prod_erase univ _ (mem_univ i),
          ← mul_prod_erase univ (fun r => p (Function.update x.2 i x.1 r)) (mem_univ i)]
        have : ∏ r ∈ univ.erase i, p (Function.update x.2 i x.1 r) = ∏ r ∈ univ.erase i, p (x.2 r) :=
          prod_congr rfl fun r hr => by rw [Function.update_of_ne (ne_of_mem_erase hr)]
        rw [this, Function.update_self]; ring
    _ = _ := by rw [Fintype.sum_prod_type]; simp only [← mul_sum]; rw [← sum_mul, p1, one_mul]

/-- The i-th reduction: on (A, v) sample rows < i planted under A, rows > i real, put v in row i. -/
noncomputable def red (p : σ → ℝ) (g0 : σ → V) (g1 : α → σ → V) (D : (Fin m → V) → ℝ) (i : Fin m)
    (a : α) (v : V) : ℝ :=
  ∑ f : Fin m → σ, (∏ r, p (f r)) *
    D (Function.update (fun r => if r.val < i.val then g1 a (f r) else g0 (f r)) i v)

/-- **Row hybrid**: m independent rows with a common A; δ = m ε. -/
theorem row_hybrid (w : α → ℝ) (p : σ → ℝ) (p1 : ∑ s, p s = 1) (g0 : σ → V) (g1 : α → σ → V)
    (D : (Fin m → V) → ℝ) (ε : ℝ)
    (h : ∀ i, ∑ a, w a * ∑ s, p s * red p g0 g1 D i a (g0 s) ≤
      ε + ∑ a, w a * ∑ s, p s * red p g0 g1 D i a (g1 a s)) :
    ∑ a, w a * ∑ f : Fin m → σ, (∏ r, p (f r)) * D (fun r => g0 (f r)) ≤
      m * ε + ∑ a, w a * ∑ f : Fin m → σ, (∏ r, p (f r)) * D (fun r => g1 a (f r)) := by
  let Hy : ℕ → ℝ := fun k => ∑ a, w a * ∑ f : Fin m → σ, (∏ r, p (f r)) *
    D (fun r => if r.val < k then g1 a (f r) else g0 (f r))
  have step : ∀ i : Fin m, Hy i ≤ ε + Hy (i + 1) := by
    intro i
    convert h i using 1
    · refine sum_congr rfl fun a _ => ?_
      rw [← resample p p1 i]
      congr 1
      refine sum_congr rfl fun s _ => ?_
      unfold red
      congr 1
      refine sum_congr rfl fun f _ => ?_
      congr 2; ext r
      by_cases e : r = i
      · subst e; simp
      · simp [Function.update_of_ne e]
    · congr 1
      refine sum_congr rfl fun a _ => ?_
      rw [← resample p p1 i]
      congr 1
      refine sum_congr rfl fun s _ => ?_
      unfold red
      congr 1
      refine sum_congr rfl fun f _ => ?_
      congr 2; ext r
      by_cases e : r = i
      · subst e; simp
      · have : r.val < i.val + 1 ↔ r.val < i.val := by
          have : r.val ≠ i.val := fun h => e (Fin.ext h)
          omega
        simp only [Function.update_of_ne e, this]
  have tel : ∀ k, k ≤ m → Hy 0 ≤ k * ε + Hy k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have := step ⟨k, hk⟩
      have := ih (by omega)
      push_cast; dsimp only at *; linarith
  simpa [Hy] using tel m le_rfl

lemma prod_one {τ : Type*} [Fintype τ] (p : τ → ℝ) (p1 : ∑ s, p s = 1) :
    ∑ f : Fin m → τ, ∏ r, p (f r) = 1 := by
  classical
  have := Finset.prod_univ_sum (fun _ : Fin m => (univ : Finset τ)) (fun _ s => p s)
  simp only [Fintype.piFinset_univ, p1, prod_const_one] at this
  exact this.symm

/-- The form of the hypothesis hLWE of the end-to-end theorems: uniform matrix versus rows g a t (= s A' + e, t = (s, e) of law pt,
a = A' of law w); Ω = α × (Fin m → τ) with the product weight.  Hypothesis: single-row LWE against red i. -/
theorem row_hybrid_uniform {τ : Type*} [Fintype τ] [Fintype V] [Nonempty V]
    (w : α → ℝ) (w1 : ∑ a, w a = 1) (pt : τ → ℝ) (p1 : ∑ t, pt t = 1) (g : α → τ → V)
    (D : (Fin m → V) → ℝ) (ε : ℝ)
    (h : ∀ i, let R := red (fun s : V × τ => (Fintype.card V : ℝ)⁻¹ * pt s.2) Prod.fst (fun a s => g a s.2) D i
      ∑ a, w a * ((∑ v, R a v) / Fintype.card V) ≤ ε + ∑ a, w a * ∑ t, pt t * R a (g a t)) :
    (∑ M, D M) / Fintype.card (Fin m → V) ≤
      m * ε + ∑ ω : α × (Fin m → τ), (w ω.1 * ∏ r, pt (ω.2 r)) * D (fun r => g ω.1 (ω.2 r)) := by
  classical
  have c0 : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have u1 : ∑ _v : V, (Fintype.card V : ℝ)⁻¹ = 1 := by simp
  have split : ∀ F : (Fin m → V) → (Fin m → τ) → ℝ,
      ∑ f : Fin m → V × τ, (∏ r, ((Fintype.card V : ℝ)⁻¹ * pt (f r).2)) * F (fun r => (f r).1) (fun r => (f r).2)
      = ∑ M, ∑ t : Fin m → τ, ((Fintype.card V : ℝ)⁻¹)^m * ((∏ r, pt (t r)) * F M t) := by
    intro F
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => V) (fun _ => τ)) _ _ fun f => ?_
    simp [prod_mul_distrib, mul_assoc, Equiv.arrowProdEquivProdArrow]
  have key := row_hybrid w (fun s : V × τ => (Fintype.card V : ℝ)⁻¹ * pt s.2)
    (by rw [Fintype.sum_prod_type]; simp only [← mul_sum, p1, mul_one, u1]) Prod.fst (fun a s => g a s.2) D ε
    (fun i => by
      have := h i
      dsimp only at this
      convert this using 1
      · refine sum_congr rfl fun a _ => ?_
        congr 1
        rw [Fintype.sum_prod_type, sum_div]
        refine sum_congr rfl fun v _ => ?_
        dsimp only
        rw [← sum_mul, ← mul_sum, p1]; field_simp
      · congr 1
        refine sum_congr rfl fun a _ => ?_
        congr 1
        rw [Fintype.sum_prod_type]
        simp only [mul_assoc, ← mul_sum]
        rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ c0, one_mul])
  convert key using 1
  · rw [← sum_mul, w1, one_mul, split (fun M _ => D M)]
    simp only [← mul_sum, ← sum_mul, prod_one pt p1]
    simp [div_eq_mul_inv, mul_comm]
  · congr 1
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [split (fun _ t => D (fun r => g a (t r)))]
    simp only [mul_assoc, ← mul_sum]
    congr 1
    simp
end Hybrid

/-- **δ = m ε'**: the hop follows from ONE-row LWE, (A', s A' + e) vs (A', uniform), against the m
explicit reductions red i built from the test D. -/
theorem hop_of_lwe {q' m n' : ℕ} [NeZero q'] {ι Bt τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Bt] [Fintype τ]
    (w : Matrix (Fin n') ι (ZMod q') → ℝ) (w1 : ∑ a, w a = 1) (pt : τ → ℝ) (p1 : ∑ x, pt x = 1)
    (sec : τ → Fin n' → ZMod q') (err : τ → ι → ℤ) (D : Matrix (Fin m) ι (ZMod q') → Bt → ℝ) (ε : ℝ)
    (h : ∀ i : Fin m,
      let R := red (fun s : (ι → ZMod q') × τ => (Fintype.card (ι → ZMod q') : ℝ)⁻¹ * pt s.2) Prod.fst
        (fun (a : Matrix (Fin n') ι (ZMod q')) s => sec s.2 ᵥ* a + fun p => (err s.2 p : ZMod q'))
        (fun M => avg (D M)) i
      ∑ a, w a * ((∑ v, R a v) / Fintype.card (ι → ZMod q')) ≤
        ε + ∑ a, w a * ∑ x, pt x * R a (sec x ᵥ* a + fun p => (err x p : ZMod q'))) :
    Hop (fun ω : Matrix (Fin n') ι (ZMod q') × (Fin m → τ) => w ω.1 * ∏ r, pt (ω.2 r))
      (fun ω => (Matrix.of fun r => sec (ω.2 r)) * ω.1 + cM q' (Matrix.of fun r => err (ω.2 r))) (m * ε) D := by
  unfold Hop
  exact row_hybrid_uniform w w1 pt p1 (fun a x => sec x ᵥ* a + fun p => (err x p : ZMod q'))
    (fun M => avg (D M)) ε h

/-- **Extraction in Theorem 2(a), from LWE for one row.** If each of the explicit reductions, one for every map γ
and row i, tells (A', s' A' + e) from (A', uniform) with advantage at most ε, extraction fails with probability at most
ν Π₀ (m ε + 2 q'^n' (2/3 + 2η)^m). -/
theorem extraction_of_lwe {q P q' n' m t : ℕ} [NeZero q] [NeZero P] [NeZero q']
    {n κ A Rw : Type*} [Fintype n] [Fintype κ] [Fintype A]
    [DecidableEq κ] [DecidableEq n] [DecidableEq A] [Nonempty A] (k : ℕ) (hk : q ≤ 2^k)
    [Nonempty (Ix m A n k)]
    (K : Matrix n κ (ZMod q)) (s : n → ZMod q) (i : κ) (I : κ → Prop) (hI : I i) {l η χ' ε : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hl0 : 0 ≤ l) (hχ : 0 ≤ χ') (hε : 0 ≤ ε)
    (md : Mode P K s i (Fintype.card A) m t (1:ℕ) l η)
    (hErr : 3 * Fintype.card (Ix m A n k) * (χ' + 1) ≤ q' * η)
    {τ : Type*} [Fintype τ] (w : Matrix (Fin n') (Ix m A n k) (ZMod q') → ℝ) (w0 : ∀ a, 0 ≤ w a) (w1 : ∑ a, w a = 1)
    (pt : τ → ℝ) (p0 : ∀ x, 0 ≤ pt x) (p1 : ∑ x, pt x = 1)
    (sec : τ → Fin n' → ZMod q') (err : τ → Ix m A n k → ℤ) (hE : ∀ x p, |(err x p : ℝ)| ≤ χ')
    {Cn : Type*} [Fintype Cn] (adv : Prover (Matrix (Fin m) (Ix m A n k) (ZMod q'))
      (Fin m → ZMod q') (Pf q n κ A Rw m t 1) Cn)
    (hLWE : ∀ γ ∈ Gam q P A, ∀ r : Fin m,
      let D := fun (M : Matrix (Fin m) (Ix m A n k) (ZMod q')) (b : Fin m → ZMod q') =>
        adv.P (fun M b π => Ev P (fun y => 1/3 ≤ |y 0| ∧ |y 0| ≤ 2/3) s η γ (fun _ _ => 1)
          (hash CoinlessHash.round2 k M b) π) (M + cM q' (pay q' k s γ)) b
      let R := red (fun x : (Ix m A n k → ZMod q') × τ => (Fintype.card (Ix m A n k → ZMod q') : ℝ)⁻¹ * pt x.2) Prod.fst
        (fun (a : Matrix (Fin n') (Ix m A n k) (ZMod q')) x => sec x.2 ᵥ* a + fun p => (err x.2 p : ZMod q'))
        (fun M => avg (D M)) r
      ∑ a, w a * ((∑ v, R a v) / Fintype.card (Ix m A n k → ZMod q')) ≤
        ε + ∑ a, w a * ∑ x, pt x * R a (sec x ᵥ* a + fun p => (err x p : ZMod q'))) :
    avg (fun M => avg (adv.P (fun M b π =>
      Verify K I (fun _ _ => 1) (hash CoinlessHash.round2 k M b) l π ∧ ¬ Good P s i π) M))
      ≤ ((Nat.clog 2 q + Nat.clog 2 P) * Fintype.card A : ℕ) *
        (m * ε + 2 * (q' : ℝ) ^ n' * (2/3 + 2 * η) ^ m) := by
  classical
  have key := thm_binary k hk K s i I hI (fun _ => m * ε) hη hη1 hl0 hχ md hErr
    (fun ω : Matrix (Fin n') (Ix m A n k) (ZMod q') × (Fin m → τ) => w ω.1 * ∏ r, pt (ω.2 r))
    (fun ω => mul_nonneg (w0 _) (prod_nonneg fun r _ => p0 _))
    (by rw [Fintype.sum_prod_type]; simp only [← mul_sum]; rw [← sum_mul, w1, one_mul]; exact prod_one pt p1)
    (fun ω => Matrix.of fun r => sec (ω.2 r)) (fun ω => ω.1) (fun ω => Matrix.of fun r => err (ω.2 r))
    (fun ω r p => hE _ _) adv (fun γ hγ => hop_of_lwe w w1 pt p1 sec err _ ε (hLWE γ hγ))
  refine key.trans ?_
  rw [sum_const, nsmul_eq_mul, mul_add]
  gcongr
  exact_mod_cast Gam_card q P

/-- Mode hiding, the only use of gcd(P,q) = 1: v ↦ P v + e_i permutes Z_q^k (uniform stays uniform), s ↦ P s
permutes secrets, and an LWE row s A + e is sent to (P s) A + (e_i + P e). -/
theorem mode_map {q P : ℕ} (h : Nat.Coprime P q) {n κ : Type*} [Fintype n] (ei : κ → ZMod q) :
    Function.Bijective (fun v : κ → ZMod q => (P : ZMod q) • v + ei) ∧
    Function.Bijective (fun s : n → ZMod q => (P : ZMod q) • s) ∧
    ∀ (A : Matrix n κ (ZMod q)) s e, (P : ZMod q) • (s ᵥ* A + e) + ei =
      ((P : ZMod q) • s) ᵥ* A + (ei + (P : ZMod q) • e) := by
  have u := (ZMod.unitOfCoprime P h).isUnit
  rw [ZMod.coe_unitOfCoprime] at u
  obtain ⟨w, hw⟩ := u
  rw [← hw]
  refine ⟨(Equiv.addRight ei).bijective.comp (MulAction.bijective w), MulAction.bijective w, fun A s e => ?_⟩
  rw [smul_add, smul_vecMul]; abel

section Instances
variable {q : ℕ} {κ A Rw : Type*} [Fintype κ] [Fintype A]

/-- What the extractor returns is a witness: a vector of bits that satisfies the statement in row i. -/
theorem good_witness {n : Type*} [Fintype n] {m t u : ℕ} (P : ℕ) (s : n → ZMod q) (i : κ) (π : Pf q n κ A Rw m t u)
    (h : Good P s i π) : ∃ (wt : Fin m → A → ℤ) (wb : Fin t → Fin u → A → ℤ),
      (∀ r a, wt r a = 0 ∨ wt r a = 1) ∧ (∀ j c a, wb j c a = 0 ∨ wb j c a = 1) ∧
      ∀ w, ∑ r, ∑ a, π.Lt r w a * wt r a + ∑ j, ∑ c, ∑ a, π.Lb j c w a * wb j c a = π.T i w :=
  ⟨_, _, h⟩

open Classical in
/-- Every function from keys to proofs is a prover, and the game counts the keys on which it wins. -/
def Prover.ofFun {Mx Bt Pi : Type*} [Fintype Mx] [Fintype Bt] (f : Mx → Bt → Pi) : Prover Mx Bt Pi (Mx × Bt) where
  w M b c := if c = (M, b) then 1 else 0
  out c := f c.1 c.2
  w0 M b c := by split_ifs <;> norm_num
  w1 M b := by simp

theorem Prover.ofFun_wins {Mx Bt Pi : Type*} [Fintype Mx] [Fintype Bt] (f : Mx → Bt → Pi) (p : Mx → Bt → Pi → Prop) :
    avg (fun M => avg ((Prover.ofFun f).P p M)) = pr fun x : Mx × Bt => p x.1 x.2 (f x.1 x.2) := by
  classical
  simp only [avg, pr, Prover.P, Prover.ofFun, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true, card_filter,
    Fintype.sum_prod_type, Fintype.card_prod, ← sum_div, div_div]
  push_cast
  rw [mul_comm]
  congr

/-- The matrix that TGen(i) makes: any rows Ab, and below them the row s' Ab + e_i + P e. -/
def tgen [DecidableEq κ] {n : Type*} [Fintype n] (P : ℕ) (Ab : Matrix n κ (ZMod q)) (s' : n → ZMod q) (e : κ → ℤ) (i : κ) :
    Matrix (n ⊕ Unit) κ (ZMod q) :=
  Matrix.fromRows Ab (Matrix.of fun _ x => (s' ᵥ* Ab) x + (((if x = i then 1 else 0) + P * e x : ℤ) : ZMod q))

/-- Under (C1) and (C2), every output of TGen(i) with noise at most β is in mode i, for the trapdoor (-s', 1). -/
theorem mode_of_tgen [DecidableEq κ] {n : Type*} [Fintype n] (P : ℕ) (Ab : Matrix n κ (ZMod q)) (s' : n → ZMod q)
    (e : κ → ℤ) (i : κ) (β ν m t l η k1 B Dp Dq : ℝ) (he : ∀ x, |(e x : ℝ)| ≤ β)
    (hk : k1 = 1 + P * Fintype.card κ * β) (hB : B = k1 * √ν) (hp : Dp = t + 1 + t * √ν) (hq : Dq = k1 * (t + 1) + t * B)
    (C1 : ν * (2 * Dp / η)^2 ≤ P ∧ m * ν * Dp^2 + 2 * ((m + t) * ν) + 2 * l < P)
    (C2 : ν * (2 * Dq / η)^2 ≤ q - B^2 ∧ m * ν * (Dq^2 + k1^2) + ((m + t) * ν + l) * (Dq + k1) < q) :
    Mode P (tgen P Ab s' e i) (Sum.elim (-s') fun _ => 1) i ν m t (1:ℕ) l η := by
  refine ⟨e, fun x => (if x = i then 1 else 0) + P * e x, β, k1, B, Dp, Dq, fun _ => rfl, he, ?_, hk, by simpa using hB,
    by simpa using hp, by simpa using hq, by simpa using C1.1, by simpa using C1.2, by simpa using C2.1, by simpa using C2.2⟩
  ext x
  simp [tgen, vecMul, dotProduct, Fintype.sum_sum_type]

set_option exponentiation.threshold 600 in
/-- The row for Theorem 2(a) in the page's table of sizes: k = 2^26, ν = 24296004000, t = 1088175, T = 379625062,
β = 2716, η = 1/96, q = 2^513 and p = 93·10^42 + 1. (C1) and (C2) hold, so every output of TGen is in mode i. -/
theorem table_mode [DecidableEq κ] {n : Type*} [Fintype n] (hq : q = 2^513) (hκ : Fintype.card κ = 2^26)
    (Ab : Matrix n κ (ZMod q)) (s' : n → ZMod q) (e : κ → ℤ) (i : κ) (he : ∀ x, |(e x : ℝ)| ≤ 2716) :
    Mode (93 * 10^42 + 1) (tgen (93 * 10^42 + 1) Ab s' e i) (Sum.elim (-s') fun _ => 1) i
      24296004000 1088175 379625062 (1:ℕ) 5 (1/96) := by
  have h0 : 0 ≤ √(24296004000 : ℝ) := Real.sqrt_nonneg _
  have h1 : √(24296004000 : ℝ) ≤ 155872 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  refine mode_of_tgen _ Ab s' e i 2716 _ _ _ _ _ _ _ _ _ he rfl rfl rfl rfl ?_ ?_
  all_goals generalize √(24296004000 : ℝ) = x at h0 h1
  · constructor
    · calc _ ≤ (24296004000 : ℝ) * (2 * (379625062 + 1 + 379625062 * 155872) / (1/96))^2 := by gcongr
        _ ≤ _ := by norm_num
    · calc _ ≤ (1088175 : ℝ) * 24296004000 * (379625062 + 1 + 379625062 * 155872)^2
            + 2 * ((1088175 + 379625062) * 24296004000) + 2 * 5 := by gcongr
        _ < _ := by norm_num
  · rw [hκ, show (q : ℝ) = 2^513 by exact_mod_cast hq]
    generalize hk : (1 + ((93 * 10^42 + 1 : ℕ) : ℝ) * ((2^26 : ℕ) : ℝ) * 2716) = k1
    have hk0 : 0 ≤ k1 := by rw [← hk]; positivity
    constructor
    · rw [le_sub_iff_add_le]
      calc _ ≤ (24296004000 : ℝ) * (2 * (k1 * (379625062 + 1) + 379625062 * (k1 * 155872)) / (1/96))^2 + (k1 * 155872)^2 := by
            gcongr
        _ ≤ _ := by rw [← hk]; norm_num
    · calc _ ≤ (1088175 : ℝ) * 24296004000 * ((k1 * (379625062 + 1) + 379625062 * (k1 * 155872))^2 + k1^2)
            + ((1088175 + 379625062) * 24296004000 + 5) * ((k1 * (379625062 + 1) + 379625062 * (k1 * 155872)) + k1) := by
            gcongr
        _ < _ := by rw [← hk]; norm_num

lemma stat_le (N Q n t lam : ℕ) (h : N * (2 * Q ^ n * 11 ^ t) * 2 ^ lam ≤ 16 ^ t) :
    (N : ℝ) * (2 * (Q : ℝ) ^ n * (2/3 + 2 * (1/96)) ^ t) ≤ 1 / 2 ^ lam := by
  have e : (2/3 + 2 * (1/96) : ℝ) = 11 / 16 := by norm_num
  have h' : (N : ℝ) * (2 * (Q : ℝ) ^ n * 11 ^ t) * 2 ^ lam ≤ 16 ^ t := by exact_mod_cast h
  rw [e, div_pow, le_div_iff₀ (by positivity), ← mul_div_assoc, ← mul_div_assoc, div_mul_eq_mul_div,
    div_le_one (by positivity)]
  exact h'

set_option exponentiation.threshold 600 in
/-- At the same row, with n = 60·513, P = 2^99 and n' = 60·99: p is coprime to q, (C3) holds, and the statistical term
of extraction_of_lwe is at most 2^-128. -/
theorem table_hash :
    Nat.Coprime (93 * 10^42 + 1) (2^513) ∧
    3 * (Fintype.card (Ix 1088175 (Fin 24296004000) (Fin 30779 ⊕ Unit) 513) : ℝ) * (2716 + 1) ≤ ((2^99 : ℕ) : ℝ) * (1/96) ∧
    (((Nat.clog 2 (2^513) + Nat.clog 2 (93 * 10^42 + 1)) * Fintype.card (Fin 24296004000) : ℕ) : ℝ) *
      (2 * ((2^99 : ℕ) : ℝ) ^ 5940 * (2/3 + 2 * (1/96)) ^ 1088175) ≤ 1 / 2 ^ 128 := by
  refine ⟨Nat.Coprime.pow_right _ (by norm_num), ?_, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, Fintype.card_unit]
    norm_num
  · refine stat_le _ _ _ _ _ ?_
    rw [Fintype.card_fin]
    decide +kernel

/-- A vector with a first entry 2 whose sum and whose sum of squares vanish modulo q: 2, -2 and four squares, twice. -/
lemma null_vector {A : Type*} [Fintype A] (hq : 4 ≤ q) (hA : 10 ≤ Fintype.card A) :
    ∃ (a0 : A) (v : A → ZMod q), v a0 = 2 ∧ ∑ a, v a = 0 ∧ ∑ a, v a * v a = 0 := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares (q - 4)
  have h0 : (a : ZMod q) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + 4 = 0 := by
    have e : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + 4 = q := by omega
    have := congrArg (Nat.cast : ℕ → ZMod q) e
    rw [ZMod.natCast_self] at this
    exact_mod_cast this
  obtain ⟨f⟩ : Nonempty (Fin 10 ↪ A) := Function.Embedding.nonempty_of_card_le (by simpa using hA)
  let w : Fin 10 → ZMod q := ![2, -2, a, -a, b, -b, c, -c, d, -d]
  have hw := f.injective.extend_apply w (0 : A → ZMod q)
  have hz : ∀ x ∉ Set.range f, Function.extend f w (0 : A → ZMod q) x = 0 := fun x hx =>
    Function.extend_apply' _ _ _ hx
  refine ⟨f 0, Function.extend f w 0, hw 0, ?_, ?_⟩
  · rw [← Fintype.sum_of_injective f f.injective w _ hz fun i => (hw i).symm]
    simp [w, Fin.sum_univ_succ]
  · rw [← Fintype.sum_of_injective f f.injective (fun i => w i * w i) _ (fun x hx => by rw [hz x hx, mul_zero])
      fun i => by rw [hw i]]
    simp only [w, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.sum_univ_zero]
    linear_combination 2 * h0

/-- With all challenges zero, the verifier accepts for every matrix K a proof of the statement w_a = 2 at every index,
which no vector of bits satisfies. The Gram matrices sent are zero, so the page's verifier accepts it too. -/
theorem zero_hash_broken {n Rw A : Type*} [Fintype n] [Fintype A] [DecidableEq A] {m t : ℕ} {l : ℝ}
    (hq : 4 ≤ q) (hA : 10 ≤ Fintype.card A) (ht : 0 < t) (hl : 2 ≤ l) (K : Matrix n κ (ZMod q)) :
    ∃ (j0 : Fin t) (a0 : A) (π : Pf q n κ A Rw m t 1),
      Verify K (fun _ => True) (fun _ _ => 1) (fun _ _ => 0) l π ∧
      π.Lt = 0 ∧ (∀ j c w a, π.Lb j c w a = if j = j0 ∧ a = a0 then 1 else 0) ∧ (∀ x w, π.T x w = 2) ∧
      π.g0 = 0 ∧ π.g = 0 ∧ ∀ (_ : Rw) P s i, ¬ Good P s i π := by
  obtain ⟨a0, v, v0, v1, v2⟩ := null_vector hq hA
  let j0 : Fin t := ⟨0, ht⟩
  refine ⟨j0, a0, ⟨0, fun j _ _ a => if j = j0 ∧ a = a0 then 1 else 0, fun _ _ => 2, 0,
    fun j _ => if j = j0 then vecMulVec (K *ᵥ 1) v else 0, 0, 0, 0, 0⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, rfl, rfl, ?_⟩
  · intro w
    simp [ite_and, apply_ite (Int.cast : ℤ → ℝ), apply_ite (abs : ℝ → ℝ)]
    linarith
  · intro x w; simpa using hl
  · intro r; rw [accum_eq]; ext; simp [cM]
  · intro r x a; simp; positivity
  · intro j; ext x y
    by_cases h : j = j0
    · have : ∑ a, (K *ᵥ 1) x * v a * (v a * (K *ᵥ 1) y) = 0 := by
        rw [← mul_zero ((K *ᵥ 1) x * (K *ᵥ 1) y), ← v2, mul_sum]; exact sum_congr rfl fun a _ => by ring
      simpa [h, cM, Matrix.mul_apply, vecMulVec_apply] using this
    · simp [h, cM]
  · simp
  · simp
  · simp [cM]
  · intro x y; simp; positivity
  · simp
  · ext x
    simp [apply_ite (fun M : Matrix n A (ZMod q) => M *ᵥ 1), mulVec, dotProduct, vecMulVec_apply, ← mul_sum, v1]
  · intro x; simp; positivity
  · simp
  · ext x w
    rw [Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply, sum_eq_single j0]
    · simp [cM, Matrix.map, Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, v0, sum_mul,
        apply_ite (Int.cast : ℤ → ZMod q)]
    · intro j _ h; simp [h]
    · simp
  · rintro w P s i ⟨-, h, e⟩
    have e := e w
    have h := h j0 0 a0
    simp only [ite_and, Pi.zero_apply, Matrix.zero_apply, zero_mul, sum_const_zero, zero_add, ite_mul, one_mul,
      sum_ite_irrel, sum_ite_eq', mem_univ, if_true, Fin.sum_univ_one] at e h
    omega

set_option exponentiation.threshold 600 in
/-- The broken variant at the sizes of table_mode and table_hash. -/
theorem table_zero_hash {n : Type*} [Fintype n] (hq : q = 2^513) (K : Matrix n κ (ZMod q)) :
    ∃ (j0 : Fin 379625062) (a0 : Fin 24296004000) (π : Pf q n κ (Fin 24296004000) Unit 1088175 379625062 1),
      Verify K (fun _ => True) (fun _ _ => 1) (fun _ _ => 0) 5 π ∧
      π.Lt = 0 ∧ (∀ j c w a, π.Lb j c w a = if j = j0 ∧ a = a0 then 1 else 0) ∧ (∀ x w, π.T x w = 2) ∧
      π.g0 = 0 ∧ π.g = 0 ∧ ∀ (_ : Unit) P s i, ¬ Good P s i π :=
  zero_hash_broken (by rw [hq]; norm_num) (by simp) (by norm_num) (by norm_num) K
end Instances

end FlatBatch
#print axioms FlatBatch.gap_matrix_form
#print axioms FlatBatch.sound
#print axioms FlatBatch.det
#print axioms FlatBatch.complete
#print axioms FlatBatch.thm_binary
#print axioms FlatBatch.hop_of_lwe
#print axioms FlatBatch.extraction_of_lwe
#print axioms FlatBatch.mode_map
#print axioms FlatBatch.Prover.ofFun_wins
#print axioms FlatBatch.good_witness
#print axioms FlatBatch.mode_of_tgen
#print axioms FlatBatch.table_mode
#print axioms FlatBatch.table_hash
#print axioms FlatBatch.zero_hash_broken
#print axioms FlatBatch.table_zero_hash
