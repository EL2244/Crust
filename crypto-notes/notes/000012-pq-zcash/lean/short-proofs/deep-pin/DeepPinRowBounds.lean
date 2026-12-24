import DeepPinTheorem
import ErrorTermCertificates

/-! Computable bounds and kernel-checked rows for deep_pin_sound. -/
open Polynomial Finset Module
namespace DeepPin
open LigeroProximity (ch)
set_option linter.unusedSectionVars false

lemma geom (f : ℕ → ℚ) (hf : ∀ u, 0 ≤ f u) {ρ c : ℚ} (hc0 : 0 ≤ c) (hc : 1 + ρ * c ≤ c) (hρ : 0 ≤ ρ)
    (M : ℕ) (h : ∀ u, u + 1 < M → f (u + 1) ≤ ρ * f u) (u0 : ℕ) : ∑ u ∈ Ico u0 M, f u ≤ c * f u0 := by
  induction hm : M - u0 generalizing u0 with
  | zero => rw [Ico_eq_empty (by omega), sum_empty]; exact mul_nonneg hc0 (hf _)
  | succ m ih =>
    rw [sum_eq_sum_Ico_succ_bot (by omega)]
    have k := mul_le_mul_of_nonneg_right hc (hf u0)
    by_cases e : u0 + 1 < M
    · have := ih (u0 + 1) (by omega)
      have := mul_le_mul_of_nonneg_left (h u0 e) hc0
      linarith
    · rw [Ico_eq_empty (by omega), sum_empty]
      have := mul_nonneg (mul_nonneg hρ hc0) (hf u0)
      linarith

lemma ch_eq (n t : ℕ) : ch n t = n.choose t := (Nat.choose_eq_descFactorial_div_factorial n t).symm

def wb (n : ℕ) (Q : ℚ) (σ u : ℕ) : ℚ := (ch n u : ℚ) / Q ^ (σ + u)
def NcC (q n κ a σ u : ℕ) : ℚ :=
  ((∑ d ∈ range (σ + 1), q ^ d : ℕ) : ℚ) * ch n (κ + 1 + σ) / ch (a - u) (κ + 1 + σ)
def NmC (q n κ a σ u : ℕ) : ℚ :=
  if κ + 1 + 2 * σ + u ≤ a then
    min (NcC q n κ a σ u) ((ch n (κ + 1 + 2 * σ) : ℚ) / ch (a - u) (κ + 1 + 2 * σ))
  else NcC q n κ a σ u
lemma NcC_eq : NcC = Nc := by funext q n κ a σ u; simp only [NcC, Nc, ch_eq]
lemma NmC_eq : NmC = Nm := by funext q n κ a σ u; simp only [NmC, Nm, ch_eq, NcC_eq]
lemma Nc_nonneg (q n κ a σ u : ℕ) : 0 ≤ Nc q n κ a σ u := by unfold Nc; positivity
lemma Nm_nonneg (q n κ a σ u : ℕ) : 0 ≤ Nm q n κ a σ u := by
  unfold Nm; split_ifs; exacts [le_min (Nc_nonneg ..) (by positivity), Nc_nonneg ..]

lemma wb_succ (n : ℕ) {Q : ℚ} (hQ : 0 < Q) (σ u : ℕ) : wb n Q σ (u + 1) ≤ n / Q * wb n Q σ u := by
  unfold wb
  rw [div_mul_div_comm, ← add_assoc, pow_succ', ch_eq, ch_eq]
  gcongr
  have := Nat.choose_succ_right_eq n u
  have h : n.choose (u + 1) ≤ n * n.choose u := by
    have := Nat.mul_le_mul_left (n.choose u) (Nat.sub_le n u)
    nlinarith
  exact_mod_cast h

lemma Nc_succ {q n κ a σ u : ℕ} (h : κ + 1 + σ + (u + 1) ≤ a) :
    Nc q n κ a σ (u + 1) ≤ a * Nc q n κ a σ u := by
  unfold Nc
  rw [← mul_div_assoc, div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos (by omega))
    (by exact_mod_cast Nat.choose_pos (by omega)), mul_comm (a : ℚ), mul_assoc _ (a : ℚ)]
  gcongr
  have e := Nat.choose_mul_succ_eq (a - (u + 1)) (κ + 1 + σ)
  rw [show a - (u + 1) + 1 = a - u by omega] at e
  have h1 := Nat.mul_le_mul_left ((a - u).choose (κ + 1 + σ)) (show 1 ≤ a - u - (κ + 1 + σ) by omega)
  have h2 := Nat.mul_le_mul_left ((a - (u + 1)).choose (κ + 1 + σ)) (Nat.sub_le a u)
  have : (a - u).choose (κ + 1 + σ) ≤ a * (a - (u + 1)).choose (κ + 1 + σ) := by
    rw [mul_comm]; omega
  exact_mod_cast this

lemma sum_cls (t0 : ℕ) (f : ℕ → ℕ → ℚ) :
    ∑ c ∈ cls t0, f c.1 c.2 = ∑ σ ∈ range t0, ∑ u ∈ range (t0 - σ), f σ u := by
  rw [cls, sum_filter, sum_product]
  refine sum_congr rfl fun σ _ => ?_
  rw [← sum_filter]
  exact sum_congr (by ext u; simp; omega) fun _ _ => rfl

section
variable (q n κ a t0 : ℕ) (Q c : ℚ) (h : ℕ → ℕ)
def HC : ℚ := ∑ σ ∈ range t0, ∑ u ∈ range (h σ), NmC q n κ a σ u
def LC0 : ℚ := ∑ σ ∈ range t0, c * if σ < 8 then
  NmC q n κ a σ (h σ) * wb n Q σ (h σ) + c * (NcC q n κ a σ (h σ + 1) * wb n Q σ (h σ + 1))
  else c * (NcC q n κ a σ (h σ) * wb n Q σ (h σ))
def LC : ℚ := (∑ σ ∈ range 8, c *
  (NmC q n κ a σ (h σ) * wb n Q σ (h σ) + c * (NcC q n κ a σ (h σ + 1) * wb n Q σ (h σ + 1)))) +
  c * (c * (2 * (NcC q n κ a 8 0 / Q ^ 8)))
def SC : ℚ := ch n κ * ∑ ρ ∈ range t0, (n : ℚ) ^ ρ * ((n : ℚ) ^ 2 / 2 * q ^ (2 * ρ) / Q ^ ρ)

lemma sumS_le (hQ : 0 < Q) : sumS q n κ t0 Q ≤ SC q n κ t0 Q := by
  unfold sumS SC
  rw [mul_sum, ch_eq]
  refine sum_le_sum fun ρ hρ => ?_
  rw [← mul_assoc]
  gcongr
  norm_cast
  clear hρ
  induction ρ with
  | zero => simp
  | succ ρ ih =>
    have := Nat.choose_succ_right_eq n (κ + ρ)
    have := Nat.mul_le_mul ih (Nat.sub_le n (κ + ρ))
    rw [pow_succ, ← mul_assoc, ← add_assoc]
    nlinarith

lemma Nc_sig {σ : ℕ} (e : σ + 1 < t0) (ha : κ + t0 ≤ a) :
    Nc q n κ a (σ + 1) 0 * (a + 1 - (κ + t0) : ℕ) ≤ (q + 1) * n * Nc q n κ a σ 0 := by
  unfold Nc
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos (by omega))
    (by exact_mod_cast Nat.choose_pos (by omega)), Nat.sub_zero, ← add_assoc]
  norm_cast
  set m := κ + 1 + σ with hm
  have e1 := Nat.choose_succ_right_eq n m
  have e2 := Nat.choose_succ_right_eq a m
  have e3 : ∑ d ∈ range (σ + 1 + 1), q ^ d ≤ (q + 1) * ∑ d ∈ range (σ + 1), q ^ d := by
    rw [sum_range_succ _ (σ + 1), pow_succ', add_mul, one_mul, add_comm]
    gcongr
    exact single_le_sum (f := fun d => q ^ d) (fun _ _ => Nat.zero_le _) (self_mem_range_succ σ)
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos m)
  calc _ = (∑ d ∈ range (σ + 1 + 1), q ^ d) * (n.choose (m + 1) * (m + 1)) * (a + 1 - (κ + t0)) *
        a.choose m := by rw [Nat.succ_eq_add_one]; ring
    _ ≤ ((q + 1) * ∑ d ∈ range (σ + 1), q ^ d) * (n.choose m * n) * (a - m) * a.choose m := by
      have : a + 1 - (κ + t0) ≤ a - m := by omega
      rw [e1]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul e3 (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) this)
    _ = _ := by rw [Nat.succ_eq_add_one, mul_assoc _ (a.choose (m + 1)), e2]; ring

lemma LC0_le (hQ : 0 < Q) (hc0 : 0 ≤ c) (ha : κ + t0 ≤ a) (h8 : 8 ≤ t0) (hh : ∀ σ, 8 ≤ σ → h σ = 0)
    (hr : 2 * ((q + 1) * n : ℚ) ≤ Q * (a + 1 - (κ + t0) : ℕ)) :
    LC0 q n κ a t0 Q c h ≤ LC q n κ a Q c h := by
  unfold LC0 LC
  rw [← sum_range_add_sum_Ico _ h8]
  refine add_le_add (le_of_eq (sum_congr rfl fun σ e => by rw [ite_eq_left (mem_range.1 e)])) ?_
  rw [sum_congr rfl (g := fun σ => c * (c * (Nc q n κ a σ 0 / Q ^ σ))) fun σ e => by
    have := (mem_Ico.1 e).1
    rw [ite_eq_right (by omega), hh σ this, NcC_eq]; simp [wb, ch_eq, div_eq_mul_inv],
    ← mul_sum, ← mul_sum, NcC_eq]
  gcongr
  refine geom (fun σ => Nc q n κ a σ 0 / Q ^ σ) (fun σ => div_nonneg (Nc_nonneg ..) (by positivity))
    (ρ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) t0 (fun σ e => ?_) 8
  have k := Nc_sig q n κ a t0 e ha
  have p : (0 : ℚ) < (a + 1 - (κ + t0) : ℕ) := by exact_mod_cast (by omega)
  have k2 := mul_le_mul_of_nonneg_right hr (Nc_nonneg q n κ a σ 0)
  rw [pow_succ', ← div_div, ← mul_div_assoc]
  gcongr
  rw [div_le_iff₀ hQ]
  refine le_of_mul_le_mul_right ?_ p
  linarith

lemma sumH_le : sumH q n κ a t0 (fun σ u => u < h σ) ≤ HC q n κ a t0 h := by
  unfold sumH HC
  rw [sum_cls t0 fun σ u => Nm q n κ a σ u * if decide (u < h σ) then 1 else 0, NmC_eq]
  refine sum_le_sum fun σ _ => ?_
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun u => by simp) fun _ _ _ => Nm_nonneg ..

variable {n a Q c} (hQ : 0 < Q) (ha1 : 1 ≤ a) (hc0 : 0 ≤ c) (hc : 1 + a * (n / Q) * c ≤ c)
include hQ ha1 hc0 hc
lemma wt_wb (σ u : ℕ) : wt n Q t0 σ u ≤ c * wb n Q σ u := by
  have := geom (wb n Q σ) (fun _ => by unfold wb; positivity) hc0 hc (by positivity) (t0 - σ)
    (fun u _ => (wb_succ n hQ σ u).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast ha1)) (by unfold wb; positivity))) u
  simpa only [wb, wt, ch_eq] using this

lemma sumL_le (ha : κ + t0 ≤ a) : sumL q n κ a t0 Q (fun σ u => u < h σ) ≤ LC0 q n κ a t0 Q c h := by
  unfold sumL LC0
  rw [sum_cls t0 fun σ u => Nm q n κ a σ u * if decide (u < h σ) then 0 else wt n Q t0 σ u, NmC_eq,
    NcC_eq]
  refine sum_le_sum fun σ _ => ?_
  have w0 : ∀ u, 0 ≤ wb n Q σ u := fun _ => by unfold wb; positivity
  have g : ∀ u0, ∑ u ∈ Ico u0 (t0 - σ), Nm q n κ a σ u * wb n Q σ u ≤
      c * (Nc q n κ a σ u0 * wb n Q σ u0) := fun u0 =>
    (sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (Nm_le ..) (w0 u)).trans
    (geom (fun u => Nc q n κ a σ u * wb n Q σ u) (fun u => mul_nonneg (Nc_nonneg ..) (w0 u)) hc0 hc
      (by positivity) _ (fun u hu => by
        rw [mul_mul_mul_comm]
        exact mul_le_mul (Nc_succ (by omega)) (wb_succ n hQ σ u) (w0 _)
          (mul_nonneg (by positivity) (Nc_nonneg ..))) u0)
  refine le_trans (b := c * ∑ u ∈ Ico (h σ) (t0 - σ), Nm q n κ a σ u * wb n Q σ u) ?_
    (mul_le_mul_of_nonneg_left ?_ hc0)
  · rw [show Ico (h σ) (t0 - σ) = (range (t0 - σ)).filter fun u => ¬ u < h σ by ext u; simp; omega,
      sum_filter, mul_sum]
    refine sum_le_sum fun u _ => ?_
    by_cases e : u < h σ
    · simp [e]
    · simp only [e, decide_false, not_false_iff, ite_true, Bool.false_eq_true, ite_false]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (wt_wb t0 hQ ha1 hc0 hc σ u) (Nm_nonneg ..)
  · split_ifs
    · by_cases e : h σ < t0 - σ
      · rw [sum_eq_sum_Ico_succ_bot e]; exact add_le_add le_rfl (g _)
      · rw [Ico_eq_empty e, sum_empty]
        exact add_nonneg (mul_nonneg (Nm_nonneg ..) (w0 _))
          (mul_nonneg hc0 (mul_nonneg (Nc_nonneg ..) (w0 _)))
    · exact g _
end

/-- The numeric hypotheses of deep_pin_sound with errors 2^-l1 (pin), 2^-l2 (γ); |F| = 2^L, |G| = 2^(ηL) -/
def DPRow (l1 l2 n L η κ a t0 t D' σ0 : ℕ) (pc ps : ℚ) : Prop :=
  2 ≤ t ∧ 2 ≤ D' ∧ t0 ≤ t ∧ κ + t0 ≤ a ∧ 0 < xiB (2 ^ L) t ∧
  ∃ (Hv : ℕ → ℕ → Bool) (w0 al : ℚ), 0 < w0 ∧ 0 < al ∧ (∀ σ u, σ + u < t0 → Hv σ u → σ ≤ σ0) ∧
    (∀ σ u, σ + u < t0 → ¬ Hv σ u → wt n (2 ^ (η * L)) t0 σ u ≤ w0) ∧
    epsPin (2 ^ L) n κ a t0 (2 ^ (η * L)) Hv w0 al pc ps ≤ 1 / 2 ^ l1 ∧
    epsGam n κ a t0 D' (2 ^ (η * L)) w0 al ≤ 1 / 2 ^ l2

theorem row_of (l1 l2 n L η κ a t0 t D' σ0 : ℕ) (pc ps : ℚ) (hl : List ℕ) (w0 al c : ℚ)
    (H : (2 ≤ t ∧ 2 ≤ D' ∧ t0 ≤ t ∧ κ + t0 ≤ a ∧ 0 < xiB (2 ^ L) t) ∧ 0 < w0 ∧ 0 < al ∧ (0 ≤ pc ∧ 0 ≤ ps ∧ 8 ≤ t0 ∧ σ0 < 8 ∧
      2 * (((2 ^ L : ℕ) + 1) * n : ℚ) ≤ 2 ^ (η * L) * (a + 1 - (κ + t0) : ℕ)) ∧
      1 ≤ a ∧ 0 ≤ c ∧ 1 + a * (n / 2 ^ (η * L)) * c ≤ c ∧ hl.length ≤ σ0 + 1 ∧
      (∀ σ < t0, c * wb n (2 ^ (η * L)) σ (hl.getD σ 0) ≤ w0) ∧
      HC (2 ^ L) n κ a t0 (hl.getD · 0) ^ 2 / 2 * pc +
        (LC (2 ^ L) n κ a (2 ^ (η * L)) c (hl.getD · 0) ^ 2 * pc / w0 ^ 2 +
          SC (2 ^ L) n κ t0 (2 ^ (η * L)) * ps / al) ≤ 1 / 2 ^ l1 ∧
      (ch n κ : ℚ) * ch n t0 / (2 ^ (η * L)) ^ t0 / ch a κ +
        (al + (2 * w0 + c / (2 ^ (η * L)) ^ D')) ≤ 1 / 2 ^ l2) :
    DPRow l1 l2 n L η κ a t0 t D' σ0 pc ps := by
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, b1, b2, ⟨b3, e1, e2, e3, e4⟩, b4, b5, b6, b7, b8, b9, b10⟩ := H
  have hQ : (0 : ℚ) < 2 ^ (η * L) := by positivity
  refine ⟨a1, a2, a3, a4, a5, fun σ u => u < hl.getD σ 0, w0, al, b1, b2, fun σ u _ e => ?_,
    fun σ u e1 e => ?_, le_trans ?_ b9, le_trans ?_ b10⟩
  · by_contra k
    simp [List.getElem?_eq_none (show hl.length ≤ σ by omega)] at e
  · refine le_trans ?_ ((wt_wb t0 hQ b4 b5 b6 σ _).trans (b8 σ (by omega)))
    exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (by simpa using e) le_rfl)
      fun _ _ _ => by positivity
  · have h1 := sumH_le (2 ^ L) n κ a t0 (hl.getD · 0)
    have h2 := (sumL_le (2 ^ L) κ t0 (hl.getD · 0) hQ b4 b5 b6 a4).trans (LC0_le _ _ _ _ _ _ _ _ hQ b5 a4 e2
      (fun σ e => by simp [List.getElem?_eq_none (show hl.length ≤ σ by omega)]) e4)
    have h5 := sumS_le (2 ^ L) n κ t0 _ hQ
    have h3 : 0 ≤ sumH (2 ^ L) n κ a t0 fun σ u => u < hl.getD σ 0 :=
      sum_nonneg fun _ _ => mul_nonneg (Nm_nonneg ..) (by split_ifs <;> norm_num)
    have h4 : 0 ≤ sumL (2 ^ L) n κ a t0 (2 ^ (η * L)) fun σ u => u < hl.getD σ 0 :=
      sum_nonneg fun _ _ => mul_nonneg (Nm_nonneg ..) (by
        split_ifs; exacts [le_rfl, wt_nonneg _ hQ.le _ _ _])
    unfold epsPin
    gcongr
  · have := wt_wb t0 hQ b4 b5 b6 0 0
    simp only [wb, ch_eq, Nat.choose_zero_right, add_zero, pow_zero, Nat.cast_one, div_one, mul_one] at this
    unfold epsGam
    simp only [ch_eq]
    gcongr

section
variable {F ι R G K0 : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R]
  [AddCommGroup G] [Module F G] [Fintype G] [Field K0] [Algebra F K0] [Fintype K0]
  {l1 l2 n L η κ a t0 t D0 D' σ0 : ℕ}

theorem DPRow.pinOK {Ω : Type} [Fintype Ω] {ξ : Ω → K0} {φ : Ω → R → K0} {pc ps pc' ps' : ℚ}
    (row : DPRow l1 l2 n L η κ a t0 t D0 σ0 pc ps) (hD : D0 ≤ D') (hF : Fintype.card F = 2 ^ L)
    (hG : Fintype.card G = 2 ^ (η * L)) (hι : Fintype.card ι = n)
    (H : PinGen F ξ φ t (κ + 2 * (t0 - 1)) pc' ps') (h1 : pc' ≤ pc) (h2 : ps' ≤ ps)
    (x : ι → F) (v : ι → R → F) : PinOK G ξ φ x v κ a D' σ0 (1 / 2 ^ l1) (1 / 2 ^ l2) := by
  obtain ⟨a1, a2, a3, a4, -, Hv, w0, al, b1, b2, b3, b4, b5, b6⟩ := row
  obtain ⟨bad, c1, c2⟩ := deep_pin_sound x v κ a t0 ξ φ G (σ0 := σ0) ⟨H.gen, H.pc0.trans h1,
    fun b e d => (H.hpc b e d).trans h1, fun b d => (H.hps b d).trans h2⟩ a1 a2 a3 a4 Hv b1 b2 b3
    (by rw [hι, hG]; exact_mod_cast b4)
  rw [hι, hG] at c1 c2
  rw [hF] at c1
  push_cast at c1 c2
  refine ⟨bad, c1.trans b5, fun ω hω y0 => ?_⟩
  obtain ⟨π, d1, d2, d3⟩ := c2 ω hω y0
  exact ⟨π, d1, d2, fun B _ _ _ θ ψ y g =>
    (d3 B θ ψ y fun h e l => g h e (by omega)).trans b6⟩

/-- row for ξ uniform of degree t, φ uniform -/
def RowU (l1 l2 n L η k a t0 t D' σ0 : ℕ) : Prop := DPRow l1 l2 n L η (k - 1) a t0 t D' σ0
  ((k - 1 + 2 * (t0 - 1) : ℕ) / xiB (2 ^ L) t + 1 / 2 ^ (L * t)) (1 / 2 ^ (L * t))
/-- row for φ_i = ξ^(m i), r rows -/
def RowP (r l1 l2 n L η k a t0 t D' σ0 : ℕ) : Prop := DPRow l1 l2 n L η (k - 1) a t0 t D' σ0
  ((r * (k - 1 + 2 * (t0 - 1) + 1) : ℕ) / xiB (2 ^ L) t) ((r * (k - 1 + 2 * (t0 - 1) + 1) : ℕ) / xiB (2 ^ L) t)

theorem RowU.pinOK [DecidableEq R] (row : RowU l1 l2 n L η (κ + 1) a t0 t D0 σ0) (hD : D0 ≤ D')
    (hF : Fintype.card F = 2 ^ L) (hG : Fintype.card G = 2 ^ (η * L)) (hι : Fintype.card ι = n)
    (hK : finrank F K0 = t) (x : ι → F) (v : ι → R → F) :
    PinOK G (fun ω : Xi F K0 t × (R → K0) => ω.1.1) (fun ω => ω.2) x v κ a D' σ0
      (1 / 2 ^ l1) (1 / 2 ^ l2) := by
  have c : (Fintype.card K0 : ℚ) = 2 ^ (L * t) := by
    rw [Module.card_eq_pow_finrank (K := F), hK, hF, pow_mul]; simp
  have p : (0 : ℚ) < xiB (2 ^ L) t := by exact_mod_cast row.2.2.2.2.1
  have e := xi_card hK
  rw [hF] at e
  refine DPRow.pinOK row hD hF hG hι (pin_uniform _ (fun ξ h => (mem_filter.1 h).2) _) ?_
    (by rw [c]) x v
  rw [c, Nat.add_sub_cancel]; gcongr; exact e

theorem RowP.pinOK {r : ℕ} (row : RowP r l1 l2 n L η (κ + 1) a t0 t D0 σ0) (hD : D0 ≤ D')
    (hF : Fintype.card F = 2 ^ L) (hG : Fintype.card G = 2 ^ (η * L)) (hι : Fintype.card ι = n)
    (hK : finrank F K0 = t) (x : ι → F) (v : ι → Fin r → F) :
    PinOK G (fun ω : Xi F K0 t => ω.1) (fun ω (i : Fin r) => ω.1 ^ ((κ + 2 * (t0 - 1) + 1) * i)) x v κ a D' σ0
      (1 / 2 ^ l1) (1 / 2 ^ l2) := by
  have p : (0 : ℚ) < xiB (2 ^ L) t := by exact_mod_cast row.2.2.2.2.1
  have e := xi_card hK
  rw [hF] at e
  refine DPRow.pinOK row hD hF hG hι (pin_powers _ r (fun ξ h => (mem_filter.1 h).2) _) ?_ ?_ x v <;>
  · rw [Nat.add_sub_cancel]; gcongr; exact e
end

/-! arguments: [r] l1 l2 n L η k a t0 t D' σ0 -/
set_option maxRecDepth 100000
/-- The running example with the one-element challenge of Remark 1 (r = 200). -/
theorem rowP_running : RowP 200 129 129 33554432 25 2 210 336 122 302 5 2 :=
  row_of _ _ _ _ _ _ _ _ _ _ _ _ _ [5, 4, 2] (22 / 2 ^ 135) (1 / 2 ^ 135) (103 / 100) (by decide +kernel)
/-- The computable bound rejects the running example with a pin one symbol shorter. -/
theorem shorter_pin_fails :
    ¬ HC (2 ^ 25) 33554432 209 336 122 ([5, 4, 2].getD · 0) ^ 2 / 2 * (452 / 2 ^ (25 * 301)) +
    LC (2 ^ 25) 33554432 209 336 (2 ^ 50) (103 / 100) ([5, 4, 2].getD · 0) ^ 2 * (452 / 2 ^ (25 * 301)) /
      (22 / 2 ^ 135) ^ 2 ≤ 1 / 2 ^ 129 := by decide +kernel
end DeepPin
#print axioms DeepPin.RowU.pinOK
#print axioms DeepPin.RowP.pinOK
#print axioms DeepPin.rowP_running
#print axioms DeepPin.shorter_pin_fails
