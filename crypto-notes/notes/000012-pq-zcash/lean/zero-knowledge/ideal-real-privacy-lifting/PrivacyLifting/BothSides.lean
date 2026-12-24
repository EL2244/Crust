import PrivacyLifting.FullSize
/-! The last step of Theorem 1 (two sides, one last game), an instance at the page's size, and mutants of Lift3. -/
open Finset Classical
noncomputable section
namespace SearchSampler

/-- Outputs of side d are bounded by one distribution p plus Δ. Then the advantage is at most 2Δ. -/
theorem two_sides (r : Bool → Bool → ℝ) (p : Bool → ℝ) (Δ : ℝ) (hr : ∀ d, r d true + r d false = 1)
    (hp : p true + p false ≤ 1) (h : ∀ d β, r d β ≤ p β + Δ) : |2 * ((r true true + r false false) / 2) - 1| ≤ 2 * Δ := by
  have := h true true; have := h false false; have := h true false; have := h false true
  have := hr true; have := hr false
  rw [abs_le]; constructor <;> linarith

theorem play_compl {S Y : Type} [Fintype S] [Fintype Y] (R : ℕ) {μ : S → ℝ} (hμ : IsLaw μ) (next : S → Y → S) (out : S → Prop)
    {K : S → Y → ℝ} (hK : ∀ s, IsLaw (K s)) : play R μ next ⊥ ⊥ out K + play R μ next ⊥ ⊥ (fun s => ¬ out s) K = 1 := by
  have := run_compl next out K hK R
  simp only [play, Pi.bot_apply, Prop.bot_eq_false, or_self, if_false, not_false_eq_true, false_or, true_and]
  rw [← sum_add_distrib, ← hμ.2]
  exact sum_congr rfl fun s _ => by rw [this s]; ring

/-- Theorem 1 from the middle run on. Each side d has its own games. Its real run outputs β with probability r d β, at most
c above the middle run (steps 1 and 2), and the last game gives β with probability p β on both sides. -/
theorem lift3_both (S X Y : Type) [Fintype S] [Fintype Y] (μ μ' : Bool → S → ℝ) (next next' : Bool → S → Y → S)
    (halt flag fail up halt' flag' : Bool → S → Prop) (out out' : Bool → Bool → S → Prop) (hdr hdr' : Bool → S → X) (D : X → Y → ℝ)
    (K KS K' : Bool → S → Y → ℝ) (δ ξ c PS φ : ℝ) (R : ℕ) (r : Bool → Bool → ℝ) (p : Bool → ℝ) (hδ : 0 ≤ δ)
    (hμ : ∀ d, IsLaw (μ d) ∧ IsLaw (μ' d)) (hD : ∀ x, IsLaw (D x)) (hK : ∀ d s, IsLaw (K d s) ∧ IsLaw (KS d s) ∧ IsLaw (K' d s)) :
    let C := fun p q : Y → ℝ => (∀ y, q y = 0 → p y = 0) ∧ ∑ y, p y * Real.log (p y / q y) ≤ δ
    let G := fun d => play R (μ d) (next d); let G' := fun d => play R (μ' d) (next' d)
    (∀ d s, ¬ (halt d s ∨ fail d s ∨ flag d s) → if up d s then C (K d s) (D (hdr d s)) ∧ C (KS d s) (D (hdr d s)) else KS d s = K d s) →
    (∀ d s, ¬ halt' d s → C (K' d s) (D (hdr' d s))) →
    (∀ d β, G d (halt d ⊔ fail d) (flag d) (out d β) (KS d) ≤ G' d (halt' d) (flag' d) (out' d β) (K' d) + ξ) →
    (∀ d, G d (halt d) (fail d) ⊥ (K d) ≤ PS) → (∀ d, G' d (halt' d) (flag' d) ⊥ (K' d) ≤ φ) →
    (∀ d β, G' d ⊥ ⊥ (out' d β) (fun s => D (hdr' d s)) = p β) → p true + p false ≤ 1 →
    (∀ d β, r d β ≤ G d (halt d) (flag d) (out d β) (K d) + c) → (∀ d, r d true + r d false = 1) →
    |2 * ((r true true + r false false) / 2) - 1| ≤ 2 * (c + PS + 3 * √(R * δ / 2) + ξ + φ) := by
  intro C G G' h1 h2 hop hP hφ hp p1 hr r1
  refine two_sides r p _ r1 p1 fun d β => ?_
  have := lift3 S X Y (μ d) (μ' d) (next d) (next' d) (halt d) (flag d) (out d β) (fail d) (up d) (halt' d) (flag' d) (out' d β)
    (hdr d) (hdr' d) D (K d) (KS d) (K' d) δ ξ R hδ (hμ d).1 (hμ d).2 hD (hK d) (h1 d) (h2 d) (hop d β)
  have := hP d; have := hφ d; have := hp d β; have := hr d β
  simp only [G, G'] at *
  linarith

/-- Two provers whose releases are different biased bits, at divergence at most 2^-233 from a fair bit. Any observer,
with any state, tells them apart over 2^30 releases with advantage below 2^-99. -/
theorem full_lift3 (S : Type) [Fintype S] (μ : S → ℝ) (hμ : IsLaw μ) (next : S → Bool → S) (guess : S → Bool) (R : ℕ) (hR : R = 2 ^ 30) :
    let K := fun (d : Bool) (_ : S) => bit (if d then 1 / 2 + 1 / 2 ^ 118 else 1 / 2 - 1 / 2 ^ 118)
    let r := fun d β => play R μ next ⊥ ⊥ (fun s => guess s = β) (K d)
    |2 * ((r true true + r false false) / 2) - 1| ≤ 1 / 2 ^ 99 := by
  intro K r
  have hb := law_bit (p := 1 / 2) (by norm_num) (by norm_num)
  have hK : ∀ d s, IsLaw (K d s) := fun d s => by cases d <;> exact law_bit (by norm_num) (by norm_num)
  have kl : ∀ p : ℝ, 0 < p → p < 1 → p * (p / (1 / 2) - 1) + (1 - p) * ((1 - p) / (1 - 1 / 2) - 1) ≤ 1 / 2 ^ 233 →
      (∀ y, bit (1 / 2) y = 0 → bit p y = 0) ∧ ∑ y, bit p y * Real.log (bit p y / bit (1 / 2) y) ≤ 1 / 2 ^ 233 := fun p p0 p1 h => by
    refine ⟨fun y e => by cases y <;> norm_num [bit] at e, ?_⟩
    have a := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos p0 (by norm_num : (0 : ℝ) < 1 / 2))) p0.le
    have b := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr p1) (by norm_num : (0 : ℝ) < 1 - 1 / 2))) (sub_pos.mpr p1).le
    simp only [Fintype.sum_bool, bit, if_true, Bool.false_eq_true, if_false]
    linarith
  have z : ∀ K' : S → Bool → ℝ, play R μ next ⊥ ⊥ ⊥ K' = 0 := fun K' => by
    have := run_bot next K' R
    simp only [play, Pi.bot_apply, Prop.bot_eq_false, or_self, if_false, and_false]
    exact sum_eq_zero fun s _ => by rw [show (fun _ : S => False) = ⊥ from rfl, this s, mul_zero]
  have cp : ∀ K' : S → Bool → ℝ, (∀ s, IsLaw (K' s)) →
      play R μ next ⊥ ⊥ (fun s => guess s = true) K' + play R μ next ⊥ ⊥ (fun s => guess s = false) K' = 1 := fun K' h => by
    simpa using play_compl R hμ next (fun s => guess s = true) h
  have e : √((R : ℝ) * (1 / 2 ^ 233) / 2) = 1 / 2 ^ 102 := by
    rw [castPow hR, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]; norm_num
  refine (two_sides r (fun β => play R μ next ⊥ ⊥ (fun s => guess s = β) fun _ => bit (1 / 2)) (3 / 2 ^ 102)
    (fun d => cp _ (hK d)) (cp _ fun _ => hb).le fun d β => ?_).trans (by norm_num)
  have := lift3 S Unit Bool μ μ next next ⊥ ⊥ (fun s => guess s = β) ⊥ (fun _ => True) ⊥ ⊥ (fun s => guess s = β) (fun _ => ()) (fun _ => ())
    (fun _ => bit (1 / 2)) (K d) (fun _ => bit (1 / 2)) (fun _ => bit (1 / 2)) (1 / 2 ^ 233) 0 R (by positivity) hμ hμ (fun _ => hb)
    (fun s => ⟨hK d s, hb, hb⟩)
    (fun _ _ => by
      rw [if_pos trivial]
      exact ⟨by cases d <;> exact kl _ (by norm_num) (by norm_num) (by norm_num), selfKL _ (by positivity)⟩)
    (fun _ _ => selfKL _ (by positivity)) (by simp)
  rw [z, z, e] at this
  simp only [r]; linarith

/-- One release. States 0 and 1 hold the output; a run starts halted (2), flagged (3) or with a failing sampler (4), each with
chance 1/20, and there the real release shows the side. Elsewhere it leans to the side by 1/400. All premises of lift3_both
hold with c = P_S = φ = 1/20, ξ = 1/400 and δ = 1/20000. The advantage is 0.15425 and the bound 0.335, of which ξ and δ give 0.035. -/
theorem toy_lift3_both : let μ : Fin 5 → ℝ := ![17 / 20, 0, 1 / 20, 1 / 20, 1 / 20]
    let G := play 1 μ (fun _ (y : Bool) => if y then 1 else 0)
    let out := fun (β : Bool) (s : Fin 5) => s = if β then 1 else 0
    let lean := fun d : Bool => bit (if d then 201 / 400 else 199 / 400); let D := bit (1 / 2)
    let K := fun (d : Bool) (s : Fin 5) => if s < 2 then lean d else bit (if d then 1 else 0)
    let r := fun d β => G ⊥ ⊥ (out β) (K d)
    let C := fun p q : Bool → ℝ => (∀ y, q y = 0 → p y = 0) ∧ ∑ y, p y * Real.log (p y / q y) ≤ 1 / 20000
    (∀ d s, ¬ (s = 2 ∨ s = 4 ∨ s = 3) → C (K d s) D ∧ C (lean d) D) ∧ C D D ∧
    (∀ d β, G ((· = 2) ⊔ (· = 4)) (· = 3) (out β) (fun _ => lean d) ≤ G (· = 2) (· = 3) (out β) (fun _ => D) + 1 / 400) ∧
    (∀ d, G (· = 2) (· = 4) ⊥ (K d) = 1 / 20) ∧ G (· = 2) (· = 3) ⊥ (fun _ => D) = 1 / 20 ∧
    (∀ β, G ⊥ ⊥ (out β) (fun _ => D) = 1 / 2) ∧
    (∀ d β, r d β ≤ G (· = 2) (· = 3) (out β) (K d) + 1 / 20) ∧ (∀ d, r d true + r d false = 1) ∧
    2 * ((r true true + r false false) / 2) - 1 = 15425 / 100000 ∧ |2 * ((r true true + r false false) / 2) - 1| ≤ 335 / 1000 := by
  intro μ G out lean D K r C
  have kl : ∀ d, C (lean d) D := fun d => by
    refine ⟨fun y e => by cases y <;> norm_num [D, bit] at e, ?_⟩
    have a := Real.log_le_sub_one_of_pos (x := 201 / 400 / (1 / 2)) (by norm_num)
    have b := Real.log_le_sub_one_of_pos (x := 199 / 400 / (1 / 2)) (by norm_num)
    cases d <;> simp only [lean, D, Fintype.sum_bool, bit] <;> norm_num at a b ⊢ <;> linarith
  have h1 : ∀ d s, ¬ (s = 2 ∨ s = 4 ∨ s = 3) → C (K d s) D ∧ C (lean d) D := fun d s h => by
    have : s < 2 := by omega
    simp only [K, if_pos this]; exact ⟨kl d, kl d⟩
  have h2 : C D D := selfKL _ (by norm_num)
  have h3 : ∀ d β, G ((· = 2) ⊔ (· = 4)) (· = 3) (out β) (fun _ => lean d) ≤ G (· = 2) (· = 3) (out β) (fun _ => D) + 1 / 400 := fun d β => by
    cases d <;> cases β <;> simp [G, μ, out, lean, D, play, run, bit, Fin.sum_univ_five] <;> norm_num
  have h4 : ∀ d, G (· = 2) (· = 4) ⊥ (K d) = 1 / 20 := fun d => by
    cases d <;> simp [G, μ, play, run, Fin.sum_univ_five]
    all_goals norm_num [K, bit]
  have h5 : G (· = 2) (· = 3) ⊥ (fun _ => D) = 1 / 20 := by simp [G, μ, D, play, run, bit, Fin.sum_univ_five]
  have h6 : ∀ β, G ⊥ ⊥ (out β) (fun _ => D) = 1 / 2 := fun β => by
    cases β <;> simp [G, μ, out, D, play, run, bit, Fin.sum_univ_five] <;> norm_num
  have h7 : ∀ d β, r d β ≤ G (· = 2) (· = 3) (out β) (K d) + 1 / 20 := fun d β => by
    cases d <;> cases β <;> simp [r, G, μ, out, K, lean, play, run, bit, Fin.sum_univ_five] <;> norm_num
  have h8 : ∀ d, r d true + r d false = 1 := fun d => by
    cases d <;> simp [r, G, μ, out, K, lean, play, run, bit, Fin.sum_univ_five] <;> norm_num
  have h9 : 2 * ((r true true + r false false) / 2) - 1 = 15425 / 100000 := by
    simp [r, G, μ, out, K, lean, play, run, bit, Fin.sum_univ_five]; norm_num
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_⟩
  have hμ : IsLaw μ := ⟨fun s => by fin_cases s <;> simp [μ] <;> norm_num, by simp [μ, Fin.sum_univ_five]; norm_num⟩
  have hD : IsLaw D := law_bit (by norm_num) (by norm_num)
  have hl : ∀ d, IsLaw (lean d) := fun d => by cases d <;> exact law_bit (by norm_num) (by norm_num)
  have hK : ∀ d s, IsLaw (K d s) := fun d s => by
    simp only [K]; split
    · exact hl d
    · cases d <;> exact law_bit (by norm_num) (by norm_num)
  have := lift3_both (Fin 5) Unit Bool (fun _ => μ) (fun _ => μ) (fun _ _ y => if y then 1 else 0) (fun _ _ y => if y then 1 else 0)
    (fun _ s => s = 2) (fun _ s => s = 3) (fun _ s => s = 4) (fun _ _ => True) (fun _ s => s = 2) (fun _ s => s = 3) (fun _ => out) (fun _ => out)
    (fun _ _ => ()) (fun _ _ => ()) (fun _ => D) K (fun d _ => lean d) (fun _ _ => D) (1 / 20000) (1 / 400) (1 / 20) (1 / 20) (1 / 20) 1 r
    (fun _ => 1 / 2) (by norm_num) (fun _ => ⟨hμ, hμ⟩) (fun _ => hD) (fun d s => ⟨hK d s, hl d, hD⟩)
    (fun d s h => by rw [if_pos trivial]; exact h1 d s h) (fun _ _ _ => h2) h3 (fun d => (h4 d).le) (fun _ => h5.le) (fun _ => h6) (by norm_num) h7 h8
  have e : √(((1 : ℕ) : ℝ) * (1 / 20000) / 2) = 1 / 200 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]; norm_num
  rw [e] at this
  exact this.trans (by norm_num)

/-- The state remembers whether a release was ever set. -/
theorem never (p : ℝ) (n : ℕ) : ∀ s, run (fun s y => s || y) ⊥ (· = false) (fun _ => bit p) n s = if s then 0 else (1 - p) ^ n := by
  induction n with
  | zero => intro s; cases s <;> simp [run]
  | succ n ih => intro s; cases s <;> simp [run, ih, bit, pow_succ, mul_comm]
/-- The loss grows with the number of releases: over 400 releases at δ = 1/99 the gap exceeds 3√(δ/2). -/
theorem mutant_one_release : let G := play 400 (bit 0) (fun s y => s || y) ⊥ ⊥ (· = false)
    (∑ y, bit 0 y * Real.log (bit 0 y / bit (1 / 100) y) ≤ 1 / 99) ∧
    G (fun _ => bit (1 / 100)) + 3 * √(1 / 99 / 2) < G (fun _ => bit 0) := by
  intro G
  have g : ∀ p, G (fun _ => bit p) = (1 - p) ^ 400 := fun p => by
    simp only [G, play, Pi.bot_apply, Prop.bot_eq_false, or_self, if_false, not_false_eq_true, false_or, true_and, never]
    simp [bit]
  refine ⟨?_, ?_⟩
  · have := Real.log_le_sub_one_of_pos (x := 1 / (1 - 1 / 100)) (by norm_num)
    simp only [Fintype.sum_bool, bit, if_true, Bool.false_eq_true, if_false]
    norm_num at this ⊢; linarith
  · have : √(1 / 99 / 2 : ℝ) < 1 / 10 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have h : (1 - 1 / 100 : ℝ) ^ 400 ≤ 1 / 2 := by
      calc (1 - 1 / 100 : ℝ) ^ 400 ≤ (1 - 1 / 100) ^ 100 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
        _ ≤ 1 / 2 := by norm_num
    rw [g, g, sub_zero, one_pow]
    exact (add_lt_add_of_le_of_lt h (mul_lt_mul_of_pos_left this three_pos)).trans (by norm_num)
/-- Flags and failures of the sampler are paid: with a flag, or a failure, at the start the play differs by 1 from the one without. -/
theorem pin_play : let G := play 1 (bit 1) (fun _ y => y)
    G ⊥ (· = true) ⊥ (fun _ => bit 0) = 1 ∧ G (· = true) ⊥ ⊤ (fun _ => bit 0) = 0 ∧ G ⊥ ⊥ (· = true) (fun _ => bit 0) = 0 := by
  simp [play, run, bit]
end SearchSampler
