import Vrf.Qrom.Statement.Plant
import Quantum.Proof.HideCore
import Quantum.Proof.ReprogramCoreBase
import Quantum.Lift.Proof.Mixture
/-! # A weighted family of hosts against one host

The two-world bound of note 000001 (Quantum.Hiding.core) is linear, and its weights are those of the run under H₀, which
does not depend on i. So the weighted sum of the weights is at most the load for each call. -/
noncomputable section
namespace Vrf.Qrom
open Classical Common Quantum Quantum.Hiding Quantum.Reset Matrix
open scoped ENNReal
variable {Q α β σ ι : Type} {R : Q → Type} {S : Regs} {a o : Q → Bool}

theorem value_ask [Zero β] {h : (x : Q) → σ → PMF (R x × σ)} {x s r} (e : h x s = .pure (r, s)) (k : R x → Prog Q R β) :
    value h s (.ask x k) = value h s (k r) := by
  have m : (h x s).support_nonempty.some = (r, s) := by
    have := (h x s).support_nonempty.some_mem
    generalize (h x s).support_nonempty.some = y at this
    rw [e] at this
    exact (PMF.mem_support_pure_iff _ _).1 this
  rw [value, m]
theorem law_reads [Zero β] {h : (x : Q) → σ → PMF (R x × σ)} (hs : Still a h) {f : Prog Q R β} {j : ℕ}
    (u : Reads a o f j) (s : σ) : lawWith h f s = .pure (value h s f, s) := by
  induction f generalizing j with
  | ret b => rfl
  | draw p k ih => exact u.elim
  | ask x k ih =>
    obtain ⟨r, e⟩ := hs x s u.1
    rw [value_ask e, lawWith, e, PMF.pure_bind]
    exact ih r (u.2.2 r)
theorem swap_sum (w : ι → ℝ≥0∞) (p : β → ℝ≥0∞) (F : ι → β → ℝ≥0∞) :
    ∑' i, w i * ∑' b, p b * F i b = ∑' b, p b * ∑' i, w i * F i b := by
  simp only [← ENNReal.tsum_mul_left, mul_left_comm (w _)]; exact ENNReal.tsum_comm
theorem swap_fin (w : ι → ℝ≥0∞) (s : Finset β) (F : ι → β → ℝ≥0∞) :
    ∑' i, w i * ∑ b ∈ s, F i b = ∑ b ∈ s, ∑' i, w i * F i b := by
  simp only [Finset.mul_sum]; exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
theorem psum_le {p : PMF β} {F : β → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ b ∈ p.support, F b ≤ c) : ∑' b, p b * F b ≤ c :=
  Common.mean_le p h
theorem form_tsum (h : (x : Q) → σ → PMF (R x × σ)) (val) (w : ι → ℝ≥0∞) (φ : ι → α × σ → ℝ≥0∞) (t : Tree S Q R α) (ψ s) :
    ∑' i, w i * t.form h val (φ i) ψ s = t.form h val (fun y => ∑' i, w i * φ i y) ψ s := by
  induction t generalizing ψ s with
  | ret y => simp only [Tree.form, ← mul_assoc, ENNReal.tsum_mul_right]
  | draw p k ih => simp only [Tree.form, swap_sum, ih]
  | ask x k ih => simp only [Tree.form, swap_sum, ih]
  | act m op k ih => simp only [Tree.form, swap_fin, ih]
  | layer l f k ih => simp only [Tree.form, ih]
theorem part_eq (P : S.Basis → Prop) (ψ : S.Basis → ℂ) : part P ψ = ∑ z, ind (P z) * .ofReal (‖ψ z‖ ^ 2) := by
  rw [part, ENNReal.ofReal_sum_of_nonneg fun z _ => by split_ifs <;> positivity]
  exact Finset.sum_congr rfl fun z _ => by unfold ind; split_ifs <;> simp
theorem cast_split {n h : ℕ} (l : n ≤ h) (ε M : ℝ≥0∞) : n * ε * M + (h - n : ℕ) * ε * M = h * ε * M := by
  rw [← add_mul, ← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' l]

section
variable {H₀ : (x : Q) → σ → PMF (R x × σ)} {H : ι → (x : Q) → σ → PMF (R x × σ)} {w : ι → ℝ≥0∞} {ε : ℝ≥0∞}
  (s₀ : Still a H₀) (sH : ∀ i, Still a (H i)) (load : ∀ x s, ∑' i, w i * ind (H i x s ≠ H₀ x s) ≤ (o x).toNat * ε)
include s₀ load in
theorem routine_load [Zero β] {f : Prog Q R β} {j : ℕ} (u : Reads a o f j) (s : σ) :
    ∑' i, w i * ind (value (H i) s f ≠ value H₀ s f) ≤ j * ε := by
  induction f generalizing j with
  | ret b => simp [value]
  | draw p k ih => exact u.elim
  | ask x k ih =>
    obtain ⟨r, e⟩ := s₀ x s u.1
    have := cast_split u.2.1 ε 1
    simp only [mul_one] at this
    rw [← this]
    refine le_trans (ENNReal.tsum_le_tsum fun i => ?_) (ENNReal.tsum_add.le.trans (add_le_add (load x s) (ih r (u.2.2 r))))
    rw [← mul_add]
    refine mul_le_mul_right ?_ _
    by_cases c : H i x s = H₀ x s
    · rw [value_ask e, value_ask (c.trans e)]; exact le_add_self
    · rw [ind_pos c]; exact (ind_le_one _).trans le_self_add
include s₀ load in
theorem weights {t : Tree S Q R α} {j q d h} (c : t.Caps o (Reads a o · j) q d h) (ψ s) :
    ∑' i, w i * hits H₀ (value H₀) (fun s f => value (H i) s f ≠ value H₀ s f) t ψ s ≤ q * (j * ε) * .ofReal (mass ψ) ∧
    ∑' i, w i * lost H₀ (value H₀) (fun s x => H i x s ≠ H₀ x s) t ψ s ≤ h * ε * .ofReal (mass ψ) := by
  induction t generalizing q d h ψ s with
  | ret y => simp [hits, lost]
  | draw p k ih =>
    simp only [hits, lost, swap_sum w]
    exact ⟨psum_le fun b hb => (ih b (c b hb) ψ s).1, psum_le fun b hb => (ih b (c b hb) ψ s).2⟩
  | ask x k ih =>
    simp only [hits, lost, mul_add, ENNReal.tsum_add, swap_sum w]
    refine ⟨psum_le fun r _ => (ih r.1 (c.2 _) ψ r.2).1, ?_⟩
    rw [← cast_split c.1]
    refine add_le_add ?_ (psum_le fun r _ => (ih r.1 (c.2 _) ψ r.2).2)
    refine le_trans (le_of_eq ?_) (mul_le_mul_left (load x s) _)
    rw [← ENNReal.tsum_mul_right]
    exact tsum_congr fun i => by unfold ind; split_ifs <;> simp
  | act m op k ih =>
    simp only [hits, lost, swap_fin]
    rw [← sum_mass_op c.1 ψ, ENNReal.ofReal_sum_of_nonneg fun _ _ => mass_nonneg _, Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun i _ => (ih i (c.2 i) _ s).1, Finset.sum_le_sum fun i _ => (ih i (c.2 i) _ s).2⟩
  | layer l f k ih =>
    have r := ih c.2.2.2 (shift l (fun x => value H₀ s (f x)) ψ) s
    rw [mass_shift] at r
    refine ⟨?_, r.2⟩
    simp only [hits, mul_add, ENNReal.tsum_add]
    rw [← cast_split c.2.1]
    refine add_le_add ?_ r.1
    have e : ENNReal.ofReal (mass ψ) = ∑ z, .ofReal (‖ψ z‖ ^ 2) := ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _
    rw [swap_fin, mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun u _ => ?_
    simp only [part_eq, swap_fin]
    rw [e, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    simp only [← mul_assoc, ENNReal.tsum_mul_right]
    exact mul_le_mul_left (routine_load s₀ load (c.1 _) s) _
include s₀ load in
/-- The family bound in linear form, from any vector. -/
theorem family_form {t : Tree S Q R α} {j q d h} (c : t.Caps o (Reads a o · j) q d h) {φ : ι → α × σ → ℝ≥0∞} {ε' : ℝ≥0∞}
    (one : ∀ i y, φ i y ≤ 1) (heap : ∀ y, ∑' i, w i * φ i y ≤ ε') (ψ s) {lam : ℝ} (hl : 0 < lam) :
    ∑' i, w i * t.form (H i) (value (H i)) (φ i) ψ s ≤ .ofReal (1 + lam) * ((ε' + h * ε) * .ofReal (mass ψ)) +
      .ofReal (1 + 1 / lam) * (4 * (j * q * d) * (ε * .ofReal (mass ψ))) := by
  have each (i) := core Q α σ R S t o _ q d h (fun b => cond b (H i) H₀) (fun b => cond b (value (H i)) (value H₀))
    (fun s x => H i x s ≠ H₀ x s) (fun s f => value (H i) s f ≠ value H₀ s f) (φ i) ψ s lam true c hl (one i)
    (fun _ _ => not_not.1) fun _ _ _ => not_not.1
  obtain ⟨w1, w2⟩ := weights s₀ load c ψ s
  refine (ENNReal.tsum_le_tsum fun i => mul_le_mul_right (each i) _).trans ?_
  simp only [cond, Bool.not_true, mul_add, ENNReal.tsum_add, mul_left_comm (w _), ENNReal.tsum_mul_left, form_tsum]
  rw [add_mul, mul_add]
  refine add_le_add (add_le_add (mul_le_mul_right (form_le _ _ c heap ψ s) _) (mul_le_mul_right w2 _)) (mul_le_mul_right ?_ _)
  exact (mul_le_mul_right w1 _).trans (le_of_eq (by ring))
end

theorem root_of_linear {X : ℝ≥0∞} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ lam : ℝ, 0 < lam → X ≤ .ofReal (1 + lam) * .ofReal x + .ofReal (1 + 1 / lam) * (4 * .ofReal y)) :
    X ≤ .ofReal ((√x + 2 * √y) ^ 2) := by
  have fin : X ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (h 1 one_pos)
  have k := sqrt_le_of_linear (x := X.toReal) hx (show 0 ≤ 4 * y by positivity) fun t ht => by
    refine (ENNReal.toReal_mono (by finiteness) (h t ht)).trans (le_of_eq ?_)
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp (disch := positivity) only [ENNReal.toReal_mul, ENNReal.toReal_ofReal, ENNReal.toReal_ofNat]
  rw [Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)] at k
  rw [← ENNReal.ofReal_toReal fin]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.1 k).2
theorem root_counts {X : ℝ≥0∞} {ε ε' : ℝ} (h0 : 0 ≤ ε) (h0' : 0 ≤ ε') {j q d h : ℕ}
    (l : ∀ lam : ℝ, 0 < lam → X ≤ .ofReal (1 + lam) * (.ofReal ε' + h * .ofReal ε) +
      .ofReal (1 + 1 / lam) * (4 * (j * q * d) * .ofReal ε)) :
    X ≤ .ofReal ((√(ε' + h * ε) + 2 * √(j * q * d * ε)) ^ 2) := by
  refine root_of_linear (by positivity) (by positivity) fun lam hl => (l lam hl).trans (le_of_eq ?_)
  simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul, ENNReal.ofReal_natCast, mul_assoc]
theorem work_mul {ε : ℝ} (h0 : 0 ≤ ε) (q d h : ℝ) : Core.work q d h * ε = (√(h * ε) + 2 * √(q * d * ε)) ^ 2 := by
  rw [Core.work, Real.sqrt_mul' _ h0, Real.sqrt_mul' _ h0, ← mul_assoc, ← add_mul, mul_pow, Real.sq_sqrt h0]

theorem family : Family := by
  rintro Q α σ ι R H₀ H w φ p s a o j q d h ε ε' h0 h0' ⟨B, hB, same⟩ s₀ sH off load one heap
  refine root_counts h0 h0' fun lam hl => ?_
  have := family_form (H := H) (w := w) (ε := .ofReal ε) s₀ (fun x s => by
    cases e : o x
    · simp [fun i => off i x s (by simp [e])]
    · simpa using load x s) (hB.2 ()) one heap B.start s hl
  rw [hB.1, ENNReal.ofReal_one, mul_one, mul_one] at this
  refine le_trans (le_of_eq (tsum_congr fun i => congrArg _ ?_)) this
  rw [same]
  exact mean_eq_form _ _ _ (hB.2 ()) (fun f s u => law_reads (sH i) u s) hB.1 s
end Vrf.Qrom
