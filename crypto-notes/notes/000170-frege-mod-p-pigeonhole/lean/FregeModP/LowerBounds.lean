import FregeModP.SmallRank
import FregeModP.Counting
import FregeModP.LowerBounds.Asymptotics
import FregeModP.LowerBounds.Pigeons
/-!
# The lower bounds (Section 11)

The two halves meet. A refutation of size S would let only a share 2 S² p^-t of the dimension survive
(`small_rank`). On a suitable board, a share 1/(2n) does survive (`large_rank`). So every CNF that follows in low
degree from the equations of that board is hard, and the pigeonhole principles do (`LowerBounds/Pigeons`).
-/
noncomputable section
namespace FregeModP
open ProofSystems Filter Real
open scoped Nat
variable {p K c : ℕ} {V : Type}

theorem System.NeedsSize.mono {F : System p} {Φ Ψ : CNF V} {d : ℕ} {S S' : ℝ} (h : F.NeedsSize Φ d S) (le : S' ≤ S)
    (fewer : Ψ ⊆ Φ := by exact List.Subset.refl _) : F.NeedsSize Ψ d S' :=
  fun lines refutation => le.trans (h lines (refutation.mono fewer le_rfl))

/-- **Theorem 11.1.** -/
theorem explicit_bound : ExplicitBound := by
  intro p prime F
  obtain ⟨C, hC, few_survive⟩ := small_rank p prime F
  refine ⟨C, hC, fun a ha s hs t ht n hn V Φ c hc interprets d degree lines refutation => ?_⟩
  obtain ⟨dimension, k, many_survive⟩ := large_rank p prime a ha s hs n hn _ rfl
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 (lt_of_lt_of_le (by positivity) hn)
  have M_pos : 0 < √((n + a * p ^ s)! * n !) := sqrt_pos.2 (by simp [Nat.factorial_pos])
  generalize √((n + a * p ^ s)! * n !) = M at *
  have compare : p ^ t * (M / (2 * n)) ≤ 2 * (proofSize lines : ℝ) ^ 2 * M := calc
    _ ≤ (p : ℝ) ^ t * (board p (n + a * p ^ s) n).rank k (k + (2 ^ s - 1)) := by gcongr
    _ ≤ 2 * (proofSize lines : ℝ) ^ 2 * ⌊M⌋₊ := by
      exact_mod_cast few_survive _ _ V Φ c hc interprets d lines refutation k t ht (2 ^ s - 1) (by omega) ⌊M⌋₊
        fun j _ => Nat.le_floor (dimension j)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.floor_le M_pos.le) (by positivity)
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at compare
  rw [sqrt_le_left (by positivity), div_le_iff₀ (by positivity)]
  exact le_of_mul_le_mul_right (by linarith) M_pos

/-- Theorem 11.1 for the largest `s` and for t = ⌈3 x⌉. The size is at least 2^x as long as O(x)^(d+1), the degree of
the approximation, is at most n^ε, the degree of the design. -/
theorem bound_of_degree (prime : p.Prime) (F : System p) (hK : 1 ≤ K) (hc : 1 ≤ c) :
    ∃ κ ≥ (1 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ a ∈ Set.Icc 1 K, ∀ (V : Type) (Φ : CNF V),
      (board p (n + a * p ^ doublings p K n) n).Interprets c Φ →
      ∀ d, ∀ x ≥ logb 2 (4 * n), κ * (4 * p * x) ^ (d + 1) ≤ (n : ℝ) ^ ε p → F.NeedsSize Φ d (2 ^ x) := by
  obtain ⟨C, hC, explicit⟩ := explicit_bound p prime F
  obtain ⟨κ, hκ, design⟩ := rpow_le_two_pow_doublings p hK
  refine ⟨κ * (C * c : ℕ), one_le_mul_of_one_le_of_one_le hκ (Nat.one_le_cast.2 (Nat.mul_pos hC hc)), ?_⟩
  filter_upwards [design, isGreatest_doublings p hK, eventually_ge_atTop 1]
    with n design ⟨hs, fits, _⟩ hn a ⟨ha, haK⟩ V Φ interprets d x hx degree
  replace hn : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  replace hx : 4 * n ≤ (2 : ℝ) ^ x := (logb_le_iff_le_rpow one_lt_two (by positivity)).1 hx
  have one_le : 1 ≤ x := (rpow_le_rpow_left_iff one_lt_two).1 (by rw [rpow_one]; linarith)
  have gate : (((p - 1) * ⌈3 * x⌉₊ : ℕ) : ℝ) ≤ 4 * p * x := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 3 * x by linarith)
    rw [Nat.cast_mul, mul_comm 4, mul_assoc]
    exact mul_le_mul (Nat.cast_le.2 (p.sub_le 1)) (by linarith) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine (explicit a ha _ hs ⌈3 * x⌉₊ (Nat.ceil_pos.2 (by linarith)) n (le_trans (by gcongr) fits) V Φ c hc interprets d
    ?_).mono (le_sqrt_of_sq_le ?_)
  · have := lt_of_le_of_lt (b := κ * (C * c : ℕ) * (4 * p * x) ^ (d + 1))
      (a := κ * (C * c : ℕ) * ((p - 1) * ⌈3 * x⌉₊ : ℕ) ^ (d + 1)) (by gcongr) (degree.trans_lt design)
    rw [mul_assoc] at this
    exact_mod_cast lt_of_mul_lt_mul_left this (by linarith)
  · rw [le_div_iff₀ (by positivity)]
    calc ((2 : ℝ) ^ x) ^ 2 * (4 * n) ≤ (2 ^ x) ^ 2 * 2 ^ x := by gcongr
      _ = 2 ^ (3 * x) := by rw [show 3 * x = x + x + x by ring, rpow_add two_pos, rpow_add two_pos, sq]
      _ ≤ 2 ^ ⌈3 * x⌉₊ := rpow_natCast 2 _ ▸ rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
      _ ≤ p ^ ⌈3 * x⌉₊ := pow_le_pow_left₀ zero_le_two (by exact_mod_cast prime.two_le) _

/-- **Corollary 11.2.** A CNF with an interpretation on the board needs size 2^Ω(n^(ε/(d+1))). -/
theorem asymptotic_bound : AsymptoticBound := by
  intro p prime F d K hK c hc
  obtain ⟨κ, hκ, bound⟩ := bound_of_degree prime F hK hc
  have p_pos : (0 : ℝ) < p := Nat.cast_pos.2 prime.pos
  obtain ⟨γ, hγ, eq⟩ : ∃ γ > 0, 4 * p * γ = κ⁻¹ := ⟨κ⁻¹ / (4 * p), by positivity, by field_simp⟩
  have log_le (e : ℝ) (he : 0 < e) : ∀ᶠ n : ℕ in atTop, logb 2 (4 * n) ≤ γ * (n : ℝ) ^ e := by growth
  refine ⟨γ, hγ, ?_⟩
  filter_upwards [bound, log_le (ε p / (d + 1)) (div_pos (ε_pos p) (by positivity))]
    with n bound large a ha V Φ interprets
  refine bound a ha V Φ interprets d _ large ?_
  have root : ((n : ℝ) ^ (ε p / (d + 1))) ^ (d + 1) = (n : ℝ) ^ ε p := by
    rw [← rpow_natCast, ← rpow_mul n.cast_nonneg, Nat.cast_succ, div_mul_cancel₀ _ (by positivity)]
  rw [← mul_assoc, eq, mul_pow, root, ← mul_assoc, pow_succ', mul_inv_cancel_left₀ (by positivity)]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hκ))

/-! ## Pigeonhole principles -/

/-- Corollary 11.2 for the surplus p^s and for clauses that look at one vertex. -/
theorem bound_of_locallyTrue (prime : p.Prime) (F : System p) (d : ℕ) :
    ∃ γ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ {V : Type} {Φ : CNF V} {x : Matching (n + p ^ doublings p 1 n) n → V → Bool},
      LocallyTrue 1 x Φ → F.NeedsSize Φ d (2 ^ (γ * (n : ℝ) ^ (ε p / (d + 1)))) := by
  obtain ⟨γ, hγ, bound⟩ := asymptotic_bound p prime F d 1 le_rfl 2 one_le_two
  refine ⟨γ, hγ, bound.mono fun n bound V Φ x h => bound 1 (by simp) V Φ ?_⟩
  rw [one_mul]
  exact h.interprets

/-- **Theorem 1.1.** A bijection between n + p^s pigeons and n holes would also seat n + 1 of them. -/
theorem pigeonhole_lower_bound : PigeonholeLowerBound := by
  intro p prime F d
  obtain ⟨γ, hγ, bound⟩ := bound_of_locallyTrue prime F d
  refine ⟨γ, hγ, bound.mono fun n bound => ?_⟩
  have functional := bound (locallyTrue_FPHP (Nat.add_le_add_left (Nat.pow_pos prime.pos) n))
  exact ⟨functional.mono le_rfl (List.subset_append_left ..), functional⟩

/-- **Theorem 11.3.** -/
theorem onto_lower_bound : OntoLowerBound := by
  intro p prime F d
  obtain ⟨γ, hγ, bound⟩ := bound_of_locallyTrue prime F d
  refine ⟨γ, hγ, ?_⟩
  filter_upwards [bound, isGreatest_doublings (K := 1) p le_rfl] with n bound ⟨_, greatest⟩
  exact ⟨_, greatest, bound (locallyTrue_ontoFPHP _ n)⟩

/-- **Corollary 11.4.** Take x = (k + 2) log n. -/
theorem growing_depth : GrowingDepth := by
  intro p prime F γ hγ k
  obtain ⟨κ, hκ, bound⟩ := bound_of_degree (K := 1) (c := 2) prime F le_rfl one_le_two
  have large : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ n ∧ logb 2 (4 * n) ≤ 2 * logb 2 n := by growth
  filter_upwards [bound, large, log_pow_depth_le (κ := κ) (a := 4 * p * (k + 2)) (ε_pos p) hγ (by linarith)
    (by positivity)] with n bound ⟨hn, large⟩ degree d hd
  have log_nonneg := logb_nonneg one_lt_two hn
  refine (bound 1 (by simp) _ _ (locallyTrue_FPHP (by simp [Nat.one_le_pow _ _ prime.pos])).interprets d
    ((k + 2) * logb 2 n) (large.trans (by gcongr; simp)) (by simpa only [mul_assoc] using degree d hd)).mono ?_
  rw [mul_comm, rpow_mul zero_le_two, rpow_logb two_pos (by norm_num) (by linarith), ← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le hn (by linarith)

/-- Without the empty clause, the constant 0 cannot be the only line. -/
theorem needsSize_two (F : System p) {Φ : CNF V} (h : [] ∉ Φ) (d : ℕ) : F.NeedsSize Φ d 2 := by
  rintro lines ⟨derivation, false_mem, -⟩
  suffices 2 ≤ lines.length by exact_mod_cast this.trans (length_le_proofSize lines)
  match lines, derivation with
  | _ :: _ :: _, _ => simp
  | [A], .cons (premises := premises) _ infers derived =>
    obtain ⟨x, true_at⟩ : ∃ x, A.eval x = true := by
      cases infers with
      | hypothesis clause =>
        obtain ⟨_ | ⟨l, C⟩, hC, clause⟩ := clause
        exacts [absurd hC h, ⟨fun _ => l.2, (clause.eval_iff _).2 ⟨l, .head _, rfl⟩⟩]
      | modAxiom h => exact ⟨fun _ => true, h.eval _⟩
      | @rule r σ =>
        have : r.premises = [] := by simpa using derived
        exact ⟨fun _ => true, (Formula.eval_subst ..).trans (r.sound _ (by simp [this]))⟩
    simp [← List.mem_singleton.1 false_mem, Formula.eval] at true_at

/-- **Corollary 11.5.** Use m - n copies of one board with n/(m - n) holes. -/
theorem many_pigeons : ManyPigeons := by
  intro p prime F d
  obtain ⟨γ, hγ, bound⟩ := bound_of_locallyTrue prime F d
  obtain ⟨n₀, bound⟩ := eventually_atTop.1 bound
  have he : 0 < ε p / (d + 1) := div_pos (ε_pos p) (by positivity)
  generalize ε p / (d + 1) = e at *
  refine ⟨min (γ / 2 ^ e) (1 / (n₀ + 1) ^ e), by positivity, fun m n more twice => ?_⟩
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le more.le
  have hb : 0 < b := by omega
  have ratio : (n / b : ℝ) < (n / b : ℕ) + 1 := by
    simpa only [Nat.floor_div_eq_div] using Nat.lt_floor_add_one (n / b : ℝ)
  rw [Nat.cast_add, add_sub_cancel_left]
  rcases le_total n₀ (n / b) with large | small
  · have blocks := locallyTrue_seatInBlocks (m := n / b + p ^ doublings p 1 (n / b)) hb
      (Nat.lt_add_of_pos_right (Nat.pow_pos prime.pos)) (Nat.div_mul_le_self n b)
    have : (1 : ℝ) ≤ (n / b : ℕ) := Nat.one_le_cast.2 (Nat.div_pos (by omega) hb)
    exact (bound _ large blocks).mono (two_rpow_le_of_le_mul hγ.le he.le two_pos (min_le_left ..) (by positivity)
      (by linarith))
  · have : ((n / b : ℕ) : ℝ) ≤ n₀ := Nat.cast_le.2 small
    exact (needsSize_two F (nil_notMem_FPHP (by omega)) d).mono <|
      (two_rpow_le_of_le_mul (y := 1) zero_le_one he.le (by positivity) (min_le_right ..) (by positivity)
        (by linarith)).trans (by simp)

end FregeModP
