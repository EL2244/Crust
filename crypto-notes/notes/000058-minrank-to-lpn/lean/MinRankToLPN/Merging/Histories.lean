import MinRankToLPN.Merging.Survival

/-!
# A bit rarely survives many generations (Lemma 11.3)

We follow one bit of the position through the generations, with all colours chosen at random. A critical branching process dies out
slowly: after `k` generations, a node reads the bit with probability `O(√(g / k))`.
-/

noncomputable section
namespace MinRankToLPN.Merging
open Generation

variable (g : ℕ) [NeZero g] (Idx : Type) [Fintype Idx]

/-- The history of one bit says which nodes of each generation read it, and to which factor each product deals it. -/
structure History : Type where
  readers : ∀ j, Set (generation g Idx j).Node
  colour : ∀ j, (generation g Idx j).Node × Idx → Fin g

variable {g Idx} in
/-- Pass the bit down from generation `j` to the next. -/
def History.passDown (H : History g Idx) (j : ℕ) (colour : (generation g Idx j).Node × Idx → Fin g) : History g Idx :=
  ⟨Function.update H.readers (j + 1) (heirs colour (H.readers j)), Function.update H.colour j colour⟩

/-- The history of a bit that is dealt out in generation `b`, and then passed down `n` times with independent uniform colours. -/
def randomHistory (b : ℕ) : ℕ → Law (History g Idx)
  | 0 => .pure ⟨fun _ => Set.univ, fun _ _ => 0⟩
  | n + 1 => ((unif (Fin g)).iid ((generation g Idx (b + n)).Node × Idx)).bind fun colour =>
    (randomHistory b n).map fun H => H.passDown (b + n) colour

variable {g Idx} {b n k : ℕ}

theorem History.passDown_succ (H : History g Idx) (j : ℕ) (colour) :
    (H.passDown j colour).readers (j + 1) = heirs colour (H.readers j) :=
  Function.update_self _ _ _

theorem History.passDown_of_le {i j : ℕ} (le : i ≤ j) (H : History g Idx) (colour) :
    (H.passDown j colour).readers i = H.readers i :=
  Function.update_of_ne (by omega) _ _

theorem History.colour_passDown (H : History g Idx) (j : ℕ) (colour) : (H.passDown j colour).colour j = colour :=
  Function.update_self _ _ _

theorem History.colour_passDown_of_lt {i j : ℕ} (lt : i < j) (H : History g Idx) (colour) :
    (H.passDown j colour).colour i = H.colour i :=
  Function.update_of_ne lt.ne _ _

/-- All nodes up to generation `b` read the bit. Up to generation `G`, it is passed down according to the colours. -/
def History.Possible (H : History g Idx) (b G : ℕ) : Prop :=
  (∀ j ≤ b, ∀ P, P ∈ H.readers j) ∧ ∀ j < G, heirs (H.colour j) (H.readers j) ⊆ H.readers (j + 1)

theorem possible_of_mem_support {H : History g Idx} (mem : H ∈ (randomHistory g Idx b n).support) : H.Possible b (b + n) := by
  induction n generalizing H with
  | zero =>
    obtain rfl : H = ⟨fun _ => Set.univ, fun _ _ => 0⟩ := by simpa [randomHistory] using mem
    exact ⟨fun _ _ _ => trivial, fun _ _ _ _ => trivial⟩
  | succ n ih =>
    rw [randomHistory] at mem
    obtain ⟨colour, -, mem⟩ := Law.mem_support_bind.1 mem
    obtain ⟨H, drawn, rfl⟩ := Law.mem_support_map.1 mem
    refine ⟨fun j hj => H.passDown_of_le (hj.trans (b.le_add_right n)) colour ▸ (ih drawn).1 j hj, fun j hj => ?_⟩
    rw [H.passDown_of_le (i := j) (by omega)]
    obtain rfl | lt : j = b + n ∨ j < b + n := by omega
    · rw [H.colour_passDown]
      exact (H.passDown_succ _ colour).ge
    · rw [H.passDown_of_le (i := j + 1) lt, H.colour_passDown_of_lt lt]
      exact (ih drawn).2 j lt

theorem rarely_randomHistory {t γ : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (γ1 : 1 ≤ γ) (small : γ ^ 2 ≤ 1 + t ^ 2 / 4 * (1 / (2 * g)))
    (le : k ≤ n) : (generation g Idx (b + k)).Rarely t γ (1 / γ ^ k) ((randomHistory g Idx b n).map fun H => H.readers (b + k)) := by
  have pos : 0 < γ := by linarith
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    rw [pow_zero, div_one]
    exact rarely_one t0 γ1 _
  | succ n ih =>
    have marginal (j : ℕ) : ((randomHistory g Idx b (n + 1)).map fun H => H.readers j) =
        ((unif (Fin g)).iid _).bind fun colour => (randomHistory g Idx b n).map fun H => (H.passDown (b + n) colour).readers j := rfl
    obtain rfl | le : k = n + 1 ∨ k ≤ n := by omega
    · have step := ih le_rfl
      rw [show 1 / γ ^ n = 1 / γ ^ (n + 1) * γ by rw [pow_succ]; field_simp] at step
      rw [← add_assoc]
      simp only [marginal, History.passDown_succ]
      exact step.next t0 t1 γ1 small
    · simpa only [marginal, History.passDown_of_le (Nat.add_le_add_left le b), Law.bind_const] using ih le

/-- A rate of growth that halves the error in `k` generations. -/
theorem exists_rate (large : 48 ≤ k) : ∃ γ : ℝ, 1 ≤ γ ∧ γ ^ 2 = 1 + 25 / 8 / (k + 2) ∧ 2 ≤ γ ^ k := by
  have large : (48 : ℝ) ≤ k := by exact_mod_cast large
  have pos : (0 : ℝ) < 25 / 8 / (k + 2) := by positivity
  have three : (3 : ℝ) ≤ k * (25 / 8 / (k + 2)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
    linarith
  generalize (25 / 8 / (k + 2) : ℝ) = c at pos three
  have square : √(1 + c) ^ 2 = 1 + c := Real.sq_sqrt (by linarith)
  have bernoulli : 1 + k * c ≤ (√(1 + c) ^ k) ^ 2 := by
    rw [← pow_mul, pow_mul', square]
    exact one_add_mul_le_pow (by linarith) k
  have nonneg := Real.sqrt_nonneg (1 + c)
  exact ⟨_, by nlinarith, square, by nlinarith [pow_nonneg nonneg k]⟩

/-- **Lemma 11.3,** with 10 in place of the constant 4.5. -/
theorem pr_reads_le (le : k ≤ n) (P : (generation g Idx (b + k)).Node) :
    ((randomHistory g Idx b n).pr fun H => P ∈ H.readers (b + k)) ≤ 10 * √(g / (k + 1)) := by
  have g1 : (1 : ℝ) ≤ g := Nat.one_le_cast.2 (NeZero.pos g)
  have square : √(g / (k + 1)) ^ 2 = (g / (k + 1) : ℝ) := Real.sq_sqrt (by positivity)
  have nonneg := Real.sqrt_nonneg (g / (k + 1))
  generalize √(g / (k + 1)) = θ at square nonneg
  rcases le_total 1 (10 * θ) with early | small
  · exact (Law.pr_le_one _ _).trans early
  have late : (99 : ℝ) ≤ k := by
    have : (g / (k + 1) : ℝ) ≤ 1 / 100 := square.ge.trans (by nlinarith)
    linarith [(div_le_iff₀ (by positivity)).1 this]
  have late : 99 ≤ k := by exact_mod_cast late
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨γ, γ1, rate, grown⟩ := exists_rate (k := k) (by omega)
  have rarely := rarely_randomHistory (g := g) (Idx := Idx) (b := b) (t := 5 * θ) (by linarith) (by linarith) γ1
    (le_of_eq (by rw [rate, mul_pow, square]; push_cast; field_simp; ring)) le
  refine (rarely.pr_mem_le ?_ P).trans (by linarith)
  have pos : 0 < γ := by linarith
  exact le_of_eq_of_le (by rw [pow_succ]; field_simp) (one_div_le_one_div_of_le two_pos grown)

/-- The colour is independent of the earlier generations, so a given factor of a product gets the bit `g` times less often. -/
theorem pr_dealt_le (lt : k < n) (β : (generation g Idx (b + k)).Node × Idx) (u : Fin g) :
    ((randomHistory g Idx b n).pr fun H => β.1 ∈ H.readers (b + k) ∧ H.colour (b + k) β = u) ≤ 1 / g * (10 * √(g / (k + 1))) := by
  classical
  induction n with
  | zero => omega
  | succ n ih =>
    rw [randomHistory, Law.pr_bind]
    obtain rfl | lt : k = n ∨ k < n := by omega
    · simp only [Law.pr_map, History.passDown_of_le le_rfl, History.colour_passDown]
      refine (Law.ex_mono _ (ψ := fun colour => if colour β = u then 10 * √(g / (k + 1)) else 0) fun colour => ?_).trans_eq ?_
      · split_ifs with dealt
        · exact (Law.pr_mono _ fun _ h => h.1).trans (pr_reads_le le_rfl β.1)
        · simp [dealt]
      · rw [Law.ex_ite, mul_zero, add_zero, Law.iid, Law.pr_pi_apply (fun _ => unif (Fin g)) β (· = u), ← Law.mass_def, mass_unif,
          Fintype.card_fin]
    · simp only [Law.pr_map, History.passDown_of_le (Nat.add_le_add_left lt.le b),
        History.colour_passDown_of_lt (Nat.add_lt_add_left lt b), Law.ex_const]
      exact ih lt

end MinRankToLPN.Merging
