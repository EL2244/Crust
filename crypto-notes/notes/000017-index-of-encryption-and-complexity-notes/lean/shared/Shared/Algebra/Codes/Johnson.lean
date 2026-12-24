import Shared.Algebra.Codes.Basic

/-! # The Johnson and Plotkin bounds

Both follow from the Cauchy–Schwarz inequality: vectors that all correlate with one vector must correlate with each other. -/

open Finset

namespace Code

variable {α ι A : Type*} [Fintype ι] [DecidableEq A]

/-- The squared length of a sum of `L` vectors whose pairwise inner products are at most `b`. -/
theorem sum_sq_sum_le (S : Finset α) (v : α → ι → ℝ) {b : ℝ} (hb : ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → ∑ i, v c i * v c' i ≤ b) :
    ∑ i, (∑ c ∈ S, v c i) ^ 2 ≤ ∑ c ∈ S, ∑ i, v c i * v c i + #S * ((#S - 1) * b) := by
  classical
  have e : ∑ i, (∑ c ∈ S, v c i) ^ 2 = ∑ c ∈ S, ∑ c' ∈ S, ∑ i, v c i * v c' i := by
    simp only [sq, sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun c _ => sum_comm
  rw [e, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun c hc => ?_
  have h := sum_le_sum fun c' (h : c' ∈ S.erase c) => hb c hc c' (mem_of_mem_erase h) (ne_of_mem_erase h).symm
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem hc, Nat.cast_sub (card_pos.2 ⟨c, hc⟩), Nat.cast_one] at h
  rw [← add_sum_erase S _ hc]
  linarith

/-- **Johnson's bound for sets**: `L` subsets of an `n`-set that have at least `a` elements each, and share at most `b ≤ a`
in pairs, satisfy `L (a² - n b) ≤ n (a - b)`. -/
theorem johnson_sets [DecidableEq ι] (S : Finset α) (T : α → Finset ι) {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hab : b ≤ a)
    (ha : ∀ c ∈ S, a ≤ #(T c)) (hb : ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → #(T c ∩ T c') ≤ b) :
    #S * (a ^ 2 - Fintype.card ι * b) ≤ Fintype.card ι * (a - b) := by
  have hn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simpa using mul_nonneg hn (sub_nonneg.2 hab)
  have hL : (1 : ℝ) ≤ #S := by exact_mod_cast card_pos.2 hS
  let v (c : α) (i : ι) : ℝ := if i ∈ T c then 1 else 0
  have hv (c c' : α) : ∑ i, v c i * v c' i = #(T c ∩ T c') := by
    rw [sum_congr rfl (g := fun i => if i ∈ T c ∩ T c' then 1 else 0) fun i _ => by
      by_cases h : i ∈ T c <;> by_cases h' : i ∈ T c' <;> simp [v, h, h']]
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  have h2 := sum_sq_sum_le S v (b := b) fun c hc c' hc' h => (hv c c').trans_le (hb c hc c' hc' h)
  have h1 : ∑ i, ∑ c ∈ S, v c i = ∑ c ∈ S, (#(T c) : ℝ) := by rw [sum_comm]; simp [v]
  have cs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := fun i => ∑ c ∈ S, v c i)
  have hs : #S * a ≤ ∑ c ∈ S, (#(T c) : ℝ) := by rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum ha
  simp only [hv, inter_self] at h2
  rw [h1, card_univ] at cs
  have main := cs.trans (mul_le_mul_of_nonneg_left h2 hn)
  generalize ∑ c ∈ S, (#(T c) : ℝ) = s at main hs
  generalize (#S : ℝ) = L at *
  generalize (Fintype.card ι : ℝ) = n at *
  -- `s (s - n)` grows with `s` once `s ≥ n`, and below that the claim is trivial.
  suffices a * (L * a - n) ≤ n * ((L - 1) * b) by nlinarith
  rcases le_total (L * a) n with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos ha0 (by linarith)).trans (mul_nonneg hn (mul_nonneg (by linarith) hb0))
  · refine le_of_mul_le_mul_left ?_ (show 0 < L by linarith)
    nlinarith [mul_nonneg (sub_nonneg.2 hs) (show 0 ≤ s + L * a - n by linarith)]

/-- **Johnson's bound** over any alphabet. If codewords agree with each other in at most `b` of the `n` positions, then the
number `L` of those that agree with `y` in at least `a ≥ b` satisfies `L (a² - n b) ≤ n (a - b)`. -/
theorem DistanceAtLeast.johnson {C : Set (ι → A)} {a b : ℝ} (h : DistanceAtLeast C (Fintype.card ι - b)) (hb : 0 ≤ b)
    (hab : b ≤ a) (y : ι → A) (S : Finset (ι → A)) (hS : ∀ c ∈ S, c ∈ C ∧ hammingDist y c ≤ Fintype.card ι - a) :
    #S * (a ^ 2 - Fintype.card ι * b) ≤ Fintype.card ι * (a - b) := by
  classical
  have agree (x z : ι → A) : (#{i | x i = z i} : ℝ) + hammingDist x z = Fintype.card ι := by
    exact_mod_cast card_agree_add_hammingDist x z
  refine johnson_sets S (fun c => {i | y i = c i}) (hb.trans hab) hb hab (fun c hc => ?_) fun c hc c' hc' hne => ?_
  · linarith [agree y c, (hS c hc).2]
  · refine le_trans (Nat.cast_le.2 (card_le_card (t := {i | c i = c' i}) fun i hi => ?_)) ?_
    · simp only [mem_inter, mem_filter, mem_univ, true_and] at hi ⊢
      exact hi.1.symm.trans hi.2
    · linarith [agree c c', h c (hS c hc).1 c' (hS c' hc').1 hne]

/-- A code of relative distance `1 - β` is list-decodable from agreement `γ > √β`, with lists of size `(γ - β) / (γ² - β)`. -/
theorem DistanceAtLeast.listDecodable [Nonempty ι] {C : Set (ι → A)} {β γ : ℝ} {L : ℕ}
    (h : DistanceAtLeast C ((1 - β) * Fintype.card ι)) (hβ : 0 ≤ β) (hβγ : β ≤ γ) (hL : γ - β < (L + 1) * (γ ^ 2 - β)) :
    ListDecodable C (1 - γ) L := by
  intro y S hS
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have key := DistanceAtLeast.johnson (a := γ * Fintype.card ι) (b := β * Fintype.card ι)
    (h.mono (fun _ hc => hc) (by linarith)) (by positivity) (mul_le_mul_of_nonneg_right hβγ hn.le) y S
    fun c hc => ⟨(hS c hc).1, by linarith [(hS c hc).2]⟩
  have h1 : #S * (γ ^ 2 - β) ≤ γ - β := le_of_mul_le_mul_left (by linarith) (mul_pos hn hn)
  have hpos : 0 ≤ γ ^ 2 - β := by
    by_contra hneg
    linarith [mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ L + 1 by positivity) (not_le.1 hneg).le]
  have : (#S : ℝ) < L + 1 := lt_of_mul_lt_mul_right (h1.trans_lt hL) hpos
  exact Nat.le_of_lt_succ (by exact_mod_cast this)

/-! ## Binary codes -/

/-- Binary words, as vectors of signs, have inner product `n - 2 d` if their distance is `d`. -/
theorem exists_signs [Fintype A] (hA : Fintype.card A = 2) :
    ∃ v : (ι → A) → ι → ℝ, ∀ x y, ∑ i, v x i * v y i = Fintype.card ι - 2 * hammingDist x y := by
  obtain ⟨e⟩ : Nonempty (A ≃ Bool) := Fintype.card_eq.1 hA
  have h (a b : A) : (if e a then -1 else 1 : ℝ) * (if e b then -1 else 1) = 1 - 2 * ((if a = b then 0 else 1 : ℕ) : ℝ) := by
    simp only [← e.injective.eq_iff (a := a) (b := b)]
    cases e a <;> cases e b <;> norm_num
  refine ⟨fun x i => if e (x i) then -1 else 1, fun x y => ?_⟩
  simp only [h, sum_sub_distrib, ← mul_sum, hammingDist_eq_sum, Nat.cast_sum, sum_const, card_univ, nsmul_eq_mul, mul_one]

/-- **Plotkin's bound**: `M` binary words of length `n` at distance at least `d` from each other satisfy `M (2 d - n) ≤ 2 d`. -/
theorem plotkin [Fintype A] (hA : Fintype.card A = 2) {S : Finset (ι → A)} {d : ℝ} (hd : 0 ≤ d)
    (h : DistanceAtLeast (S : Set (ι → A)) d) : #S * (2 * d - Fintype.card ι) ≤ 2 * d := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp only [card_empty, Nat.cast_zero, zero_mul]; linarith
  obtain ⟨v, hv⟩ := exists_signs (ι := ι) hA
  have h2 := (sum_nonneg fun i _ => sq_nonneg _).trans (sum_sq_sum_le S v (b := Fintype.card ι - 2 * d)
    fun c hc c' hc' hne => by linarith [hv c c', h c hc c' hc' hne])
  simp only [hv, hammingDist_self, Nat.cast_zero, mul_zero, sub_zero, sum_const, nsmul_eq_mul] at h2
  exact le_of_mul_le_mul_left (by linarith) (show (0 : ℝ) < #S by exact_mod_cast card_pos.2 hS)

/-- **Johnson's bound for binary codes.** If the relative distance is at least `(1 - β) / 2`, then the number `L` of codewords
within relative distance `(1 - γ) / 2` of a word satisfies `L (γ² - β) ≤ 1 - β`. -/
theorem DistanceAtLeast.johnson_binary [Nonempty ι] [Fintype A] (hA : Fintype.card A = 2) {C : Set (ι → A)} {β γ : ℝ}
    (h : DistanceAtLeast C ((1 - β) / 2 * Fintype.card ι)) (hβ : β ≤ 1) (hγ : 0 ≤ γ) (y : ι → A) (S : Finset (ι → A))
    (hS : ∀ c ∈ S, c ∈ C ∧ hammingDist y c ≤ (1 - γ) / 2 * Fintype.card ι) : #S * (γ ^ 2 - β) ≤ 1 - β := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [card_empty, Nat.cast_zero, zero_mul]; linarith
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hL : (0 : ℝ) < #S := by exact_mod_cast card_pos.2 hne
  obtain ⟨v, hv⟩ := exists_signs (ι := ι) hA
  have h2 := sum_sq_sum_le S v (b := β * Fintype.card ι)
    fun c hc c' hc' hne => by linarith [hv c c', h c (hS c hc).1 c' (hS c' hc').1 hne]
  simp only [hv, hammingDist_self, Nat.cast_zero, mul_zero, sub_zero, sum_const, nsmul_eq_mul] at h2
  have h1 : #S * (γ * Fintype.card ι) ≤ ∑ i, v y i * ∑ c ∈ S, v c i := by
    simp only [mul_sum]
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun c hc => by linarith [hv y c, (hS c hc).2]
  have hy : ∑ i, v y i ^ 2 = Fintype.card ι := by simp [sq, hv]
  have cs := sum_mul_sq_le_sq_mul_sq univ (v y) fun i => ∑ c ∈ S, v c i
  rw [hy] at cs
  have := ((pow_le_pow_left₀ (by positivity) h1 2).trans cs).trans (mul_le_mul_of_nonneg_left h2 hn.le)
  exact le_of_mul_le_mul_left (by linarith) (mul_pos hL (mul_pos hn hn))

end Code
