import ParamCounts.FamilyDefinitions
import ParamCounts.PrimeChainCount
/-! Three kinds of cuts bound the points of one piece. -/
open Finset MvPolynomial
open scoped Classical Polynomial
namespace SeedParamCount
variable {K τ D ι : Type} [Field K] [Fintype τ] [Fintype D]

lemma pigeon {T : Type} (S : Finset T) {Q : Finset ι} (r : ι → T → Prop) {θ : ℕ} (hθ : 0 < θ)
    (hQ : Q.Nonempty) (h : ∀ i ∈ Q, θ ≤ #{t ∈ S | r i t}) :
    ∃ t ∈ S, (#Q * θ : ℝ) ≤ #S * #{i ∈ Q | r i t} := by
  obtain ⟨i, hi⟩ := hQ
  obtain ⟨t, ht⟩ := card_pos.1 (hθ.trans_le (h i hi))
  obtain ⟨t, ht, hm⟩ := exists_max_image S (fun t => #{i ∈ Q | r i t}) ⟨t, (mem_filter.1 ht).1⟩
  exact ⟨t, ht, by exact_mod_cast card_mul_le_card_mul r h hm⟩

theorem piece {x : D → K} (hx : Function.Injective x) {W : D → MvPolynomial τ K}
    {d₃ N A m δ κ' ρ : ℕ} (h3 : 1 ≤ d₃) (hW : ∀ u, (W u).totalDegree ≤ d₃) (hN : 1 ≤ N) (hNA : N ≤ A)
    (hκ : Fintype.card τ = κ' + (ρ + 1)) (Y : Finset K) (Ps : Finset ι)
    {a : ι → τ → K} {g : ι → K[X]} (ha : Set.InjOn a Ps) (hY : ∀ i ∈ Ps, ∀ t, a i t ∈ Y)
    (hg : ∀ i ∈ Ps, (g i).degree < N) (hA : ∀ i ∈ Ps, A ≤ #(agr x W (a i) (g i))) {M Γ : ℝ}
    (hM : ∀ i ∈ Ps, #{i' ∈ Ps | agr x W (a i) (g i) ⊆ agr x W (a i') (g i')} ≤ M)
    (hΓ : δ * Fintype.card D ≤ Γ * (A - N + 1)) (hΓ' : Fintype.card D * d₃ ≤ Γ) (hne : Ps.Nonempty)
    (hδ : 0 < δ) (hm : 0 < m) {y : ι → K} {E : MvPolynomial (Option τ) K}
    {F : D → MvPolynomial (Option τ) K} (hE : E ≠ 0) (hEd : E.totalDegree ≤ m)
    (hFd : ∀ u, (F u).totalDegree ≤ δ) (hz : ∀ i ∈ Ps, eval (fun o => o.elim (y i) (a i)) E = 0)
    (hF : ∀ i ∈ Ps, ∀ u, eval (fun o => o.elim (y i) (a i)) (F u) = 0 ↔ u ∈ agr x W (a i) (g i)) :
    #Ps ≤ m * (Γ ^ ρ * max (Γ * #Y ^ κ') M) := by
  obtain ⟨i₀, hi₀⟩ := hne
  obtain ⟨t₀⟩ : Nonempty τ := Fintype.card_pos_iff.1 (by omega)
  have Y1 : (1 : ℝ) ≤ #Y := by exact_mod_cast card_pos.2 ⟨_, hY i₀ hi₀ t₀⟩
  have n1 : 1 ≤ Fintype.card D := hN.trans (hNA.trans ((hA i₀ hi₀).trans (card_le_univ _)))
  have Γ1 : 1 ≤ Γ := le_trans (by exact_mod_cast Nat.mul_pos n1 h3) hΓ'
  have m1 : 1 ≤ max (Γ * #Y ^ κ') M :=
    le_max_of_le_left (one_le_mul_of_one_le_of_one_le Γ1 (one_le_pow₀ Y1))
  let c : ℕ → ℝ := fun j => if j ≤ κ' then #Y ^ j else Γ ^ (j - κ' - 1) * max (Γ * #Y ^ κ') M
  have hc : ∀ j, 1 ≤ c j := fun j => by
    simp only [c]; split_ifs
    exacts [one_le_pow₀ Y1, one_le_mul_of_one_le_of_one_le (one_le_pow₀ Γ1) m1]
  have := count (P := fun i o => Option.elim o (y i) (a i)) (κ := κ' + (ρ + 1)) (by simp [hκ]) Ps
    (fun i hi i' hi' e => ha hi hi' (funext fun t => congrFun e (some t))) c hc ?_ hE hm hEd hz
  · simpa [c, show κ' + (ρ + 1) - κ' - 1 = ρ by omega] using this
  intro j p Q hQ hp
  obtain rfl | hQn := Q.eq_empty_or_nonempty
  · exact .inl (by simpa using zero_le_one.trans (hc _))
  have c0 : 0 ≤ c j := zero_le_one.trans (hc _)
  by_cases hj : j < κ'
  · by_cases h : ∀ t, ∃ b, X (some t) - C b ∈ p
    · choose b hb using h
      have e : ∀ i ∈ Q, a i = b := fun i hi => funext fun t => by
        simpa [sub_eq_zero] using hp i hi _ (hb t)
      have : #Q ≤ 1 := card_le_one.2 fun i hi i' hi' =>
        ha (hQ hi) (hQ hi') ((e i hi).trans (e i' hi').symm)
      exact .inl (le_trans (by exact_mod_cast this) (hc _))
    · push Not at h
      obtain ⟨t, ht⟩ := h
      obtain ⟨b, -, hb⟩ := pigeon Y (fun i b => eval (fun o => Option.elim o (y i) (a i))
        (X (some t) - C b) = 0) one_pos hQn fun i hi =>
          card_pos.2 ⟨a i t, mem_filter.2 ⟨hY i (hQ hi) t, by simp⟩⟩
      refine .inr ⟨_, ht b, 1, one_pos, deg_coord _ _, ?_⟩
      have e : c (j + 1) = c j * #Y := by simp only [c, ite_eq_left hj.le, ite_eq_left (Nat.succ_le_of_lt hj), pow_succ]
      rw [e]
      convert mul_le_mul_of_nonneg_left hb c0 using 1 <;> ring
  have e1 : Γ * c j ≤ c (j + 1) := by
    simp only [c, ite_eq_right (show ¬ j + 1 ≤ κ' by omega)]
    split_ifs with h
    · obtain rfl : j = κ' := by omega
      simp
    · rw [show j + 1 - κ' - 1 = j - κ' - 1 + 1 by omega, pow_succ]
      exact le_of_eq (by ring)
  have e2 : M ≤ c (j + 1) := by
    simp only [c, ite_eq_right (show ¬ j + 1 ≤ κ' by omega)]
    exact (le_max_right _ _).trans (le_mul_of_one_le_left (zero_le_one.trans m1) (one_le_pow₀ Γ1))
  have fin : ∀ (q d : ℕ), #Q * d ≤ Γ * q → #Q * (c j * d) ≤ c (j + 1) * q := fun q d h =>
    calc (#Q * (c j * d) : ℝ) = c j * (#Q * d) := by ring
      _ ≤ c j * (Γ * q) := mul_le_mul_of_nonneg_left h c0
      _ = Γ * c j * q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right e1 (Nat.cast_nonneg _)
  have le_n : ∀ S : Finset D, (#S : ℝ) ≤ Fintype.card D := fun S => by exact_mod_cast card_le_univ S
  let S' : Finset D := {u | F u ∈ p}
  by_cases hS : #S' < N
  · obtain ⟨u, hu, hb⟩ := pigeon {u | F u ∉ p} (fun i u => eval (fun o => Option.elim o (y i) (a i))
      (F u) = 0) (θ := A - N + 1) (by omega) hQn fun i hi => by
        have h1 := hA i (hQ hi)
        have h2 := le_card_sdiff S' (agr x W (a i) (g i))
        refine le_trans (by omega) (h2.trans (card_le_card fun u hu => ?_))
        have := mem_sdiff.1 hu
        simpa [hF i (hQ hi), this.1, S'] using this.2
    refine .inr ⟨_, by simpa using hu, δ, hδ, hFd u, fin _ _ ?_⟩
    rw [Nat.cast_add, Nat.cast_sub hNA, Nat.cast_one] at hb
    have θ0 : (0 : ℝ) < A - N + 1 := by
      have : (N : ℝ) ≤ A := by exact_mod_cast hNA
      linarith
    refine le_of_mul_le_mul_right ?_ θ0
    have h1 := mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right (le_n _)
      (Nat.cast_nonneg _))) (Nat.cast_nonneg (α := ℝ) δ)
    have h2 := mul_le_mul_of_nonneg_right hΓ (Nat.cast_nonneg (α := ℝ)
      #{i ∈ Q | eval (fun o => Option.elim o (y i) (a i)) (F u) = 0})
    linarith
  let L : D → MvPolynomial (Option τ) K := fun u =>
    rename some (∑ v ∈ S', (Lagrange.basis S' x v).eval (x u) • W v - W u)
  have Ld : ∀ u, (L u).totalDegree ≤ d₃ := fun u => (totalDegree_rename_le _ _).trans
    ((totalDegree_sub _ _).trans (max_le (totalDegree_finsetSum_le fun v _ =>
      (totalDegree_smul_le _ _).trans (hW v)) (hW u)))
  have hL : ∀ i ∈ Q, ∀ u, eval (fun o => Option.elim o (y i) (a i)) (L u) = 0 ↔
      u ∈ agr x W (a i) (g i) := fun i hi u => by
    have e := Lagrange.eq_interpolate_of_eval_eq (s := S') (v := x) (fun v => eval (a i) (W v))
      (f := g i) hx.injOn ((hg i (hQ hi)).trans_le (by exact_mod_cast not_lt.1 hS)) fun v hv => by
        simpa [agr] using (hF i (hQ hi) v).1 (hp i hi _ (by simpa [S'] using hv))
    have e' : (g i).eval (x u) = ∑ v ∈ S', (Lagrange.basis S' x v).eval (x u) * eval (a i) (W v) := by
      rw [e, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
      simp [mul_comm]
    have e'' : (fun o => Option.elim o (y i) (a i)) ∘ some = a i := rfl
    simp only [L, eval_rename, e'', agr, mem_filter, mem_univ, true_and, e', map_sub, map_sum, smul_eval,
      sub_eq_zero]
  by_cases h : ∃ i ∈ Q, ∀ u ∈ agr x W (a i) (g i), L u ∈ p
  · obtain ⟨i, hi, h⟩ := h
    refine .inl (le_trans ?_ ((hM i (hQ hi)).trans e2))
    exact Nat.cast_le.2 (card_le_card fun i' hi' => mem_filter.2 ⟨hQ hi', fun u hu =>
      (hL i' hi' u).1 (hp i' hi' _ (h u hu))⟩)
  · push Not at h
    obtain ⟨u, hu, hb⟩ := pigeon {u | L u ∉ p} (fun i u => eval (fun o => Option.elim o (y i) (a i))
      (L u) = 0) one_pos hQn fun i hi =>
        let ⟨u, h1, h2⟩ := h i hi
        card_pos.2 ⟨u, mem_filter.2 ⟨by simpa using h2, (hL i hi u).2 h1⟩⟩
    refine .inr ⟨_, by simpa using hu, d₃, h3, Ld u, fin _ _ ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right (le_n _)
      (Nat.cast_nonneg _))) (Nat.cast_nonneg (α := ℝ) d₃)
    have h2 := mul_le_mul_of_nonneg_right hΓ' (Nat.cast_nonneg (α := ℝ)
      #{i ∈ Q | eval (fun o => Option.elim o (y i) (a i)) (L u) = 0})
    push_cast at h1
    linarith

end SeedParamCount
