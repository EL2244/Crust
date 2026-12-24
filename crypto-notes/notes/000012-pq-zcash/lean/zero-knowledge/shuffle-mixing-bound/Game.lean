import Alternating
/-! The Real and Ideal games, and Theorem 1 as a bound on the distance between their outputs.
Stages are numbered 0, …, B, so there are B + 1 of them. -/
namespace ShuffleMix
open Finset
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- x_0 = s_0 and x_t = s_t e_t(x_{t-1}) -/
def product (e : ℕ → G ≃ G) : (B : ℕ) → (Fin (B + 1) → G) → G
  | 0, s => s 0
  | B + 1, s => s (Fin.last _) * e (B + 1) (product e B (Fin.init s))

/-- the probability of the factors s and the test results r: factors are uniform and independent,
and test t passes with probability f t (s t) -/
noncomputable def weight (f : ℕ → G → ℝ) {k : ℕ} (s : Fin k → G) (r : Fin k → Bool) : ℝ :=
  ∏ t, (if r t then f t (s t) else 1 - f t (s t)) / Fintype.card G

/-- an abort, with every factor and result, or a group element -/
abbrev Outcome (G : Type*) (k : ℕ) := ((Fin k → G) × (Fin k → Bool)) ⊕ G

/-- x if all tests pass, and the factors and results otherwise -/
def output {k : ℕ} (s : Fin k → G) (r : Fin k → Bool) (x : G) : Outcome G k :=
  if r = fun _ => true then .inr x else .inl (s, r)

/-- the probability of each outcome in Real -/
noncomputable def real (f : ℕ → G → ℝ) (e : ℕ → G ≃ G) (B : ℕ) (o : Outcome G (B + 1)) : ℝ :=
  ∑ s, ∑ r, if output s r (product e B s) = o then weight f s r else 0

/-- the probability of each outcome in Ideal, where u is a fresh uniform element -/
noncomputable def ideal (f : ℕ → G → ℝ) (B : ℕ) (o : Outcome G (B + 1)) : ℝ :=
  ∑ s, ∑ r, ∑ u : G, if output s r u = o then weight f s r / Fintype.card G else 0

/-- statistical distance -/
noncomputable def distance {O : Type*} [Fintype O] (p q : O → ℝ) : ℝ := (∑ o, |p o - q o|) / 2

omit [DecidableEq G] in
lemma weight_sum (f : ℕ → G → ℝ) (k : ℕ) : ∑ s : Fin k → G, ∑ r, weight f s r = 1 := by
  have c := (cpos (G := G)).ne'
  have : ∀ s : Fin k → G, ∑ r, weight f s r = ∏ _t : Fin k, (1 / Fintype.card G : ℝ) := fun s => by
    simp only [weight]
    rw [← Fintype.prod_sum fun (t : Fin k) (b : Bool) =>
      (if b then f t (s t) else 1 - f t (s t)) / (Fintype.card G : ℝ)]
    refine prod_congr rfl fun t _ => ?_
    simp; field_simp; ring
  simp [this]

/-- both games have total probability 1 -/
theorem real_sum (f : ℕ → G → ℝ) (e : ℕ → G ≃ G) (B : ℕ) : ∑ o, real f e B o = 1 := by
  simp only [real]
  rw [sum_comm, ← weight_sum f (B + 1)]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]; simp
theorem ideal_sum (f : ℕ → G → ℝ) (B : ℕ) : ∑ o, ideal f B o = 1 := by
  have c := (cpos (G := G)).ne'
  simp only [ideal]
  rw [sum_comm, ← weight_sum f (B + 1)]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]; simp; field_simp

/-- the later stages, in the form that chain takes -/
def stages (f : ℕ → G → ℝ) (e : ℕ → G ≃ G) : ℕ → List ((G → ℝ) × (G ≃ G))
  | 0 => []
  | B + 1 => (f (B + 1), (e (B + 1)).symm) :: stages f e B

omit [Group G] [Fintype G] [DecidableEq G] in
lemma stages_length (f : ℕ → G → ℝ) (e : ℕ → G ≃ G) (B : ℕ) : (stages f e B).length = B := by
  induction B <;> simp_all [stages]

omit [Group G] [Fintype G] [DecidableEq G] in
lemma stages_prod (φ : (G → ℝ) → ℝ) (f : ℕ → G → ℝ) (e : ℕ → G ≃ G) (B : ℕ) :
    φ (f 0) * ((stages f e B).map fun p => φ p.1).prod = ∏ t : Fin (B + 1), φ (f t) := by
  induction B with
  | zero => simp [stages]
  | succ B ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [stages, List.map_cons, List.prod_cons, Fin.val_castSucc, Fin.val_last, ← ih]; ring

omit [Group G] [Fintype G] [DecidableEq G] in
lemma stages_mem (f : ℕ → G → ℝ) (e : ℕ → G ≃ G) (B : ℕ) : ∀ p ∈ stages f e B, ∃ t, p.1 = f t := by
  induction B with
  | zero => simp [stages]
  | succ B ih =>
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    exacts [⟨_, rfl⟩, ih p hp]

/-- chain is |G| times the probability that all tests pass and the product is x -/
theorem pass_density (f : ℕ → G → ℝ) (e : ℕ → G ≃ G) (B : ℕ) (x : G) :
    chain (f 0) (stages f e B) x = Fintype.card G *
      ∑ s : Fin (B + 1) → G, if product e B s = x then weight f s fun _ => true else 0 := by
  have c := (cpos (G := G)).ne'
  induction B generalizing x with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) G).symm.sum_comp]
    simp [stages, chain, product, weight]; field_simp
  | succ B ih =>
    rw [← (Fin.snocEquiv fun _ : Fin (B + 2) => G).sum_comp, Fintype.sum_prod_type, sum_comm]
    have l : chain (f 0) (stages f e (B + 1)) x = ∑ s : Fin (B + 1) → G,
        f (B + 1) (x * (e (B + 1) (product e B s))⁻¹) * weight f s fun _ => true := by
      simp only [stages, chain, conv, avg, ih, Equiv.eq_symm_apply, mul_sum]
      rw [sum_comm, sum_div]
      refine sum_congr rfl fun s _ => ?_
      simp; field_simp
    rw [l, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_eq_single (x * (e (B + 1) (product e B s))⁻¹)]
    · simp [product, weight, Fin.snocEquiv, Fin.prod_univ_castSucc (n := B + 1)]; field_simp
    · intro a _ ha
      rw [if_neg]
      simpa [product, Fin.snocEquiv, ← eq_mul_inv_iff_mul_eq] using ha
    · simp

/-- the step from the games to the density F -/
theorem distance_eq (f : ℕ → G → ℝ) (e : ℕ → G ≃ G) (B : ℕ) :
    distance (real f e B) (ideal f B) =
      avg (fun x => |chain (f 0) (stages f e B) x - avg (chain (f 0) (stages f e B))|) / 2 := by
  have c := cpos (G := G)
  have ab : ∀ o, real f e B (.inl o) = ideal f B (.inl o) := fun o => by
    refine sum_congr rfl fun s _ => sum_congr rfl fun r _ => ?_
    by_cases h : r = fun _ => true
    · simp [output, h]
    · by_cases k : (s, r) = o <;> simp [output, h, k]
      field_simp
  have re : ∀ x, real f e B (.inr x) = chain (f 0) (stages f e B) x / Fintype.card G := fun x => by
    rw [pass_density, mul_div_cancel_left₀ _ c.ne']
    refine sum_congr rfl fun s _ => ?_
    rw [sum_eq_single fun _ => true] <;> simp +contextual [output]
  have id : ∀ x, ideal f B (.inr x) = avg (chain (f 0) (stages f e B)) / Fintype.card G := fun x => by
    have : avg (chain (f 0) (stages f e B)) = ∑ s : Fin (B + 1) → G, weight f s fun _ => true := by
      simp only [avg, pass_density, ← mul_sum]
      rw [mul_div_cancel_left₀ _ c.ne', sum_comm]; simp
    rw [this, sum_div]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_eq_single fun _ => true] <;> simp +contextual [output]
  simp only [distance, Fintype.sum_sum_type, ab, sub_self, abs_zero, sum_const_zero, zero_add, re, id,
    ← sub_div, abs_div, abs_of_pos c, ← sum_div]
  rfl

/-- Theorem 1, first bound, squared -/
theorem game_bound_means (D : ℝ) (hD : 0 < D) (H : Quasi G D) (f : ℕ → G → ℝ)
    (hf : ∀ t x, 0 ≤ f t x ∧ f t x ≤ 1) (e : ℕ → G ≃ G) (B : ℕ) :
    distance (real f e B) (ideal f B) ^ 2
      ≤ (∏ t : Fin (B + 1), avg (f t) * (1 - avg (f t))) / D ^ B / 4 := by
  have h := chain_mean_product_bound D hD H (f 0) (hf 0) (stages f e B) fun p hp => by
    obtain ⟨t, ht⟩ := stages_mem f e B p hp
    rw [ht]; exact hf t
  have m : ∀ qs : List ((G → ℝ) × (G ≃ G)),
      avg (chain (f 0) qs) = avg (f 0) * (qs.map fun p => avg p.1).prod := by
    intro qs
    induction qs with
    | nil => simp [chain]
    | cons p qs ih =>
      rw [chain, avg_conv, avg_equiv (chain (f 0) qs) p.2, ih, List.map_cons, List.prod_cons]; ring
  rw [← m, stages_prod pv, stages_length] at h
  rw [distance_eq]; exact h

/-- Theorem 1, second bound, squared -/
theorem game_bound (D : ℝ) (hD : 0 < D) (H : Quasi G D) (f : ℕ → G → ℝ)
    (hf : ∀ t x, 0 ≤ f t x ∧ f t x ≤ 1) (e : ℕ → G ≃ G) (B : ℕ) :
    distance (real f e B) (ideal f B) ^ 2 ≤ 1 / (4 ^ (B + 2) * D ^ B) := by
  have h := chain_mixing_bound_of_quasi D hD H (f 0) (hf 0) (stages f e B) fun p hp => by
    obtain ⟨t, ht⟩ := stages_mem f e B p hp
    rw [ht]; exact hf t
  rw [stages_length] at h
  rw [distance_eq]; exact h

/-- The bound for even permutations of n ≥ 10 items, with ⌊n/2⌋ for D and no hypothesis on the group. -/
theorem game_bound_alternating (n : ℕ) (hn : 10 ≤ n) (f : ℕ → alternatingGroup (Fin n) → ℝ)
    (hf : ∀ t x, 0 ≤ f t x ∧ f t x ≤ 1) (e : ℕ → alternatingGroup (Fin n) ≃ alternatingGroup (Fin n))
    (B : ℕ) :
    distance (real f e B) (ideal f B) ^ 2 ≤ 1 / (4 ^ (B + 2) * ((n / 2 : ℕ) : ℝ) ^ B) :=
  game_bound _ (by exact_mod_cast (by omega : 0 < n / 2)) (quasi_alternating n hn) f hf e B

/-- Eight stages on 1,024 items reach 2^-40. -/
theorem eight_stages (f : ℕ → alternatingGroup (Fin 1024) → ℝ) (hf : ∀ t x, 0 ≤ f t x ∧ f t x ≤ 1)
    (e : ℕ → alternatingGroup (Fin 1024) ≃ alternatingGroup (Fin 1024)) :
    distance (real f e 7) (ideal f 7) ≤ 1 / 2 ^ 40 :=
  le_trans (le_abs_self _) (abs_le_of_sq_le_sq' ((game_bound_alternating 1024 (by norm_num) f hf e 7).trans
    (by norm_num)) (by norm_num) |> abs_le.2)

/-- Bets on parity: in the group of signs, tests that pass on 1 alone reach 2^-(B+2) with B + 1 stages,
the value of the bound at D = 1. -/
theorem parity_meets_bound (B : ℕ) :
    distance (real (G := ℤˣ) (fun _ x => if x = 1 then 1 else 0) (fun _ => Equiv.refl _) B)
      (ideal (fun _ x => if x = 1 then 1 else 0) B) = 1 / 2 ^ (B + 2) := by
  have u : (univ : Finset ℤˣ) = {1, -1} := by decide
  have n : (1 : ℤˣ) ≠ -1 := by decide
  have h : ∀ B, chain (G := ℤˣ) (fun x => if x = 1 then 1 else 0)
      (stages (fun _ x => if x = 1 then 1 else 0) (fun _ => Equiv.refl _) B)
      = fun x => if x = 1 then 1 / 2 ^ B else 0 := by
    intro B
    induction B with
    | zero => simp [stages, chain]
    | succ B ih =>
      funext x
      simp only [stages, chain, ih, conv, avg]
      split_ifs with hx <;> simp [hx, pow_succ]
      ring
  rw [distance_eq, h]
  simp only [avg, u, sum_pair n, n.symm]
  have p : (0 : ℝ) < 1 / 2 ^ B := by positivity
  simp only [Fintype.card_units_int, if_true, if_false, pow_add]
  rw [abs_of_pos (by push_cast; linarith), abs_of_neg (by push_cast; linarith)]
  push_cast; ring
end ShuffleMix
#print axioms ShuffleMix.game_bound_means
#print axioms ShuffleMix.game_bound
#print axioms ShuffleMix.game_bound_alternating
#print axioms ShuffleMix.eight_stages
#print axioms ShuffleMix.parity_meets_bound
