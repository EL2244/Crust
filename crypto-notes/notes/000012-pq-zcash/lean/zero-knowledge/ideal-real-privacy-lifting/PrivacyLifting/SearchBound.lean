import PrivacyLifting.MeetingCount
open Finset Classical
noncomputable section
namespace SearchSampler
variable {X Y V Ω U : Type}

theorem split_at {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype U] (q : U → ℝ) (i : ι) (F : U → ({m // m ≠ i} → U) → ℝ) :
    ∑ b : ι → U, (∏ m, q (b m)) * F (b i) (fun m => b m) =
      ∑ u, q u * ∑ b : {m // m ≠ i} → U, (∏ m, q (b m)) * F u b := by
  simp only [mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.funSplitAt i U) _ _ fun b => ?_
  rw [Fintype.prod_eq_mul_prod_compl i, prod_subtype (p := fun m => m ≠ i) ({i}ᶜ) (by simp), mul_assoc]
  rfl

theorem marg1 {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype U] {q : U → ℝ} (hq : IsLaw q) (i : ι) (f : U → ℝ) :
    ∑ b : ι → U, (∏ m, q (b m)) * f (b i) = ∑ u, q u * f u := by
  rw [split_at q i (fun u _ => f u)]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_mul, ← Fintype.prod_sum (fun (_ : {m // m ≠ i}) (u : U) => q u)]
  simp [hq.2]

theorem marg2 {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype U] {q : U → ℝ} (hq : IsLaw q) (i j : ι) (h : j ≠ i)
    (f : U → U → ℝ) : ∑ b : ι → U, (∏ m, q (b m)) * f (b i) (b j) = ∑ u, q u * ∑ u', q u' * f u u' := by
  rw [split_at q i (fun u b => f u (b ⟨j, h⟩))]
  refine sum_congr rfl fun u _ => ?_
  rw [marg1 hq (⟨j, h⟩ : {m // m ≠ i}) (f u)]

theorem pr_push [Fintype X] [Fintype V] (ν : X → ℝ) (g : X → V) (E : V → Prop) :
    pr ν (fun x => E (g x)) = pr (fun v => pr ν (fun x => g x = v)) E := by
  simp only [pr_eq, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (g x)]
  · rw [ind_pos (rfl : g x = g x), mul_one]
  · intro v _ hv; rw [ind_neg (fun e : g x = v => hv e.symm)]; simp
  · simp

/-- Search, any h: w, N' tries and N table rows all follow T; γ' = equal tries + a collision of h found. -/
def SearchSameColl : Prop := ∀ (W V : Type) [Fintype W] [Fintype V] (h : W × W × W → V) (T : W → ℝ) (N N' : ℕ) (τ : ℝ),
  IsLaw T → 0 ≤ τ → let U := both T T; let two := both T (both U U); let δ : ℝ := 1 / Fintype.card V
  let tie := pr two (fun z => z.2.1 = z.2.2)
  let col := pr two (fun z => z.2.1 ≠ z.2.2 ∧ h (z.1, z.2.1) = h (z.1, z.2.2))
  pr two (fun z => h (z.1, z.2.1) = h (z.1, z.2.2)) = tie + col ∧
  pr (both (both T (iid U N')) (iid (both T U) N)) (fun z => Miss (fun i => h (z.1.1, z.1.2 i)) (fun j => h (z.2 j)))
    ≤ 4 * τ + 2 * N' * (tie + col) + Real.exp (-τ * δ * N * N' / 2)

theorem searchSameColl : SearchSameColl := by
  intro W V _ _ h T N N' τ hT hτ U two δ tie col
  have hU : IsLaw U := law_both hT hT
  have h2 : IsLaw two := law_both hT (law_both hU hU)
  have sp : pr two (fun z => h (z.1, z.2.1) = h (z.1, z.2.2)) = tie + col := by
    simp only [tie, col, pr_eq]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [← mul_add]
    congr 1
    by_cases e : z.2.1 = z.2.2
    · rw [ind_pos e, ind_pos (by rw [e]), ind_neg (fun c => c.1 e), add_zero]
    · rw [ind_neg e, zero_add]
      congr 1
      exact propext ⟨fun c => ⟨e, c⟩, fun c => c.2⟩
  refine ⟨sp, ?_⟩
  have g0 : 0 ≤ tie + col := sp ▸ pr_nonneg h2 _
  have hμ : IsLaw (both T (iid U N')) := law_both hT (law_iid hU N')
  have hν : IsLaw (both T U) := law_both hT hU
  rcases Nat.eq_zero_or_pos N' with rfl | hk
  · have := pr_le_one (law_both hμ (law_iid hν N)) (fun z => Miss (fun i => h (z.1.1, z.1.2 i)) (fun j => h (z.2 j)))
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.exp_zero]
    linarith
  have := core hν hμ h N (fun ω i => h (ω.1, ω.2 i)) (t := τ / Fintype.card V) (lam := τ) (γ := tie + col)
    (B := Real.exp (-τ * δ * N * N' / 2)) hk (by positivity) g0 (Real.exp_pos _).le
    (fun m m0 m1 => (pow_le_exp N m0 m1).trans (le_of_eq (by congr 1; simp only [δ]; ring)))
    (fun i => by
      refine le_trans (le_of_eq ?_) (light V (fun v => pr (both T U) (fun x => h x = v)) τ hτ)
      rw [← pr_push (both T U) h (fun v => pr (both T U) (fun x => h x = v) < τ / Fintype.card V)]
      generalize hE : (fun v => pr (both T U) (fun x => h x = v) < τ / Fintype.card V) = E
      have hE' : ∀ v, (pr (both T U) (fun x => h x = v) < τ / Fintype.card V) = E v := fun v => congrFun hE v
      simp only [hE']
      rw [pr_both, pr_both]
      refine sum_congr rfl fun w _ => ?_
      rw [pr_eq, pr_eq]
      exact congrArg _ (marg1 hU i (fun u => ind (E (h (w, u))))))
    (fun i j hij => by
      rw [← sp]
      refine le_of_eq ?_
      rw [pr_both, pr_both]
      refine sum_congr rfl fun w _ => ?_
      rw [pr_both]
      simp only [pr_eq]
      exact congrArg _ (marg2 hU i j hij.symm (fun u u' => ind (h (w, u) = h (w, u')))))
  have : 0 ≤ (N' : ℝ) * (tie + col) := by positivity
  linarith
end SearchSampler
