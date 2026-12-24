import ZetaRound
/-! Fractions of fits in the dual form; counts with deletions. -/
open Polynomial Finset PolyMultLevels
open scoped Classical
set_option linter.unusedSectionVars false
namespace ShortAgreementSets
variable {K : Type} [Field K] [Infinite K] (S : Finset K) (σ : K[X]) (V : K → K) (k r : ℕ)

/-- f is the fraction of a fit Δ(σ) y V = P on all but r points -/
def HasFit (y : K[X]) (f : RatFunc K) : Prop := ∃ T ⊆ S, #T + r = #S ∧ ∃ Δ P,
  Fit (σ.eval ·) (fun x => C (y.eval x * V x)) k 2 T 0 Δ P ∧ f = rat P / rat (aeval σ Δ * y)

variable {S σ V k r} {μ j : ℕ} (hσ : σ.natDegree = μ) (hμ : 0 < μ) (h4 : k + 3 * μ + r ≤ #S + 1)
include hσ hμ h4

lemma frac_eq {y y' Δ Δ' P P' : K[X]} {T : Finset K} (hT : #T + r = #S) (y0 : y ≠ 0) (y0' : y' ≠ 0)
    (y1 : y.natDegree < μ) (y1' : y'.natDegree < μ)
    (h : Fit (σ.eval ·) (fun x => C (y.eval x * V x)) k 2 T 0 Δ P)
    (h' : Fit (σ.eval ·) (fun x => C (y'.eval x * V x)) k 2 T 0 Δ' P') :
    rat P / rat (aeval σ Δ * y) = rat P' / rat (aeval σ Δ' * y') := by
  have n : ∀ {Δ y : K[X]}, Δ ≠ 0 → y ≠ 0 → rat (aeval σ Δ * y) ≠ 0 := fun a b => rat_ne (mul_ne_zero
    (fun e => a (aeval_inj (hσ ▸ hμ) (e.trans (map_zero _).symm))) b)
  have d : ∀ {Δ y P : K[X]}, Δ.natDegree ≤ 2 → y.natDegree < μ → P.degree < k →
      (aeval σ Δ * y * P).degree < (#T : ℕ) := fun a b c => deg_mul_lt (natDegree_mul_le_of_le
    ((natDegree_aeval _ _).trans_le (Nat.mul_le_mul a hσ.le)) le_rfl) c (by omega)
  rw [div_eq_div_iff (n h.1 y0) (n h'.1 y0'), ← map_mul, ← map_mul, mul_comm P, mul_comm P']
  refine congrArg _ (sub_eq_zero.1 (eq_zero_of_degree_lt_of_eval_finset_eq_zero T
    (deg_sub_lt (d h'.2.1 y1' h.2.2.1) (d h.2.1 y1 h'.2.2.1)) fun x hx => ?_))
  simp only [eval_sub, eval_mul, ← comp_eq_aeval, eval_comp, ← h.2.2.2 x hx, ← h'.2.2.2 x hx, eval_C]
  ring

variable (hk : 1 ≤ k) (hj : j ≤ r) (hS : k + 2 * r ≤ #S + j)
include hk hj hS

lemma fracs_count {y : K[X]} (y0 : y ≠ 0) (y1 : y.natDegree < μ) : ∃ Φ : Finset (RatFunc K),
    #Φ * r.choose j ≤ (#S).choose j * ((#S - r) * (r - j) + 2).choose 2 ∧
    ∀ f, HasFit S σ V k r y f → f ∈ Φ := by
  choose! U hU hr Δ P hf hn using fun f (h : HasFit S σ V k r y f) => h
  have key : ∀ f g, HasFit S σ V k r y f → HasFit S σ V k r y g → (∀ x ∈ U f, (Δ g).eval (σ.eval x) *
      (C (y.eval x * V x)).eval 0 = (P g).eval x) → f = g := fun f g a b e => by
    rw [hn f a, hn g b]
    exact frac_eq hσ hμ h4 (hr f a) y0 y0 y1 y1 (hf f a) ⟨(hf g b).1, (hf g b).2.1, (hf g b).2.2.1, e⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : Finset (RatFunc K), ∀ f, f ∈ Z ↔ HasFit S σ V k r y f :=
    ⟨(Set.Finite.of_injOn (s := {f | HasFit S σ V k r y f}) (t := S.powerset) (f := U)
      (fun f a => mem_coe.2 (mem_powerset.2 (hU f a))) (fun f a g b e => key f g a b
        (e ▸ (hf g b).2.2.2)) (finite_toSet _)).toFinset, by simp⟩
  refine ⟨Z, ?_, fun f => (hZ f).2⟩
  simp only [← hZ] at hU hr hf key
  rw [← card_powersetCard j S]
  refine card_mul_le_card_mul (fun θ J => J ⊆ S \ U θ) (fun θ hθ => ?_) fun J hJ => ?_
  · have : #(S \ U θ) = r := by have := card_sdiff_add_card_eq_card (hU θ hθ); have := hr θ hθ; omega
    rw [← this, ← card_powersetCard]
    exact card_le_card fun J hJ => (mem_bipartiteAbove _).2 ⟨mem_powersetCard.2
      ⟨(mem_powersetCard.1 hJ).1.trans sdiff_subset, (mem_powersetCard.1 hJ).2⟩,
      (mem_powersetCard.1 hJ).1⟩
  obtain ⟨hJ1, hJ2⟩ := mem_powersetCard.1 hJ
  have hc := card_sdiff_add_card_eq_card hJ1
  generalize hY : Z.bipartiteBelow (fun θ J => J ⊆ S \ U θ) J = Y
  have hY' : ∀ θ ∈ Y, θ ∈ Z ∧ J ⊆ S \ U θ := fun θ h => by
    rw [← hY] at h; exact (mem_bipartiteBelow _).1 h
  obtain ⟨T, hT⟩ : ∃ T : Y → Finset K, ∀ a, T a = (S \ J).filter fun x =>
    (Δ a).eval (σ.eval x) * (C (y.eval x * V x)).eval 0 = (P a).eval x := ⟨_, fun _ => rfl⟩
  have hUT : ∀ a : Y, U a ⊆ T a := fun a x hx => hT a ▸ mem_filter.2 ⟨mem_sdiff.2
    ⟨hU a (hY' a a.2).1 hx, fun h => (mem_sdiff.1 ((hY' a a.2).2 h)).2 hx⟩,
    (hf a (hY' a a.2).1).2.2.2 x hx⟩
  have hF : ∀ a : Y, ∀ x ∈ T a, (Δ a).eval (σ.eval x) * (C (y.eval x * V x)).eval 0 = (P a).eval x :=
    fun a x hx => by rw [hT] at hx; exact (mem_filter.1 hx).2
  have inj : ∀ a b, T a = T b → a = b := fun a b e => Subtype.ext (key _ _ (hY' a a.2).1 (hY' b b.2).1
    fun x hx => hF b x (e ▸ hUT a hx))
  have := fits_count (d := 0) (fun x => (natDegree_C (y.eval x * V x)).le) (ι := Y) (S \ J) (r := r - j)
    (s := 1) hk (by omega) le_rfl (fun _ => 0) (fun a => Δ a) (fun a => P a) T hT
    (fun a => have h := hf a (hY' a a.2).1; ⟨h.1, h.2.1, h.2.2.1, hF a⟩)
    (fun a => by have := card_le_card (hUT a); have := hr a (hY' a a.2).1; omega)
    (fun a => card_le_one.2 fun b hb c hc => inj _ _ ((mem_filter.1 hb).2.trans (mem_filter.1 hc).2.symm))
    fun a b e _ => inj a b e
  rwa [show #(S \ J) - (r - j) = #S - r by omega, Fintype.card_coe, mul_zero, zero_add, one_mul] at this

lemma round_count {δ : ℕ} (y : K → K[X]) (y1 : ∀ θ, (y θ).natDegree < μ) (w : K → K[X])
    (hw : ∀ x, (w x).natDegree ≤ δ) (e : ∀ θ x, (w x).eval θ = (y θ).eval x) (θ₀ : K) (y0 : y θ₀ ≠ 0)
    (Z : Finset K) (hZ : ∀ θ ∈ Z, y θ ≠ 0 ∧ ∃ f, HasFit S σ V k r (y θ) f ∧ ¬ HasFit S σ V k r (y θ₀) f) :
    #Z * r.choose j ≤ (#S).choose j *
      (((#S - r) * (r - j) + 3) * δ * ((#S - r) * (r - j) + 2).choose 2) := by
  have hW : ∀ x, (w x * C (V x)).natDegree ≤ δ := fun x => (natDegree_mul_C_le _ _).trans (hw x)
  have ft : ∀ T θ Δ P, Fit (σ.eval ·) (fun x => w x * C (V x)) k 2 T θ Δ P ↔
      Fit (σ.eval ·) (fun x => C ((y θ).eval x * V x)) k 2 T 0 Δ P := fun T θ Δ P => by
    simp only [Fit, eval_mul, eval_C, e]
  have : ∀ θ ∈ Z, ∃ T ⊆ S, #T + r = #S ∧ (∃ Δ P, Fit (σ.eval ·) (fun x => w x * C (V x)) k 2 T θ Δ P) ∧
      ¬ ∃ Δ P, Fit (σ.eval ·) (fun x => w x * C (V x)) k 2 T θ₀ Δ P := fun θ hθ => by
    obtain ⟨a, f, ⟨T, b, c, Δ, P, d, rfl⟩, g⟩ := hZ θ hθ
    exact ⟨T, b, c, ⟨Δ, P, (ft ..).2 d⟩, fun ⟨Δ', P', h⟩ => g ⟨T, b, c, Δ', P', (ft ..).1 h,
      frac_eq hσ hμ h4 c a y0 (y1 _) (y1 _) d ((ft ..).1 h)⟩⟩
  rcases Nat.eq_zero_or_pos δ with rfl | hd
  · rw [eq_empty_of_forall_notMem (s := Z) fun θ hθ => by
      obtain ⟨T, -, -, a, b⟩ := this θ hθ
      simpa using few hW T θ₀ b {θ} (by simpa using a)]
    simp
  · exact dual_round hW S hk hd hj hS θ₀ Z this

omit hσ hμ h4 hk hj hS in
/-- the counts do not grow on smaller sets -/
lemma shrink {a T : ℕ} (f : ℕ → ℕ) (hf : Monotone f) (t : ℕ) : ∀ r j, j ≤ r + t →
    f (r + t - j) * (T + (r + t)).choose j ≤ a * (r + t).choose j →
    f (r - (j - t)) * (T + r).choose (j - t) ≤ a * r.choose (j - t) := by
  induction t with
  | zero => exact fun r j _ h => h
  | succ t ih =>
    intro r j hj h
    cases j with
    | zero => simpa using (hf (Nat.le_add_right r (t + 1))).trans (by simpa using h)
    | succ j =>
      rw [Nat.add_sub_add_right]
      refine ih r j (by omega) (Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos (r + t)))
      rw [← add_assoc r, Nat.add_sub_add_right, ← add_assoc T] at h
      calc (r + t + 1) * _ ≤ (T + (r + t) + 1) * (f (r + t - j) * (T + (r + t)).choose j) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = f (r + t - j) * (T + (r + t) + 1).choose (j + 1) * (j + 1) := by
            rw [mul_left_comm, Nat.add_one_mul_choose_eq, mul_assoc]
        _ ≤ a * (r + t + 1).choose (j + 1) * (j + 1) := Nat.mul_le_mul_right _ h
        _ = (r + t + 1) * (a * (r + t).choose j) := by
            rw [mul_left_comm, Nat.add_one_mul_choose_eq, mul_assoc]
end ShortAgreementSets
