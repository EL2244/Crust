import StateRestoration
/-! The algebra of the shared appendix: g rows send hints for their weights, all coins are shared. -/
open Finset Polynomial
namespace AesProofSig
variable {L : Type} [Field L] [Fintype L] (φ : L ≃+* L)

/-- nu_0 = 1, nu_(J + 2^s) = delta_s phi^(-2^s)(nu_J) for J < 2^s. -/
def nu (δ : ℕ → L) : ℕ → ℕ → L
  | 0, _ => 1
  | n + 1, J => if J < 2 ^ n then nu δ n J else δ n * (φ ^ 2 ^ n).symm (nu δ n (J - 2 ^ n))
def mir (δ : ℕ → L) (n : ℕ) (Y : ℕ → L) : L := ∑ J ∈ range (2 ^ n), nu φ δ n J * (φ ^ J).symm (Y J)
lemma mir_zero (δ) (Y : ℕ → L) : mir φ δ 0 Y = Y 0 := by simp [mir, nu]; rfl
lemma symm_add (i j : ℕ) (x : L) : (φ ^ (i + j)).symm x = (φ ^ i).symm ((φ ^ j).symm x) := by
  rw [RingEquiv.symm_apply_eq, add_comm, pow_add, RingAut.mul_apply]; simp
lemma mir_split (δ n) (Y : ℕ → L) :
    mir φ δ (n + 1) Y = mir φ δ n Y + δ n * (φ ^ 2 ^ n).symm (mir φ δ n fun J => Y (2 ^ n + J)) := by
  simp only [mir, pow_succ 2 n, mul_two, sum_range_add, map_sum, mul_sum, map_mul]
  congr 1
  · exact sum_congr rfl fun J h => by rw [nu, if_pos (mem_range.1 h)]
  · exact sum_congr rfl fun J _ => by rw [nu, if_neg (by omega), Nat.add_sub_cancel_left, symm_add, mul_assoc]
lemma dC_snoc {U : Type} [Fintype U] : ∀ (n : ℕ) (ψ : L ≃+* L) (δ : Fin (n + 1) → L) (c : U → ℕ → L),
    dC (n + 1) ψ δ c = evn (dC n ψ (Fin.init δ) c) + δ (Fin.last n) • odd (ψ ^ 2 ^ n) (dC n ψ (Fin.init δ) c)
  | 0, _, _, _ => by simp [dC]
  | n + 1, ψ, δ, c => by rw [dC, dC_snoc n, ← pow_mul, ← pow_succ']; rfl
/-- The weight that the descent leaves is a = sum nu_J phi^-J(X_J). -/
theorem dC_mir {U : Type} [Fintype U] (δ : ℕ → L) (c : U → ℕ → L) (u : U) : ∀ n i,
    dC n φ (fun s => δ s) c u i = mir φ δ n fun J => c u (2 ^ n * i + J)
  | 0, i => by simp [dC, mir, nu]; rfl
  | n + 1, i => by
    rw [dC_snoc, mir_split]
    show dC n φ (fun s => δ s) c u (2 * i) + δ n * (φ ^ 2 ^ n).symm (dC n φ (fun s => δ s) c u (2 * i + 1)) = _
    rw [dC_mir δ c u n, dC_mir δ c u n]
    congr 4 <;> funext J <;> congr 1 <;> ring
/-- Y_J + phi^J(sigma) Y_(J + 2^n). -/
def mf (σ : L) (n : ℕ) (Y : ℕ → L) (J : ℕ) : L := Y J + (φ ^ J) σ * Y (2 ^ n + J)
lemma mir_mf (δ n σ) (Y : ℕ → L) : mir φ δ n (mf φ σ n Y) = mir φ δ n Y + σ * mir φ δ n fun J => Y (2 ^ n + J) := by
  simp only [mir, mf, map_add, map_mul, RingEquiv.symm_apply_apply, mul_add, sum_add_distrib, mul_sum, mul_left_comm]
lemma mir_sum {ι : Type} [Fintype ι] (δ n) (e : ι → L) (X : ι → ℕ → L) :
    mir φ δ n (fun J => ∑ s, (φ ^ J) (e s) * X s J) = ∑ s, e s * mir φ δ n (X s) := by
  simp only [mir, map_sum, map_mul, RingEquiv.symm_apply_apply, mul_sum]
  rw [sum_comm]; simp only [mul_left_comm]

variable {I Z : Type} [Fintype Z]
/-- Slope rounds: from each row's own point rho_i to one shared point q. -/
def sl : (κ : ℕ) → ((Fin κ → L) → (I → L) → Proto) → (I → Fin κ → L) → (I → L) → Proto
  | 0, k, _, T => k default T
  | κ + 1, k, ρ, T => .round (I → L) L fun m q =>
      sl κ (fun qs T' => k (Fin.cons q qs) T') (fun i => Fin.tail (ρ i)) fun i => T i + (q - ρ i 0) * m i
lemma mle_line {κ} (ρ : Fin (κ + 1) → L) (f : Cube (κ + 1) → L) (q : L) : mle (Fin.tail ρ) (fold q f) = mle ρ f +
    (q - ρ 0) * mle (Fin.tail ρ) fun b => f (Fin.cons true b) - f (Fin.cons false b) := by
  rw [mle_tail ρ]; simp only [mle, fold, smul_eq_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring
theorem sl_sound (es) (i : I) (W : Prop) : ∀ (κ : ℕ) k (ρ : I → Fin κ → L) (T : I → L) (f : Cube κ → L),
    (∀ q T, ¬ (T i = mle q f ∧ W) → Doomed (k q T) es) → ¬ (T i = mle (ρ i) f ∧ W) →
    Doomed (sl κ k ρ T) (List.replicate κ ((1:ℚ) / Fintype.card L) ++ es)
  | 0, k, ρ, T, f, hk, h => hk _ _ (by rwa [Subsingleton.elim default (ρ i)])
  | κ + 1, k, ρ, T, f, hk, h => by
    set s := mle (Fin.tail (ρ i)) fun b => f (Fin.cons true b) - f (Fin.cons false b)
    refine Doomed.round (fun (m : I → L) (q : L) => W ∧ (T i - mle (ρ i) f - ρ i 0 * (m i - s)) + (m i - s) * q = 0) (fun m => ?_)
      fun m q hq => sl_sound es i W κ _ _ _ (fold q f) (fun qs T' h' => hk _ _ (by rwa [mle_tail])) fun z => hq ⟨z.2, ?_⟩
    · by_cases w : W
      · exact (pr_mono fun _ h => h.2).trans (pr_lin _ _ fun z => h ⟨by have := z.1; rw [z.2] at this; linear_combination this, w⟩)
      · rw [pr_false fun _ h => w h.1]; positivity
    · have := z.1; rw [mle_line] at this; linear_combination this

/-- Mirror rounds at levels n, .., 1. C holds the shared coefficients: Y_iJ = sum_z Rw_i(z) C(z, J). -/
def mr (δ : I → ℕ → L) (k : (Z → ℕ → L) → (I → L) → Proto) : ℕ → (Z → ℕ → L) → (I → L) → Proto
  | 0, C, T => k C T
  | n + 1, C, T => .round (I → L) L fun w σ =>
      mr δ k n (fun z => mf φ σ (n + 1) (C z)) fun i => T i - δ i (n + 1) * w i + σ * (φ ^ 2 ^ (n + 1)) (w i)
lemma Y_mf (Rw : Z → L) (C : Z → ℕ → L) (σ n) :
    (fun J => ∑ z, Rw z * mf φ σ n (C z) J) = mf φ σ n fun J => ∑ z, Rw z * C z J := by
  funext J; simp only [mf, mul_add, sum_add_distrib, mul_sum, mul_left_comm]
lemma gap (δ : ℕ → L) (n) (Y : ℕ → L) (T w : L) (h : T ≠ mir φ δ (n + 1) Y) :
    pr (fun σ => T - δ n * w + σ * (φ ^ 2 ^ n) w = mir φ δ n (mf φ σ n Y)) ≤ (1:ℚ) / Fintype.card L := by
  refine (pr_mono fun σ e => ?_).trans (pr_lin (T - δ n * w - mir φ δ n Y)
    ((φ ^ 2 ^ n) w - mir φ δ n fun J => Y (2 ^ n + J)) fun z => h ?_)
  · rw [mir_mf] at e; linear_combination e
  · rw [mir_split, ← sub_eq_zero.1 z.2, RingEquiv.symm_apply_apply]; linear_combination z.1
theorem mr_sound (δ : I → ℕ → L) (k es) (i : I) (W : Prop) (Rw : Z → L)
    (hk : ∀ C T, ¬ (T i = mir φ (δ i) 1 (fun J => ∑ z, Rw z * C z J) ∧ W) → Doomed (k C T) es) : ∀ (n : ℕ) C T,
    ¬ (T i = mir φ (δ i) (n + 1) (fun J => ∑ z, Rw z * C z J) ∧ W) →
    Doomed (mr φ δ k n C T) (List.replicate n ((1:ℚ) / Fintype.card L) ++ es)
  | 0, _, _, h => hk _ _ h
  | n + 1, C, T, h => by
    refine Doomed.round _ (fun w => ?_) fun w σ hσ => mr_sound δ k es i W Rw hk n _ _ hσ
    by_cases w' : W
    · refine (pr_mono fun σ e => ?_).trans (gap φ (δ i) (n + 1) _ (T i) (w i) fun z => h ⟨z, w'⟩)
      rw [← Y_mf]; exact e.1
    · rw [pr_false fun _ h => w' h.2]; positivity

variable {g ν : ℕ}
/-- Level 0 with the merging coin gamma, the plain sumcheck of sum Rw f, and the exact end; W is the
merged column check. -/
def ml (δ : Fin g → ℕ → L) (Rw : Fin g → Cube ν → L) (W : Prop) (C : Cube ν → ℕ → L) (T : Fin g → L) : Proto :=
  .round (Fin g → L) (L × L) fun w c =>
    cs ν (fun a' ξ y => .done (a' () * mle ξ (fun z => mf φ c.1 0 (C z) 0) = y ∧ W))
      (fun (_ : Unit) z => ∑ i, c.2 ^ i.rev.1 * Rw i z) (∑ i, c.2 ^ i.rev.1 * (T i - δ i 0 * w i + c.1 * φ (w i)))
theorem ml_sound (δ : Fin g → ℕ → L) (Rw : Fin g → Cube ν → L) (W : Prop) (i : Fin g) (C T)
    (h : ¬ (T i = mir φ (δ i) 1 (fun J => ∑ z, Rw i z * C z J) ∧ W)) :
    Doomed (ml φ δ Rw W C T) ((g : ℚ) / Fintype.card L :: (List.replicate ν ((2:ℚ) / Fintype.card L) ++ [])) := by
  by_cases w' : W
  swap
  · exact Doomed.keep (by positivity) fun _ _ => cs_keep _ _ (by positivity) _ _ _ _ fun _ _ _ z => w' z.2
  let e := fun (w : Fin g → L) (σ : L) j => T j - δ j 0 * w j + σ * φ (w j) - ∑ z, Rw j z * mf φ σ 0 (C z) 0
  refine Doomed.round (fun w c => (∑ j : Fin g, monomial j.rev.1 (e w c.1 j)).eval c.2 = 0) (fun w => ?_) fun w c hc =>
    cs_sound _ ν _ _ (fun _ z => mf φ c.1 0 (C z) 0) _ (fun a' ξ y h z => h (by simpa [mle] using z.1)) fun z => hc ?_
  · refine (pr_prod_le (P := fun σ => e w σ i = 0) (e := ((g - 1 : ℕ) : ℚ) / Fintype.card L) (by positivity)
      (Q := fun σ γ => (∑ j : Fin g, monomial j.rev.1 (e w σ j)).eval γ = 0) fun σ hσ => pr_roots _ (fun z => hσ ?_) _
        (natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_monomial_le _).trans (by have := j.rev.2; omega))).trans ?_
    · have := congrArg (coeff · i.rev.1) z
      simp only [finsetSum_coeff, coeff_monomial, coeff_zero] at this
      rwa [sum_eq_single i (fun j _ n => if_neg fun q => n (Fin.rev_injective (Fin.ext q))) (by simp), if_pos rfl] at this
    · have := (pr_mono (P := fun σ => e w σ i = 0) fun σ q => by
        rw [← Y_mf, mir_zero, pow_zero, pow_one]; exact sub_eq_zero.1 q).trans (gap φ (δ i) 0 _ (T i) (w i) fun z => h ⟨z, w'⟩)
      have p := i.pos
      rw [Nat.cast_sub p, sub_div]; push_cast; linarith
  · simp only [ip, Fintype.sum_unique, sum_mul] at z
    rw [sum_comm] at z
    simp only [eval_finsetSum, eval_monomial, e, sub_mul, sum_sub_distrib, sum_mul]
    rw [sub_eq_zero]
    refine (sum_congr rfl fun j _ => ?_).trans (z.symm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring))
    ring

variable {π κ : ℕ} {Y H Cl : Type} [Fintype Y] [DecidableEq Y] [Fintype H] [DecidableEq H]
/-- The appendix. Row i has coins delta_i, rho_i and table Rw_i; Kc are the fixed coefficients, so that
X_i(s, J) = sum_z Rw_i(z) Kc(s, J, z). gV i h c is the gap of the V equation of column c under the hints h,
gR i c e those of the R equations. -/
noncomputable def sharedHints (n : ℕ) (δ : Fin g → ℕ → L) (ρ : Fin g → Fin κ → L) (Rw : Fin g → Cube ν → L)
    (Kc : (Cube π ⊕ Y) × Cube κ → ℕ → Cube ν → L) (gV : Fin g → (Cube π ⊕ Y → L) → Cl → L) (gR : Fin g → Cl → H → L) : Proto :=
  .round (Fin g → Cube π ⊕ Y → L) ((H → L) × (Fin π → L) × (Y → L)) fun h c =>
    sl κ (fun q T => mr φ δ (ml φ δ Rw (∀ i x, gV i (h i) x + ∑ e, c.1 e * gR i x e = 0)) n
        (fun z J => ∑ s, (φ ^ J) (Sum.elim (eqv c.2.1) c.2.2 s.1 * eqv q s.2) * Kc s J z) T)
      ρ fun i => ∑ r, Sum.elim (eqv c.2.1) c.2.2 r * h i r

lemma pr_aff' {T : Type} [Fintype T] [DecidableEq T] (a : L) (e : T → L) (h : ¬ (a = 0 ∧ ∀ t, e t = 0)) :
    pr (fun θ : T → L => a + ∑ t, θ t * e t = 0) ≤ (1:ℚ) / Fintype.card L := by
  have := pr_affine a 0 e fun z => h ⟨z.1, z.2.2⟩
  rw [pr_prod fun (x : L) (θ : T → L) => a + 0 * x + ∑ t, θ t * e t = 0] at this
  have c : (Fintype.card L : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simpa [c] using this

/-- Algebra: if under the TRUE weights (those the descent leaves) some column equation of some
row fails, the appendix is doomed. -/
theorem shared_hints_sound (hπ : 1 ≤ π) (n : ℕ) (δ : Fin g → ℕ → L) (ρ : Fin g → Fin κ → L) (Rw : Fin g → Cube ν → L)
    (Kc : (Cube π ⊕ Y) × Cube κ → ℕ → Cube ν → L) (gV : Fin g → (Cube π ⊕ Y → L) → Cl → L) (gR : Fin g → Cl → H → L)
    (i : Fin g) (x : Cl)
    (bad : ¬ (gV i (fun r => mle (ρ i) fun j =>
      dC (n + 1) φ (fun s => δ i s) (fun s J => ∑ z, Rw i z * Kc s J z) (r, j) 0) x = 0 ∧ ∀ e, gR i x e = 0)) :
    Doomed (sharedHints φ n δ ρ Rw Kc gV gR) ((π : ℚ) / Fintype.card L :: (List.replicate κ ((1:ℚ) / Fintype.card L) ++
      (List.replicate n ((1:ℚ) / Fintype.card L) ++ ((g : ℚ) / Fintype.card L ::
        (List.replicate ν ((2:ℚ) / Fintype.card L) ++ []))))) := by
  simp only [dC_mir, mul_zero, zero_add] at bad
  set a := fun r j => mir φ (δ i) (n + 1) fun J => ∑ z, Rw i z * Kc (r, j) J z
  have one : (1:ℚ) / Fintype.card L ≤ (π : ℚ) / Fintype.card L :=
    div_le_div_of_nonneg_right (by exact_mod_cast hπ) (by positivity)
  refine Doomed.round (fun h c => ∑ r, Sum.elim (eqv c.2.1) c.2.2 r * (h i r - mle (ρ i) (a r)) = 0 ∧
    gV i (h i) x + ∑ e, c.1 e * gR i x e = 0) (fun h => ?_) fun h c hc =>
    sl_sound _ i _ κ _ _ _ (fun j => ∑ r, Sum.elim (eqv c.2.1) c.2.2 r * a r j) (fun q T hT =>
      mr_sound φ δ _ _ i _ (Rw i) (ml_sound φ δ Rw _ i) n _ _ fun z => hT ⟨z.1.trans ?_, z.2⟩) fun z => hc ⟨?_, z.2 i x⟩
  · by_cases t : h i = fun r => mle (ρ i) (a r)
    · have := pr_prod_le (P := fun ψ : H → L => gV i (h i) x + ∑ e, ψ e * gR i x e = 0) (e := 0) le_rfl
        (Q := fun ψ (_ : (Fin π → L) × (Y → L)) => gV i (h i) x + ∑ e, ψ e * gR i x e = 0) fun ψ n => (pr_false fun _ => n).le
      exact (pr_mono fun _ z => z.2).trans (this.trans ((add_zero _).le.trans ((pr_aff' _ _ (t ▸ bad)).trans one)))
    refine (pr_mono fun _ z => z.1).trans ((pr_prod_le (P := fun _ : H → L => False) (e := (π : ℚ) / Fintype.card L) (by positivity)
      (Q := fun _ (p : (Fin π → L) × (Y → L)) => ∑ r, Sum.elim (eqv p.1) p.2 r * (h i r - mle (ρ i) (a r)) = 0)
      fun _ _ => ?_).trans (by rw [pr_false fun _ => id, zero_add]))
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    by_cases y : ∀ y, h i (.inr y) - mle (ρ i) (a (.inr y)) = 0
    · have := pr_prod_le (P := fun p : Fin π → L => ∑ b, eqv p b * (h i (.inl b) - mle (ρ i) (a (.inl b))) = 0) (e := 0) le_rfl
        (Q := fun p (_ : Y → L) => ∑ b, eqv p b * (h i (.inl b) - mle (ρ i) (a (.inl b))) = 0) fun ψ n => (pr_false fun _ => n).le
      simp only [y, mul_zero, sum_const_zero, add_zero] at this ⊢
      refine this.trans (pr_mle π _ fun z => t (funext fun r => ?_))
      rcases r with b | r
      exacts [sub_eq_zero.1 (congrFun z b), sub_eq_zero.1 (y r)]
    · refine (pr_prod_le (P := fun _ : Fin π → L => False) (e := (1:ℚ) / Fintype.card L) (by positivity)
        (Q := fun p (p' : Y → L) => ∑ b, eqv p b * (h i (.inl b) - mle (ρ i) (a (.inl b))) +
          ∑ r, p' r * (h i (.inr r) - mle (ρ i) (a (.inr r))) = 0) fun _ _ => pr_aff' _ _ fun z => y z.2).trans ?_
      rwa [pr_false fun _ => id, zero_add]
  · have := mir_sum φ (δ i) (n + 1) (fun s : (Cube π ⊕ Y) × Cube κ => Sum.elim (eqv c.2.1) c.2.2 s.1 * eqv q s.2)
      fun s J => ∑ z, Rw i z * Kc s J z
    refine Eq.trans (congrArg _ (funext fun J => ?_)) (this.trans ?_)
    · simp only [mul_sum]; rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
    · rw [Fintype.sum_prod_type, sum_comm, mle]
      exact sum_congr rfl fun j _ => by rw [mul_sum]; exact sum_congr rfl fun r _ => by simp only [a]; ring
  · simp only [mul_sub, sum_sub_distrib, z.1, mle, mul_sum]
    rw [sum_comm, sub_eq_zero]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma sl_complete {I : Type} : ∀ (κ : ℕ) k (ρ : I → Fin κ → L) (T : I → L) (f : I → Cube κ → L),
    (∀ q T, (∀ i, T i = mle q (f i)) → Complete (k q T)) → (∀ i, T i = mle (ρ i) (f i)) → Complete (sl κ k ρ T)
  | 0, _, ρ, _, _, hk, h => hk _ _ fun i => by rw [Subsingleton.elim default (ρ i), h]
  | κ + 1, _, ρ, _, f, hk, h => ⟨fun i => mle (Fin.tail (ρ i)) fun b => f i (Fin.cons true b) - f i (Fin.cons false b),
      fun q => sl_complete κ _ _ _ (fun i => fold q (f i)) (fun qs T' h' => hk _ _ fun i => by rw [mle_tail]; exact h' i)
        fun i => by rw [mle_line, h]⟩
lemma mr_complete {I : Type} (δ : I → ℕ → L) (k) (Rw : I → Z → L)
    (hk : ∀ C T, (∀ i, T i = mir φ (δ i) 1 fun J => ∑ z, Rw i z * C z J) → Complete (k C T)) : ∀ (n : ℕ) C T,
    (∀ i, T i = mir φ (δ i) (n + 1) fun J => ∑ z, Rw i z * C z J) → Complete (mr φ δ k n C T)
  | 0, _, _, h => hk _ _ h
  | n + 1, C, T, h => ⟨fun i => (φ ^ 2 ^ (n + 1)).symm (mir φ (δ i) (n + 1) fun J => ∑ z, Rw i z * C z (2 ^ (n + 1) + J)),
      fun σ => mr_complete δ k Rw hk n _ _ fun i => by
        rw [Y_mf, mir_mf, h, mir_split, RingEquiv.apply_symm_apply]; ring⟩
/-- The appendix is complete when all column equations hold under the true weights. -/
theorem shared_hints_complete (n : ℕ) (δ : Fin g → ℕ → L) (ρ : Fin g → Fin κ → L) (Rw : Fin g → Cube ν → L)
    (Kc : (Cube π ⊕ Y) × Cube κ → ℕ → Cube ν → L) (gV : Fin g → (Cube π ⊕ Y → L) → Cl → L) (gR : Fin g → Cl → H → L)
    (ok : ∀ i x, gV i (fun r => mle (ρ i) fun j =>
      dC (n + 1) φ (fun s => δ i s) (fun s J => ∑ z, Rw i z * Kc s J z) (r, j) 0) x = 0 ∧ ∀ e, gR i x e = 0) :
    Complete (sharedHints φ n δ ρ Rw Kc gV gR) := by
  simp only [dC_mir, mul_zero, zero_add] at ok
  refine ⟨fun i r => mle (ρ i) fun j => mir φ (δ i) (n + 1) fun J => ∑ z, Rw i z * Kc (r, j) J z, fun c => ?_⟩
  refine sl_complete κ _ _ _ (fun i j => ∑ r, Sum.elim (eqv c.2.1) c.2.2 r *
      mir φ (δ i) (n + 1) fun J => ∑ z, Rw i z * Kc (r, j) J z) (fun q T hT => mr_complete φ δ _ Rw (fun C T h => ?_)
    n _ _ fun i => (hT i).trans ?_) fun i => ?_
  · refine ⟨fun i => φ.symm (∑ z, Rw i z * C z 1), fun c' => ?_⟩
    refine cs_complete ν _ _ (fun _ z => mf φ c'.1 0 (C z) 0) _ (fun a' ξ y h => ?_) ?_
    · exact ⟨by simpa [mle] using h, fun i x => (congrArg (· + _) (ok i x).1).trans (by simp [(ok i x).2])⟩
    simp only [ip, Fintype.sum_unique, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [h, mir_split, mir_zero, mir_zero]
    simp only [mf, mul_assoc, ← mul_sum, pow_zero, pow_one, add_zero, RingEquiv.apply_symm_apply, RingAut.one_apply, mul_add,
      sum_add_distrib, mul_left_comm (Rw i _) c'.1]
    ring
  · have := mir_sum φ (δ i) (n + 1) (fun s : (Cube π ⊕ Y) × Cube κ => Sum.elim (eqv c.2.1) c.2.2 s.1 * eqv q s.2)
      fun s J => ∑ z, Rw i z * Kc s J z
    refine (Eq.trans (congrArg _ (funext fun J => ?_)) (this.trans ?_)).symm
    · simp only [mul_sum]; rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
    · rw [Fintype.sum_prod_type, sum_comm, mle]
      exact sum_congr rfl fun j _ => by rw [mul_sum]; exact sum_congr rfl fun r _ => by ring
  · simp only [mle, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
end AesProofSig
#print axioms AesProofSig.shared_hints_complete
#print axioms AesProofSig.dC_mir
#print axioms AesProofSig.shared_hints_sound
