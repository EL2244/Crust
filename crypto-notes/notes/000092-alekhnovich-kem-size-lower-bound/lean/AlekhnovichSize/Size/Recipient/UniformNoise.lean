import AlekhnovichSize.Size.Recipient.Experiment
import AlekhnovichSize.Size.Recipient.Independence

/-!
# Under uniform noise the parties almost never agree (Lemma A.5)

With uniform noise the sender's table is uniform, whatever the recipient holds. In a real execution it is usually uniform as
well. So a recipient that could cope with uniform noise would be an eavesdropper, who finds the key from the hint alone.
-/

noncomputable section
namespace AlekhnovichSize
open Complexity Cryptography Filter Finset Matrix Real

variable {P : Exchange} {lam c : ℕ}

/-- A few error vectors are independent even on a given set of `k` positions. -/
private theorem pr_parts_dependent_le {n k ℓ t : ℕ} {part : Fin k → Fin n} (inj : Function.Injective part) (few : 2 * ℓ ≤ k)
    (light : 2 * t ≤ n) : (((fixedWeight n t).iid (Fin ℓ)).pr fun e => ¬LinearIndependent F2 fun i => e i ∘ part) ≤
      ℓ * ((n + 1) * exp (-(t * k / n / 2))) := by
  have := pr_dependent_le (μ := fun _ : Fin ℓ => (fixedWeight n t).map (· ∘ part)) (ε := (n + 1) * exp (-(t * k / n / 2))) 0
  rw [Law.pi_map, Fintype.card_fin] at this
  refine this fun i V small => ?_
  refine (pr_fixedWeight_mem_le (φ := .funLeft F2 F2 part) (V := V) (s := k - ℓ) inj.surjective_comp_right
    ((Nat.add_le_add_right small _).trans (by simp; omega)) light).trans ?_
  have : (k / 2 : ℝ) ≤ (k - ℓ : ℕ) := by rw [div_le_iff₀ two_pos]; exact_mod_cast (by omega : k ≤ (k - ℓ) * 2)
  rw [show (t * k / n / 2 : ℝ) = t * (k / 2) / n by ring]
  gcongr

/-- The halves `vᵢ` of the recipient's vectors are usually independent, and so are the halves `wⱼ` of the sender's. -/
theorem eventually_halves_independent (c : ℕ) : ∀ᶠ lam : ℕ in atTop, ∀ P : Exchange, P.Sound lam c →
    1 / 2 ≤ (P.recipientErrors.pr fun e => LinearIndependent F2 fun i => P.back (e i)) ∧
    1 / 2 ≤ (P.senderErrors.pr fun f => LinearIndependent F2 fun j => P.front (f j)) := by
  filter_upwards [eventually_spread c 2,
    show ∀ᶠ lam : ℕ in atTop, (lam : ℝ) ^ c * (((lam : ℝ) ^ c + 1) * exp (-(lam / logb 2 lam ^ 2))) ≤ 1 / 2 by growth]
    with lam spread small P h
  have length : (P.n : ℝ) ≤ (lam : ℝ) ^ c := by exact_mod_cast h.length
  have key {k ℓ t : ℕ} {part : Fin k → Fin P.n} (inj : Function.Injective part) (few : 2 * ℓ ≤ k) (light : 4 * t ≤ P.n)
      (le : ℓ ≤ P.n) (spread : 2 * (lam / logb 2 lam ^ 2) ≤ t * k / P.n) :
      1 / 2 ≤ ((fixedWeight P.n t).iid (Fin ℓ)).pr fun e => LinearIndependent F2 fun i => e i ∘ part := by
    have le : (ℓ : ℝ) ≤ (lam : ℝ) ^ c := (Nat.cast_le.2 le).trans length
    have spread : lam / logb 2 lam ^ 2 ≤ t * k / P.n / 2 := by linarith
    have := (pr_parts_dependent_le (t := t) inj few (by omega)).trans (le_trans (by gcongr ?_ * ((?_ + 1) * exp (-?_))) small)
    rw [Law.pr_not] at this
    linarith
  exact ⟨key (Fin.natAdd_injective ..) h.vectors.2.1 h.weights.1 h.le_n.1 (spread P h).1,
    key (Fin.castAdd_injective ..) h.vectors.2.2 h.weights.2 h.le_n.2.1 (spread P h).2⟩

/-- For such vectors the shared bits are independent affine forms in the matrix, so the sender's table is uniform. -/
theorem Exchange.law_sharedBits {e : Fin P.ℓA → Str P.n} {f : Fin P.ℓB → Str P.n}
    (he : LinearIndependent F2 fun i => P.back (e i)) (hf : LinearIndependent F2 fun j => P.front (f j)) :
    (law fun A => P.sharedBits (P.publicKey A e) f) = unif P.Table := by
  obtain ⟨V', hV⟩ := exists_rightInverse_of_independent he
  obtain ⟨W', hW⟩ := exists_rightInverse_of_independent hf
  set V := of fun i => P.back (e i)
  set W := of fun j => P.front (f j)
  have forms : (law fun A : P.Setup => (of.symm (W * (A * Vᵀ)) : P.Table)) = unif P.Table :=
    Noise.law_additive (fun A B => by rw [Matrix.add_mul, Matrix.mul_add]; rfl) fun T => ⟨W' * of T * V'ᵀ, by
      simp only [Matrix.mul_assoc, ← transpose_mul, hV, transpose_one, Matrix.mul_one]
      simp only [← Matrix.mul_assoc, hW, Matrix.one_mul, Equiv.symm_apply_apply]⟩
  refine (law_congr fun A => ?_).trans ((law_comp forms _).trans (law_add_left fun j i => P.front (e i) ⬝ᵥ P.front (f j)))
  funext j i
  exact (add_dotProduct ..).trans (congrArg (_ + ·) (dotProduct_comm ..))

/-- **Lemma A.5.** Whatever the recipient holds, it finds the key with probability `poly / 2^λ` if the noise is uniform. -/
theorem eventually_uniform_noise (c : ℕ) : ∀ᶠ lam : ℕ in atTop, ∀ (P : Exchange) (K : AlekhnovichKEM P), K.Achieves lam c →
    ∀ e A a, ((unif P.Table).ex fun Z => K.agreement ((e, Z), A, a)) ≤ 8 * (lam : ℝ) ^ c / 2 ^ lam := by
  classical
  filter_upwards [eventually_sound c, eventually_halves_independent c] with lam sound independent P K h e₀ A₀ a₀
  obtain ⟨he, hf⟩ := independent P (sound P K h)
  -- The eavesdropper runs the recipient on the fixed values and the real hint. This is its chance, given the sender's table.
  let chance (V : P.Table) := K.encaps.ex fun encaps => K.decaps.pr fun decaps => decaps (A₀, e₀, a₀, (encaps V).1) = (encaps V).2
  have nonneg (V) : 0 ≤ chance V := Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..
  have uniform : ((unif P.Table).ex fun Z => K.agreement ((e₀, Z), A₀, a₀)) = (unif _).ex chance := by
    simp only [K.agreement_eq]
    exact ex_unif_comp (law_add_left _) chance
  let success := (P.recipientErrors.prod P.senderErrors).ex fun w =>
    (unif _).ex fun A => chance (P.sharedBits (P.publicKey A w.1) w.2)
  have often : 1 / 2 * (1 / 2) * (unif _).ex chance ≤ success := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul he hf (by norm_num) (Law.pr_nonneg ..)) (Law.ex_nonneg _ _ nonneg)).trans ?_
    rw [← Law.pr_prod_and, Law.pr_eq, ← Law.ex_mul_const]
    refine Law.ex_mono _ fun w => ?_
    split_ifs with good
    · rw [one_mul, ex_unif_comp (Exchange.law_sharedBits good.1 good.2)]
    · rw [zero_mul]
      exact Law.ex_nonneg _ _ fun _ => nonneg _
  have one : 1 ≤ lam ^ c := h.admissible.n_pos.trans_le h.length
  have seldom : success ≤ 1 / 2 ^ K.keyLength + (lam ^ c : ℕ) / 2 ^ (lam : ℝ) := by
    refine le_trans (le_of_eq ?_) (K.decaps.ex_le_const_support fun decaps hD =>
      h.secure _ one (fun view => decaps (A₀, e₀, a₀, view.2.2.2)) ((h.decapsGates _ hD).comp_proj (by fun_prop)))
    simp only [success, chance, AlekhnovichKEM.session, Law.pr_eq, Law.ex_bind, Law.ex_map, Law.ex_prod, Law.ex_comm K.decaps,
      Law.ex_comm (unif P.Setup) P.recipientErrors, Law.ex_comm (unif P.Setup) P.senderErrors]
  have guess : (1 / 2 ^ K.keyLength : ℝ) ≤ (lam : ℝ) ^ c / 2 ^ lam :=
    div_le_div₀ (by positivity) (by exact_mod_cast one) (by positivity) (pow_le_pow_right₀ one_le_two h.longKey)
  rw [rpow_natCast, Nat.cast_pow] at seldom
  rw [uniform, mul_div_assoc]
  linarith

/-- Lemma A.5, averaged over the matrix and the strings that stand for the syndromes. -/
theorem eventually_blind_uniform_noise (c : ℕ) : ∀ᶠ lam : ℕ in atTop, ∀ (P : Exchange) (K : AlekhnovichKEM P), K.Achieves lam c →
    ∀ e, ((unif P.Table).ex fun Z => K.blindAgreement (e, Z)) ≤ 8 * (lam : ℝ) ^ c / 2 ^ lam := by
  filter_upwards [eventually_uniform_noise c] with lam rare P K h e
  exact (Law.ex_comm ..).trans_le (Law.ex_le_const _ fun p => rare P K h e p.1 p.2)

end AlekhnovichSize
