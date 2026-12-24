import ProofStages
import OneWayness
/-! Simulation: the rank of the column sumcheck for any coins. -/
open Finset Polynomial
namespace AesProofSig
variable {L : Type} [Field L] [Fintype L]

section rank
variable {W : Type} [Fintype W]
/-- The honest messages of the column rounds (the ones used in cs_complete). -/
def tr : (κ : ℕ) → (Fin κ → L) → (W → Cube κ → L) → (W → Cube κ → L) → Fin κ → L × L
  | 0, _, _, _ => default
  | κ + 1, ρ, a, t => Fin.cons (hon a t) (tr κ (Fin.tail ρ) (fun w => fold (ρ 0) (a w)) fun w => fold (ρ 0) (t w))
/-- The verifier's last running value. -/
def last : (κ : ℕ) → (Fin κ → L) → L → (Fin κ → L × L) → L
  | 0, _, y, _ => y
  | κ + 1, ρ, y, g => last κ (Fin.tail ρ) (nxt y (g 0) (ρ 0)) (Fin.tail g)
def mle {κ : ℕ} (ρ : Fin κ → L) (t : Cube κ → L) : L := ∑ j, eqv ρ j * t j
lemma mle_tail {κ : ℕ} (ρ : Fin (κ + 1) → L) (t) : mle ρ t = mle (Fin.tail ρ) (fold (ρ 0) t) := by
  rw [mle, mle, ← mle_fold, Fin.cons_self_tail]
lemma last_tr : ∀ (κ : ℕ) (ρ : Fin κ → L) (a t : W → Cube κ → L),
    last κ ρ (ip a t) (tr κ ρ a t) = ∑ w, mle ρ (a w) * mle ρ (t w)
  | 0, ρ, a, t => by simp only [last, ip, mle, sum_cube0, eqv0, one_mul]
  | κ + 1, ρ, a, t => by
    simp only [last, tr, Fin.cons_zero, Fin.tail_cons, ← ip_fold, last_tr κ, ← mle_tail]
lemma last_sub : ∀ (κ : ℕ) (ρ : Fin κ → L) (y y' : L) (g g'),
    last κ ρ (y - y') (g - g') = last κ ρ y g - last κ ρ y' g'
  | 0, _, _, _, _, _ => rfl
  | κ + 1, ρ, y, y', g, g' => by
    simp only [last, ← last_sub κ]
    congr 1
    simp only [nxt, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub]; ring
lemma fold_add {κ} (c : L) (s t : Cube (κ + 1) → L) : fold c (s + t) = fold c s + fold c t := by
  funext b; simp only [fold, Pi.add_apply, smul_eq_mul]; ring
lemma tr_add : ∀ (κ : ℕ) (ρ : Fin κ → L) (a s t : W → Cube κ → L), tr κ ρ a (s + t) = tr κ ρ a s + tr κ ρ a t
  | 0, _, _, _, _ => Subsingleton.elim _ _
  | κ + 1, ρ, a, s, t => by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [tr, Fin.cons_zero, Pi.add_apply, hon, Prod.mk_add_mk, ← sum_add_distrib]
      congr 1 <;> exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    · simp only [tr, Fin.cons_succ, Pi.add_apply, fold_add]
      exact congrFun (tr_add κ _ _ (fun w => fold (ρ 0) (s w)) fun w => fold (ρ 0) (t w)) i
lemma ip_add {κ} (a s t : W → Cube κ → L) : ip a (s + t) = ip a s + ip a t := by
  simp [ip, mul_add, sum_add_distrib]

/-- alpha(j) - alpha(rho) for alpha(X) = sum gamma_i X_i. -/
def alw {κ : ℕ} (γ ρ : Fin κ → L) (j : Cube κ) : L := ∑ i, γ i * ((if j i then 1 else 0) - ρ i)
lemma alw_cons {κ} (γ ρ : Fin (κ + 1) → L) (b j) : alw γ ρ (Fin.cons b j) =
    γ 0 * ((if b then 1 else 0) - ρ 0) + alw (Fin.tail γ) (Fin.tail ρ) j := by
  simp [alw, Fin.sum_univ_succ, Fin.tail]
lemma alw_fold {κ} (γ ρ : Fin (κ + 1) → L) : fold (ρ 0) (alw γ ρ) = alw (Fin.tail γ) (Fin.tail ρ) := by
  funext j; simp [fold, alw_cons]; ring

/-- RANK. For any coins rho and nonzero gamma, a single row pi under the weights alpha - alpha(rho)
reaches EVERY (y, messages) that obeys the one check: rank 2 kappa of 2 kappa + 1. -/
theorem col_rank : ∀ (κ : ℕ) (γ ρ : Fin κ → L), (∀ i, γ i ≠ 0) → ∀ y g, last κ ρ y g = 0 →
    ∃ π : Cube κ → L, ip (fun _ : Unit => alw γ ρ) (fun _ => π) = y ∧
      tr κ ρ (fun _ : Unit => alw γ ρ) (fun _ => π) = g
  | 0, γ, ρ, _, y, g, h => ⟨0, by simp [ip]; exact h.symm, Subsingleton.elim _ _⟩
  | 1, γ, ρ, hγ, y, g, h => by
    have h0 := hγ 0
    simp only [last, nxt] at h
    have z : ∀ j, alw (Fin.tail γ) (Fin.tail ρ) j = 0 := fun j => by simp [alw]
    refine ⟨fun j => ((y - 2 * (g 0).1 - (g 0).2) + (g 0).2 * ρ 0 + if j 0 then (g 0).2 else 0) / γ 0, ?_, ?_⟩
    · simp only [ip, Fintype.sum_unique, sum_cube, sum_cube0, alw_cons, z, Fin.cons_zero]
      simp; field_simp; linear_combination (-2) * h
    · funext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      simp only [tr, Fin.cons_zero, hon, Fintype.sum_unique, sum_cube0, alw_cons, z]
      ext
      · simp; field_simp; linear_combination (-1) * h
      · simp; field_simp; ring
  | κ + 2, γ, ρ, hγ, y, g, h => by
    obtain ⟨π, h1, h2⟩ := col_rank (κ + 1) (Fin.tail γ) (Fin.tail ρ) (fun i => hγ _) _ _ h
    have g0 := hγ 0
    have g1 : Fin.tail γ 0 ≠ 0 := hγ 1
    have two : ∀ u v : L, ∃ σ : Cube (κ + 1) → L, ∑ j, σ j = u ∧ ∑ j, alw (Fin.tail γ) (Fin.tail ρ) j * σ j = v := by
      intro u v
      set w := alw (Fin.tail γ) (Fin.tail ρ)
      have d : w (Fin.cons true default) = w (Fin.cons false default) + Fin.tail γ 0 := by
        simp only [w, alw_cons]; simp; ring
      refine ⟨Pi.single (Fin.cons false default) (u - (v - u * w (Fin.cons false default)) / Fin.tail γ 0) +
        Pi.single (Fin.cons true default) ((v - u * w (Fin.cons false default)) / Fin.tail γ 0), ?_, ?_⟩
      · simp [sum_add_distrib]
      · simp only [Pi.add_apply, mul_add, sum_add_distrib, Pi.single_apply, mul_ite, mul_zero, sum_ite_eq',
          mem_univ, if_true, d]
        field_simp; ring
    obtain ⟨σ, s1, s2⟩ := two ((g 0).2 / γ 0) ((y - 2 * (g 0).1 - (g 0).2) + 2 * (g 0).2 * ρ 0 - γ 0 * ∑ j, π j)
    have s1' : γ 0 * ∑ j, σ j = (g 0).2 := by rw [s1]; field_simp
    simp only [ip, Fintype.sum_unique, nxt] at h1
    have ex : ∀ x : L, ∑ j, (γ 0 * (x - ρ 0) + alw (Fin.tail γ) (Fin.tail ρ) j) * (π j + (x - ρ 0) * σ j) =
        (g 0).1 + (y - 2 * (g 0).1 - (g 0).2) * x + (g 0).2 * x ^ 2 := fun x => by
      have : ∑ j, (γ 0 * (x - ρ 0) + alw (Fin.tail γ) (Fin.tail ρ) j) * (π j + (x - ρ 0) * σ j) =
          ∑ j, alw (Fin.tail γ) (Fin.tail ρ) j * π j + (x - ρ 0) * (γ 0 * ∑ j, π j) +
          (x - ρ 0) * ∑ j, alw (Fin.tail γ) (Fin.tail ρ) j * σ j + (x - ρ 0) ^ 2 * (γ 0 * ∑ j, σ j) := by
        simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
      rw [this, h1, s2, s1']; ring
    refine ⟨fun j => π (Fin.tail j) + ((if j 0 then 1 else 0) - ρ 0) * σ (Fin.tail j), ?_, ?_⟩
    · simp only [ip, Fintype.sum_unique]
      rw [sum_cube]
      simp only [alw_cons, Fin.cons_zero, Fin.tail_cons, sum_add_distrib, ex]
      simp; ring
    · rw [tr, ← Fin.cons_self_tail g, ← h2]
      congr 1
      · simp only [hon, Fintype.sum_unique, alw_cons, Fin.cons_zero, Fin.tail_cons, ex]
        ext
        · simp
        · simp only []
          rw [← s1', mul_sum]; exact sum_congr rfl fun _ _ => by simp; ring
      · simp only [alw_fold]
        congr 1
        funext _ j; simp [fold]; ring
end rank
end AesProofSig
#print axioms AesProofSig.col_rank
