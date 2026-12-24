import QuantumEvenMansour.Basic.Paths

/-! # Independent round keys make the rounds independent

Wherever the paths leave one round, a fresh key sends them to a random place in the next. So an inequality that holds for
one round on average over its key, wherever the paths come from, can be applied to the rounds one after another. This is
the induction in Lemma 9.2. The paper works outwards from the queried round. We count the query as one more factor, and
go through the rounds in order. -/

noncomputable section
namespace QuantumEvenMansour.Independent
open Equiv Finset
open scoped BigOperators
variable {X ι : Type} [AddCommGroup X] [Fintype ι] {ℓ : ℕ}

theorem expect_cons {α : Type} [Fintype α] (f : (Fin (ℓ + 1) → α) → ℝ) :
    𝔼 z, f z = 𝔼 a : α, 𝔼 rest : Fin ℓ → α, f (Fin.cons a rest) :=
  (expect_comp (Fin.consEquiv fun _ => α) f).symm.trans (expect_prod_type _)

theorem sum_cons_right (f : (Fin (ℓ + 1) → ι) → ℝ) : ∑ I, f I = ∑ rest : Fin ℓ → ι, ∑ i, f (Fin.cons i rest) :=
  ((Fin.consEquiv fun _ => ι).sum_comp f).symm.trans ((Fintype.sum_prod_type _).trans sum_comm)

/-- The map from the labels to the inputs of round `c`. -/
def inputs (k : Fin ℓ → X) (H : Layers ℓ X) (c : Fin ℓ) : Perm X := Equiv.addRight (k c) * H c.castSucc

theorem inputs_cons (κ : X) (k : Fin ℓ → X) (σ : Perm X) (H : Layers ℓ X) :
    inputs (Fin.cons κ k) (Fin.cons σ H) = Fin.cons (Equiv.addRight κ * σ) (inputs k H) :=
  funext fun c => Fin.cases rfl (fun _ => rfl) c

variable [Fintype X] [DecidableEq X]

/-- The functions `T i` of the inputs and outputs of one round behave like orthogonal functions of squared lengths at most
`w i`, on average over the round's key. The paths may come from anywhere. -/
def RoundBound (T : ι → Perm X → Perm X → ℝ) (w : ι → ℝ) : Prop :=
  ∀ (σ : Perm X) (g : ι → ℝ), 𝔼 κ : X, 𝔼 τ : Perm X, (∑ i, g i * T i (Equiv.addRight κ * σ) τ) ^ 2 ≤ ∑ i, w i * g i ^ 2

/-- The bounds of the rounds multiply. -/
theorem sweep (T : Fin ℓ → ι → Perm X → Perm X → ℝ) (w : Fin ℓ → ι → ℝ) (nonneg : ∀ c i, 0 ≤ w c i)
    (bound : ∀ c, RoundBound (T c) (w c)) (σ : Perm X) (g : (Fin ℓ → ι) → ℝ) :
    𝔼 k : Fin ℓ → X, 𝔼 H : Fin ℓ → Perm X, (∑ I, g I * ∏ c, T c (I c) (inputs k (Fin.cons σ H) c) (H c)) ^ 2 ≤
      ∑ I, (∏ c, w c (I c)) * g I ^ 2 := by
  induction ℓ generalizing σ with
  | zero => simp
  | succ ℓ ih =>
    calc _ = 𝔼 κ : X, 𝔼 τ : Perm X, 𝔼 k : Fin ℓ → X, 𝔼 H : Fin ℓ → Perm X,
          (∑ I : Fin ℓ → ι, (∑ i, g (Fin.cons i I) * T 0 i (Equiv.addRight κ * σ) τ) *
            ∏ c, T c.succ (I c) (inputs k (Fin.cons τ H) c) (H c)) ^ 2 := by
          simp only [expect_cons, sum_cons_right, inputs_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, sum_mul,
            mul_assoc]
          exact expect_congr rfl fun κ _ => expect_comm _ _ _
      _ ≤ 𝔼 κ : X, 𝔼 τ : Perm X, ∑ I : Fin ℓ → ι,
          (∏ c, w c.succ (I c)) * (∑ i, g (Fin.cons i I) * T 0 i (Equiv.addRight κ * σ) τ) ^ 2 :=
        expect_le_expect fun κ _ => expect_le_expect fun τ _ =>
          ih (fun c => T c.succ) (fun c => w c.succ) (fun c => nonneg c.succ) (fun c => bound c.succ) τ _
      _ ≤ ∑ I : Fin ℓ → ι, (∏ c, w c.succ (I c)) * ∑ i, w 0 i * g (Fin.cons i I) ^ 2 := by
          simp only [expect_sum_comm, ← mul_expect]
          exact sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (bound 0 σ _) (prod_nonneg fun c _ => nonneg _ _)
      _ = _ := by
          simp only [sum_cons_right, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_sum]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The first round needs no key of its own, since the labels are already uniform. -/
theorem expect_inputs {Key : Type} [Fintype Key] [Nonempty Key] {k : Key → Fin (ℓ + 1) → X}
    (independent : (law fun K => Fin.tail (k K)) = unif _) (F : (Fin (ℓ + 1) → Perm X) → (Fin (ℓ + 1) → Perm X) → ℝ) :
    𝔼 K : Key, 𝔼 H : Layers (ℓ + 1) X, F (inputs (k K) H) (Fin.tail H) =
      𝔼 σ : Perm X, 𝔼 k : Fin (ℓ + 1) → X, 𝔼 H : Fin (ℓ + 1) → Perm X, F (inputs k (Fin.cons σ H)) H := by
  have absorb (k : Fin (ℓ + 1) → X) : 𝔼 σ : Perm X, 𝔼 H : Layers ℓ X, F (inputs k (Fin.cons σ H)) H =
      𝔼 σ : Perm X, 𝔼 H : Layers ℓ X, F (Fin.cons σ (inputs (Fin.tail k) H)) H := by
    obtain ⟨κ, k, rfl⟩ : ∃ κ k', k = Fin.cons κ k' := ⟨k 0, Fin.tail k, (Fin.cons_self_tail k).symm⟩
    simp only [inputs_cons, Fin.tail_cons]
    exact expect_comp (Equiv.mulLeft (Equiv.addRight κ)) fun σ => 𝔼 H : Layers ℓ X, F (Fin.cons σ (inputs k H)) H
  rw [expect_comm (ι := Perm X)]
  simp only [expect_cons (ℓ := ℓ + 1), Fin.tail_cons, absorb]
  rw [expect_cons (α := X)]
  simp only [Fin.tail_cons, Fintype.expect_const]
  exact expect_comp_of_uniform independent fun k => 𝔼 σ : Perm X, 𝔼 H : Layers ℓ X, F (Fin.cons σ (inputs k H)) H

end QuantumEvenMansour.Independent
