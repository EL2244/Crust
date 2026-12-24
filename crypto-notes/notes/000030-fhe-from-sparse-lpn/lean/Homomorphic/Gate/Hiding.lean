import Homomorphic.Gate.Gate
import Homomorphic.Security.Sender

/-! # The tables of a gate hide its input keys -/

set_option synthInstance.maxSize 1024

noncomputable section
namespace Homomorphic
open Complexity Cryptography Real Shared

variable {D : ℕ → Shape} {I S : ℕ} {ε : ℝ}

/-- **Condition (8.7).** The message of every table has at most half as many bits as a block has zero entries. -/
structure ShortMessages (D : ℕ → Shape) (I : ℕ) : Prop where
  product : 2 * ((D I).M * (D I).n + 1) ^ 2 ≤ (D 0).m
  change : ∀ i < I, 2 * ((D i).M * (D i).n) ≤ (D (i + 1)).m
  sender : 2 * (D I).L ≤ (D I).m

/-- The messages are replaced by zeros, from the last stage to the first. -/
theorem gateTables_hide (hides : ∀ i ≤ I, (D i).Hides S ε) (short : ShortMessages D I) (s' s'' : Key (D I)) :
    (unif (GateSecret D I)).bind (gateTables s' s'') ≈[S, I * ε + ε]
      (sealed (D 0) 0).prod (Law.pi fun i : Fin I => sealed (D (i + 1)) 0) := by
  have first := hides 0 I.zero_le (Monomial (D I)) (by simpa [sq] using short.product) (tensor s' 1 s'' 1) 0
  have later (κ : Key (D 0)) := indist_scan (X := fun j => Key (D j)) (fun i : Fin I => unif (Key (D (i + 1)))) (fun _ s _ => s) κ
    (fun _ z s => table s z) (fun i => sealed (D (i + 1)) 0) fun i z => hides _ i.2 _ (by simpa using short.change i i.2) z 0
  refine Indist.trans ?_ ((first.prod (.refl _)).mono le_rfl (add_zero ε).le)
  rw [unif_prod, Law.bind_bind, sealed, ← Law.bind_prod_left]
  refine Indist.bind _ fun κ => ?_
  have := (later κ).prod_right (table κ (tensor s' 1 s'' 1))
  rwa [← Law.bind_prod_right, ← unif_pi] at this

theorem le_codeLength (D : Shape) : D.M + D.n + D.m ≤ codeLength D := by
  have size : (enc D).size =
      (enc D.k).size + ((enc D.M).size + ((enc D.n).size + ((enc D.m).size + (enc (D.ℓ, D.τ)).size + 1) + 1) + 1) + 1 := rfl
  simp only [codeLength_eq_size, size, size_enc_nat]
  omega

/-- **If sparse LPN is hard in the dimension of every stage, then the gate hides its keys and a copy hides its bit.** Here `B` bounds
all the parameters, and `γ` bounds the correlation that the XOR lemma leaves after `M` blocks. -/
theorem sparseGate_hides : ∃ p, PolyBounded p ∧ ∀ {D : ℕ → Shape} {I S B : ℕ} {σ γ : ℝ}, 0 ≤ σ → B ≤ S → ShortMessages D I →
    (∀ i ≤ I, (D i).Valid ∧ (D i).EnoughVotes σ ∧ codeLength (D i) ≤ B ∧ (1 - 2 * ((1 - σ) / 5)) ^ (D i).M ≤ γ) →
    (∀ i ≤ I, HardToRecover (D i).k (D i).n (2 * (D i).m) (D i).η (p S) σ) →
      (sparseGate D I).Hides S ((I + 2) * (B * (γ + 1 / S)) + γ) := by
  obtain ⟨p, poly, tables⟩ := tables_hide
  obtain ⟨p₀, poly₀, circ⟩ := exists_size_combine
  refine ⟨fun S => p (S + p₀ S), poly.comp (by fun_prop), fun {D I S B σ γ} nonneg large short stages hard => ?_⟩
  have half : (1 : ℝ) / 2 ^ (D I).M ≤ γ :=
    one_div_pow (2 : ℝ) _ ▸ (pow_le_pow_left₀ (by norm_num) (by linarith) _).trans (stages I le_rfl).2.2.2
  have : 0 ≤ γ := le_trans (by positivity) half
  have hides (i) (le : i ≤ I) : (D i).Hides (S + p₀ S) (B * (γ + 1 / S)) := fun ι _ small z z' => by
    obtain ⟨valid, votes, bounded, xor⟩ := stages i le
    have := le_codeLength (D i)
    have := valid.three_le
    have := valid.wide
    refine (tables (D i) _ σ valid (by omega) (by omega) (by omega) nonneg votes (hard i le) ι small z z').mono le_rfl ?_
    exact mul_le_mul (Nat.cast_le.2 (by omega)) (add_le_add xor (one_div_natCast_le (by omega) (Nat.le_add_right _ _)))
      (add_nonneg (pow_nonneg (by linarith) _) (by positivity)) B.cast_nonneg
  have : 0 ≤ B * (γ + 1 / S) := by positivity
  have := mul_nonneg I.cast_nonneg this
  exact ⟨fun x x' => (copy_hides (hides I le_rfl) short.sender (circ _ S ((stages I le_rfl).2.2.1.trans large)) x x').mono le_rfl
      (by linarith), _, fun s' s'' =>
    (gateTables_hide (fun i le ι _ small z z' => (hides i le ι small z z').mono (Nat.le_add_right _ _) le_rfl) short s' s'').mono
      le_rfl (by linarith)⟩

end Homomorphic
