import ThreeXors.PublicKeys.Encryption.SchemesAndEncapsulations
import Foundations.Bridge.Queries
import Foundations.Notions.Cca
import Foundations.PolyTime.Bits.Renaming
import Foundations.PolyTime.Bridge.Regime
import Foundations.Machines

/-! # Schemes whose maps read one string

In the statements of the theorems, each map of a scheme reads and writes one string of bits. A family of schemes is put
into that form by bijections for its coins, keys, messages and ciphertexts (`onStrings`). Correctness carries over, and
so does security if the bijections for keys, messages and ciphertexts only permute bits. -/

open scoped Classical

noncomputable section

namespace Pke.Cca

open Unif Crypto Notions

section Strings
variable {Ω PK R M C : ℕ → Type} {μ c k r o : ℕ → ℕ}

/-- The result of decryption as one string: the bit that says whether it accepts, and then the message. -/
def answer {m : ℕ} (y : F2 × V m) : V (1 + m) := Fin.append (fun _ => y.1) y.2

theorem isProj_answer {m : ℕ} : IsProj (answer (m := m)) := by
  unfold answer
  fun_prop

theorem answer_zero {m : ℕ} : answer (m := m) 0 = 0 :=
  funext fun i => by induction i using Fin.addCases <;> simp [answer]

variable (E : ∀ t, System (Ω t) (PK t) (R t) (M t) (C t)) (eΩ : ∀ t, Ω t ≃ V (c t)) (eK : ∀ t, PK t ≃ V (k t))
  (eR : ∀ t, R t ≃ V (r t)) (eM : ∀ t, M t ≃ V (μ t)) (eC : ∀ t, C t ≃ V (o t))

/-- The same family of schemes, with the arguments of each map joined into one string. -/
@[reducible] def onStrings : StringEncryption μ where
  coins := c
  keyLen := k
  encCoins := r
  ctLen := o
  key t ρ := eK t ((E t).key ((eΩ t).symm ρ))
  enc t (z : V (k t + μ t + r t)) :=
    eC t ((E t).enc ((eK t).symm (left (left z))) ((eM t).symm (right (left z))) ((eR t).symm (right z)))
  dec t (z : V (c t + o t)) := answer (((E t).dec ((eΩ t).symm (left z)) ((eC t).symm (right z))).map id (eM t))

/-- Its ciphertexts are those of the original scheme, written as strings. -/
theorem onStrings_ct (t : ℕ) (m : V (μ t)) (ρ : V (c t)) (x : V (r t)) : (onStrings E eΩ eK eR eM eC).ct t m ρ x =
    eC t ((E t).enc ((E t).key ((eΩ t).symm ρ)) ((eM t).symm m) ((eR t).symm x)) := by
  simp only [StringEncryption.ct, left_append, right_append, Equiv.symm_apply_apply]

variable [∀ t, Finite (Ω t)] [∀ t, Nonempty (Ω t)]

/-- It has no more incorrect keys than the original scheme. -/
theorem onStrings_correct {t S : ℕ} (h : (E t).Correct (1 / S)) :
    prob (fun ρ => ∃ m x, (onStrings E eΩ eK eR eM eC).dec t
      (Fin.append ρ ((onStrings E eΩ eK eR eM eC).ct t m ρ x)) ≠ Fin.append (1 : V 1) m) ≤ 1 / S := by
  refine prob_le_iff.2 (le_trans ?_ h)
  rw [← law_bijective (eΩ t).symm.bijective, pr_law]
  refine Law.pr_mono _ fun ρ ⟨m, x, bad⟩ => ⟨(eM t).symm m, (eR t).symm x, fun good => bad ?_⟩
  simp only [onStrings_ct, left_append, right_append, Equiv.symm_apply_apply, good, Prod.map_apply,
    Equiv.apply_symm_apply]
  rfl

variable [∀ t, Finite (R t)] [∀ t, Nonempty (R t)] [∀ t, DecidableEq (C t)] [∀ t, AddCommGroup (M t)]

/-- Its game is the original game, for an adversary that translates to and from strings. -/
theorem onStrings_accept (t σ : ℕ) (zero : eM t 0 = 0)
    (A₁ : (V (o t) → V (1 + μ t)) → V (k t) → Fin 2 × Fin (μ t) ⊕ Fin σ → F2)
    (A₂ : (V (o t) → V (1 + μ t)) → (Fin σ ⊕ Fin (o t) → F2) → Unit → F2) (b : Fin 2) :
    ((onStrings E eΩ eK eR eM eC).accept t σ A₁ A₂ b : ℝ) = (E t).accept
      (fun O pk => (fun y => (fun b => (eM t).symm fun j => y (.inl (b, j)), fun j => y (.inr j)))
        (A₁ (fun q => answer ((O ((eC t).symm q)).map id (eM t))) (eK t pk)))
      (fun O p => A₂ (fun q => answer ((O ((eC t).symm q)).map id (eM t))) (Sum.elim p.1 (eC t p.2)) ()) b := by
  have one (b : Unit → F2) : b = 1 ↔ b () = 1 := ⟨fun e => congrFun e (), fun e => funext fun _ => e⟩
  have refused : answer ((0 : F2 × M t).map id (eM t)) = 0 := (congrArg (fun m => answer (0, m)) zero).trans answer_zero
  rw [StringEncryption.accept, prob_eq, System.accept,
    ← law_bijective ((eΩ t).symm.prodCongr (eR t).symm).bijective, pr_law]
  simp only [one, onStrings_ct, left_append, right_append, apply_ite fun y => answer (Prod.map id (eM t) y), refused,
    Equiv.symm_apply_eq]
  rfl

/-- It is as secure as the original scheme, since the translations need no gates. -/
theorem onStrings_secure [∀ t, Pke.Bits (PK t)] [∀ t, Pke.Bits (M t)] [∀ t, Pke.Bits (C t)] [∀ t, LinearBits (M t)]
    {t S : ℕ} (hK : IsRenaming (eK t)) (hM : IsRenaming (eM t)) (hC : IsRenaming (eC t)) (h : (E t).Secure S (1 / S))
    (σ A₁ A₂) (h₁ : HasOracleCircuit A₁ S) (h₂ : HasOracleCircuit A₂ S) :
    |(onStrings E eΩ eK eR eM eC).accept t σ A₁ A₂ 0 - (onStrings E eΩ eK eR eM eC).accept t σ A₁ A₂ 1| ≤ 1 / S := by
  have reply := isProj_answer.comp ((IsRenaming.refl F2).prodCongr hM).proj
  have output : IsProj fun y : Fin 2 × Fin (μ t) ⊕ Fin σ → F2 =>
      (fun b => (eM t).symm fun j => y (.inl (b, j)), fun j => y (.inr j)) :=
    (IsProj.pi fun _ => hM.proj_symm.comp (by fun_prop)).prodMk (by fun_prop)
  have input : IsProj fun p : V σ × C t => Sum.elim p.1 (eC t p.2) :=
    IsProj.id.fst.sumElim (hC.proj.comp IsProj.id.snd)
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rw [onStrings_accept _ _ _ _ _ _ _ _ hM.map_zero, onStrings_accept _ _ _ _ _ _ _ _ hM.map_zero]
  exact h _ _ _ ((queryCirc_of_hasOracleCircuit h₁).proj hC.proj_symm reply hK.proj output)
    ((queryCirc_of_hasOracleCircuit h₂).proj hC.proj_symm reply input (IsProj.apply ()))

end Strings

end Pke.Cca
