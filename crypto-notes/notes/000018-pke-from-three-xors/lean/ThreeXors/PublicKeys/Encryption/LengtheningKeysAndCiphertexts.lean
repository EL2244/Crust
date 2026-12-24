import ThreeXors.PublicKeys.Encryption.SchemesAndEncapsulations
import Foundations.Prob.Wrapped

/-! # Padding a scheme

This is a form of Lemma 29.2(a). The scheme `System.pad` has longer coins, public keys and ciphertexts, and its
decryption rejects every string that is not a padded ciphertext. This preserves correctness (`Correct.pad`) and, with a
loss in the size of the adversary, security against chosen ciphertexts (`Secure.pad`). -/

open scoped Classical

noncomputable section

namespace Pke.Cca.System

variable {Ω PK R M C Ω' PK' R' C' : Type} [Zero M] [DecidableEq C']

/-- The padded scheme. It cuts its coins to the original length and pads its keys and ciphertexts. Decryption rejects
wrong padding, since otherwise the adversary could ask for the challenge with other padding. -/
def pad (E : System Ω PK R M C) (cutΩ : Ω' → Ω) (padK : PK → PK') (cutK : PK' → PK) (cutR : R' → R) (padC : C → C')
    (cutC : C' → C) : System Ω' PK' R' M C' where
  key ω := padK (E.key (cutΩ ω))
  enc pk m r := padC (E.enc (cutK pk) m (cutR r))
  dec ω c := if padC (cutC c) = c then E.dec (cutΩ ω) (cutC c) else 0

variable {E : System Ω PK R M C} {cutΩ : Ω' → Ω} {padK : PK → PK'} {cutK : PK' → PK} {cutR : R' → R} {padC : C → C'}
  {cutC : C' → C} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] (hΩ : law cutΩ = unif Ω)
  (hK : ∀ pk, cutK (padK pk) = pk) (hC : ∀ c, cutC (padC c) = c)
include hΩ hK hC

/-- Padding does not add incorrect keys. -/
theorem Correct.pad {δ : ℝ} (h : E.Correct δ) : (E.pad cutΩ padK cutK cutR padC cutC).Correct δ := by
  refine le_trans ?_ h
  rw [← hΩ, pr_law]
  exact Law.pr_mono _ fun ω ⟨m, r, bad⟩ => ⟨m, cutR r, by simpa [System.pad, hK, hC] using bad⟩

variable [Finite R] [Nonempty R] [Finite R'] [Nonempty R'] [DecidableEq C] (hR : law cutR = unif R)
include hR

/-- The game of the padded scheme is the original game, for an adversary that checks the padding of its own queries. -/
private theorem accept_pad {σ : Type} (A₁ : (C' → F2 × M) → PK' → (Fin 2 → M) × σ)
    (A₂ : (C' → F2 × M) → σ × C' → F2) (b : Fin 2) :
    (E.pad cutΩ padK cutK cutR padC cutC).accept A₁ A₂ b =
      E.accept (fun O pk => A₁ (fun q => if padC (cutC q) = q then O (cutC q) else 0) (padK pk))
        (fun O p => A₂ (fun q => if padC (cutC q) = q then O (cutC q) else 0) (p.1, padC p.2)) b := by
  -- A query with the right padding is the padded challenge exactly when its prefix is the challenge.
  have refuse (D : C → F2 × M) (c : C) (q : C') :
      (if padC (cutC q) = q then if cutC q = c then 0 else D (cutC q) else 0) =
        if q = padC c then 0 else if padC (cutC q) = q then D (cutC q) else 0 := by
    by_cases h : q = padC c
    · simp [h, hC]
    · by_cases h' : padC (cutC q) = q
      · have : cutC q ≠ c := fun e => h (by rw [← e, h'])
        simp [h, h', this]
      · simp [h, h']
  rw [accept, accept, ← law_pair_unif hΩ fun _ => hR, pr_law]
  simp only [System.pad, hK, refuse]

/-- Padding preserves security. Checking each query costs a factor that is linear in the length of a ciphertext. -/
theorem Secure.pad [Bits PK] [Bits M] [Bits C] [Bits PK'] [Bits C'] [Faithful C'] [Nonempty C] {s s' : ℕ} {ε : ℝ}
    (h : E.Secure s ε) (projK : IsProj padK) (projC : IsProj padC) (projC' : IsProj cutC)
    (le : s' * (2 * len C' + len M + 2) ≤ s) : (E.pad cutΩ padK cutK cutR padC cutC).Secure s' ε := by
  intro σ _ A₁ A₂ h₁ h₂
  -- After each query, a circuit tests the padding and keeps the answer only if the test succeeds.
  have test : HasCirc (fun p : (F2 × M) × C' => if padC (cutC p.2) = p.2 then (1 : F2) else 0) (0 + 0 + 2 * len C') :=
    .eqTest (IsProj.hasCirc (by fun_prop)) (IsProj.hasCirc (by fun_prop))
  have select : HasCirc (fun p : ((F2 × M) × C') × F2 => if p.2 = 1 then p.1.1 else 0) (len (F2 × M) * 1) :=
    .of_bits fun j => (IsProj.op (fun y z => if y = 1 then z else bit j (0 : F2 × M)) IsProj.id.snd
      (IsProj.id.fst.fst.bit j)).congr fun p => apply_ite (bit j) ..
  have reply : HasCirc (fun p : (F2 × M) × C' => if padC (cutC p.2) = p.2 then p.1 else 0) (2 * len C' + len M + 1) :=
    ((test.share select).congr fun p => by simp).mono (by simp only [len_prod, len_F2]; omega)
  rw [accept_pad hΩ hK hC hR, accept_pad hΩ hK hC hR]
  exact h σ _ _ ((h₁.proj .id .id projK .id).wrap projC' reply le)
    ((h₂.proj .id .id (IsProj.id.fst.prodMk (projC.comp IsProj.id.snd)) .id).wrap projC' reply le)

end Pke.Cca.System
