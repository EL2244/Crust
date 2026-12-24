import CipherToDecoding.Rates.Equations
import CipherToDecoding.Reduction.Steps

/-!
# Exact and noisy equations

The two statements between which Section 14 goes back and forth. The paper's `Noisy` has independent noise of an unknown
rate. Here only the *number* of wrong equations is bounded, which is all that is used and survives conditioning.
-/

noncomputable section
namespace CipherToDecoding.Rates
open Complexity Filter Function Matrix
open Fintype (card)

/-- Exact equations stay hard under an injective affine map of the secret. -/
theorem hard_syndrome_map {R C C' : ℕ → Type} [∀ s, Fintype (R s)] [∀ s, Fintype (C s)] [∀ s, Fintype (C' s)] [Few R]
    [Few C] [Few C'] {μ : ∀ s, Law (C s → F2)} (h : Hard fun s => syndrome (R s) (μ s))
    (G : ∀ s, (C s → F2) →+ C' s → F2) (e₀ : ∀ s, C' s → F2) (inj : ∀ᶠ s in atTop, Injective (G s)) :
    Hard fun s => syndrome (R s) ((μ s).map fun e => G s e + e₀ s) := by
  refine (hard_transport (μ := fun s => (μ s).map fun e => (e, (0 : R s → F2))) (h.congr fun s => ?_) G (fun _ => .id _)
    e₀ 0 inj (.of_forall fun _ => surjective_id)).congr fun s => ?_
  all_goals simp [noisy, syndrome, Law.map_bind]

/-- A set of possible secrets at each scale. -/
structure Shape where
  Col : ℕ → Type
  [fintype : ∀ s, Fintype (Col s)]
  [few : Few Col]
  ok : ∀ s, (Col s → F2) → Prop

attribute [instance] Shape.fintype Shape.few

namespace Shape
variable (S : Shape)

/-- The secrets have weight at most `λ ^ w`. -/
def Weight (w : ℕ) : Prop := ∀ᶠ s in atTop, ∀ e, S.ok s e → hammingNorm e ≤ 2 ^ (w * s)

/-- Some random secret of this shape is hard to find from `λ ^ r` uniform parity checks. -/
def Exact (r : ℕ) : Prop :=
  ∀ (R : ℕ → Type) [∀ s, Fintype (R s)] [Few R], (UpTo r fun s => card (R s)) → ∃ μ : ∀ s, Law (S.Col s → F2),
    (∀ᶠ s in atTop, ∀ e ∈ (μ s).support, S.ok s e) ∧ Hard fun s => syndrome (R s) (μ s)

/-- Some random secret of this shape is hard to find from any feasible number of uniform equations, of which at most a
fraction `λ ^ (-n)` are wrong. -/
def Noisy (n : ℕ) : Prop :=
  ∀ (Q : ℕ → Type) [∀ s, Fintype (Q s)] [Few Q], ∃ μ : ∀ s, Law ((S.Col s → F2) × (Q s → F2)),
    (∀ᶠ s in atTop, ∀ p ∈ (μ s).support, S.ok s p.1 ∧ 2 ^ (n * s) * hammingNorm p.2 ≤ card (Q s)) ∧
      Hard fun s => noisy (μ s)

/-- Every secret of `T` consists of a secret of `S` and at most `λ ^ c` added coordinates. -/
def ExtendsTo (T : Shape) (c : ℕ) : Prop :=
  ∃ old : ∀ s, S.Col s ↪ T.Col s,
    (∀ s e, T.ok s e → S.ok s (e ∘ old s)) ∧ UpTo c fun s => card (T.Col s) - card (S.Col s)

/-- After `λ ^ c` coordinates are added, the weight is at most `λ ^ v` and the noise rate `λ ^ (v - c)` is hard. -/
def Reaches (c v : ℕ) : Prop := ∃ T : Shape, S.ExtendsTo T c ∧ T.Weight v ∧ T.Noisy (c - v)

variable {S} {T U : Shape} {c c' n n' v v' : ℕ}

theorem Weight.weaken (h : S.Weight v) (le : v ≤ v') : S.Weight v' :=
  Eventually.mono h fun s h e he => (h e he).trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right s le))

theorem Noisy.weaken (h : S.Noisy n) (le : n' ≤ n) : S.Noisy n' := fun Q _ _ =>
  (h Q).imp fun _ h => ⟨h.1.mono fun s h p hp => ⟨(h p hp).1, le_trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right s le))) (h p hp).2⟩, h.2⟩

theorem ExtendsTo.refl : S.ExtendsTo S c := ⟨fun _ => .refl _, fun _ _ h => h, .of_forall fun _ => by simp⟩

theorem ExtendsTo.weaken (h : S.ExtendsTo T c) (le : c ≤ c') : S.ExtendsTo T c' :=
  h.imp fun _ h => ⟨h.1, h.2.weaken le⟩

theorem ExtendsTo.trans (h : S.ExtendsTo T c) (h' : T.ExtendsTo U c') : S.ExtendsTo U (max c c' + 1) :=
  let ⟨f, hf, few⟩ := h
  let ⟨g, hg, few'⟩ := h'
  ⟨fun s => (f s).trans (g s), fun s e he => hf s _ (hg s e he), (few.add few').of_le fun s => by omega⟩

theorem Reaches.weaken (h : S.Reaches c v) (hc : c ≤ c') (hv : v ≤ v') (rate : c' - v' ≤ c - v) : S.Reaches c' v' :=
  h.imp fun _ h => ⟨h.1.weaken hc, h.2.1.weaken hv, h.2.2.weaken rate⟩

end Shape

/-- **Corollary 13.3, rescaled.** For one constant `d` and every `r`, a secret of length `λ ^ (d (r + 1))` and weight
`λ` is hard to find from `λ ^ r` checks. This is the given problem at the scale `(r + 1) s`. -/
theorem exists_exact (few : FewChecks) :
    ∃ d, ∀ r, ∃ S : Shape, (UpTo (d * (r + 1)) fun s => card (S.Col s)) ∧ S.Weight 1 ∧ S.Exact r := by
  obtain ⟨d, length⟩ := Few.card few.Col
  refine ⟨d, fun r => ?_⟩
  have grows : Tendsto ((r + 1) * ·) atTop atTop := tendsto_id.const_mul_atTop' r.succ_pos
  have length : UpTo (d * (r + 1)) fun s => card (few.Col ((r + 1) * s)) :=
    (grows.eventually length).mono fun s h => by rwa [mul_assoc]
  have : Few fun s => few.Col ((r + 1) * s) :=
    have (s : ℕ) := few.few.nonempty ((r + 1) * s)
    .of_card length.feasible
  refine ⟨{ Col := fun s => few.Col ((r + 1) * s), ok := fun s e => hammingNorm e ≤ few.weight ((r + 1) * s) }, length,
    ?_, fun R _ _ rows => ⟨fun s => few.error ((r + 1) * s), grows.eventually few.sparse, ?_⟩⟩
  · refine (grows.eventually (few.small_weight.pow (r + 1)).le_two_pow).mono fun s h e he => le_trans he ?_
    rw [one_mul]
    exact (Nat.pow_le_pow_iff_left r.succ_ne_zero).1 (h.trans_eq (pow_mul' 2 _ _))
  · obtain ⟨f, inj⟩ := exists_injective (A := R) (B := fun s => Fin (2 ^ ((r + 1) * s)))
      (by simpa only [Fintype.card_fin, UpTo] using rows.weaken r.le_succ)
    refine (hard_transport (μ := fun s => (few.error ((r + 1) * s)).map fun e =>
      (e, (0 : Fin (2 ^ ((r + 1) * s)) → F2))) ((hard_rescale few.hard r.succ_pos).congr fun s => ?_) (fun _ => .id _)
      (fun s => .mk' (· ∘ f s) fun _ _ => rfl) 0 0 (.of_forall fun _ => injective_id)
      (inj.mono fun _ inj => inj.surjective_comp_right)).congr fun s => ?_
    all_goals simp [noisy, syndrome, Law.map_bind]

end CipherToDecoding.Rates
