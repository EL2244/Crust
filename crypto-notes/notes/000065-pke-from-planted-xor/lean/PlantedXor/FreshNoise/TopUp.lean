import PlantedXor.FreshNoise.TopUp.SecretRank
import PlantedXor.FreshNoise.TopUp.Triple
import PlantedXor.Masking.Decomposable
import Shared.Complexity.PolyTime.Search.Echelon

/-!
# The errors of the inputs (Lemma 15.1)

Garbling turns any error at a gate into fresh noise, but it leaves the error of an input unchanged. So we must first give
that error the right law. Multiplied by uniform matrices on both sides, it becomes noise whose inner dimension is its
rank. We top this up to a fixed number with further noise. The amount of that noise is secret, and has to be masked too.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter

set_option synthInstance.maxSize 2048

variable {D : ℕ} {α : Type} [Setting D α]

/-- The conclusion of Lemma 15.1. One can draw a list `Γ` of `q ^ κ` families, a family `U` and a coefficient vector such
that (a) `U` looks uniform and independent of `Γ`, and (b) the error `U - Γ(key)`, seen alone, is noise of inner dimension
`q ^ e`. -/
def HasUniformError (α : Type) [Setting D α] (d l κ e : ℕ) : Prop :=
  ∃ (triple : ∀ a : α, Law ((Fin (q a ^ κ) → Family d l a) × Family d l a × Str (q a ^ κ)))
    (simulate : ∀ a : α, Law (Fin (q a ^ κ) → Family d l a)), PApprox code triple ∧ PApprox code simulate ∧
    ((fun a => (triple a).map fun x => (x.1, x.2.1)) ≈ₕ fun a => (simulate a).prod (unif (Family d l a))) ∧
    ∀ᶠ a in large α, ((triple a).map fun x j => x.2.1 j - ∑ k, x.2.2 k • x.1 k j) =
      (noise (q a ^ l) (q a ^ e)).iid (Fin (q a ^ d))

/-- A shorter list is extended by zeros. -/
theorem HasUniformError.of_sized {d l κ e : ℕ} {K : α → Type} [∀ a, Coded (K a)] [∀ a, Fintype (K a)] (hK : Sized K κ)
    (triple : ∀ a : α, Law ((K a → Family d l a) × Family d l a × (K a → F2)))
    (simulate : ∀ a : α, Law (K a → Family d l a))
    (hides : (fun a => (triple a).map fun x => (x.1, x.2.1)) ≈ₕ fun a => (simulate a).prod (unif (Family d l a)))
    (error : ∀ᶠ a in large α, ((triple a).map fun x j => x.2.1 j - ∑ k, x.2.2 k • x.1 k j) =
      (noise (q a ^ l) (q a ^ e)).iid (Fin (q a ^ d)))
    (htriple : PApprox code triple := by fast) (hsimulate : PApprox code simulate := by fast) :
    HasUniformError α d l κ e := by
  classical
  obtain ⟨φ, hφ, inj⟩ := hK.exists_injective
  have keys := hK.listed
  refine ⟨fun a => (triple a).map fun x =>
      (fun i j => ∑ k, if φ a k = i then x.1 k j else 0, x.2.1, fun i => ∑ k, if φ a k = i then x.2.2 k else 0),
    fun a => (simulate a).map fun Γ i j => ∑ k, if φ a k = i then Γ k j else 0, by fast, by fast, ?_, ?_⟩
  · exact Hybrid.use hides (fun a _ x => .pure (fun i j => ∑ k, if φ a k = i then x.1 k j else 0, x.2))
      (.of_forall fun _ _ => rfl) (.of_forall fun _ _ => rfl)
  filter_upwards [inj, error] with a inj error
  rw [← error, Law.map_map]
  refine Law.map_congr _ fun x => funext fun j => congrArg (x.2.1 j - ·) ?_
  simp only [Finset.smul_sum, smul_ite, smul_zero]
  rw [Finset.sum_comm]
  simp [inj.eq_iff]

namespace TopUp

/-- Frames that remove one digit keep a uniform family uniform. -/
theorem framed_alike (d l : ℕ) :
    (fun a : α => (unif (Fin (q a ^ d) → Frame (q a ^ l) (Fin (q a ^ (l + 1))))).bind fun O =>
      law fun U : Family d (l + 1) a => (O, fun j => (O j).1 * U j * (O j).2)) ≈ₕ
      fun a => (unif _).prod (unif (Family d l a)) := by
  refine Hybrid.statistical (N := fun a => q a ^ d * 4) (PTime.pbound (by fast))
    (.of_forall fun a _ => close_framed.mono ?_)
  have gap : q a ^ l + q a ≤ 1 + q a ^ (l + 1) := by nlinarith [q_pos a, pow_pos (q_pos a) l, pow_succ (q a) l]
  have small : (2 : ℝ) ^ q a ^ l / 2 ^ q a ^ (l + 1) ≤ 2 ^ 1 / 2 ^ q a := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ one_le_two gap
  grw [Fintype.card_fin, Fintype.card_fin, small]
  exact le_of_eq (by push_cast; ring)

@[ptime] theorem ptime_bothLists.{v} {β : Type v} {e : β → Tree} {K K' : β → Type} [∀ a, Coded (K a)] [∀ a, Fintype (K a)]
    [∀ a, Coded (K' a)] [∀ a, Fintype (K' a)] {m n n' : β → ℕ} {O : ∀ a, Fin (m a) → Frame (n a) (Fin (n' a))}
    {Γ : ∀ a, K a → Fin (m a) → Square (n' a)} {Δ : ∀ a, Fin (m a) → K' a → Square (n a)} (hK' : Listed e K')
    (hn : PTime e n) (hn' : PTime e n') (hO : PTime e O) (hΓ : PTime e Γ) (hΔ : PTime e Δ) :
    PTime e fun a => bothLists (O a) (Γ a) (Δ a) := by
  have members := hO.listed
  have keys := hΓ.listed
  unfold bothLists
  polytime

section
variable {d l : ℕ} {K K' : α → Type} [∀ a, Coded (K a)] [∀ a, Fintype (K a)] [∀ a, Coded (K' a)] [∀ a, Fintype (K' a)]
  {decompose : ∀ a, Unit → Family d (l + 1) a → Law ((K a → Family d (l + 1) a) × (K a → F2))}
  {topUp : ∀ a, (Fin (q a ^ d) → ℕ) → Law ((Fin (q a ^ d) → K' a → Square (q a ^ l)) × (K' a → F2))}
  {simulate₁ : ∀ a, Unit → Law (K a → Family d (l + 1) a)} {simulate₂ : ∀ a, Law (Fin (q a ^ d) → K' a → Square (q a ^ l))}

theorem papprox_triple (hK : Listed code K) (hK' : Listed code K') (hdecompose : Sampled₂ decompose)
    (htopUp : Sampled topUp) : PApprox code fun a => triple (decompose a ()) (topUp a) := by
  obtain ⟨ranks, eq, hranks⟩ :
      ∃ ranks : ∀ a, Family d (l + 1) a → (K a → Family d (l + 1) a) × (K a → F2) → Fin (q a ^ d) → ℕ,
      (∀ a U y, (fun j => (U j - ∑ k, y.2 k • y.1 k j).rank) = ranks a U y) ∧ Fast₂ ranks := ⟨_, fun _ _ _ => rfl, by fast⟩
  simp only [triple, eq]
  fast

/-- **The family of the triple looks uniform and independent of the generators.** We simulate the further noise, and then
the decomposition. After that the family is used only inside its frames. -/
theorem triple_hides (hK : Listed code K) (hK' : Listed code K') (hdecompose : Sampled₂ decompose)
    (hsimulate₁ : Sampled simulate₁) (hsimulate₂ : PApprox code simulate₂)
    (hides₁ : Hybrid (fun a (x : Unit × Family d (l + 1) a) => (decompose a x.1 x.2).map Prod.fst)
      fun a x => simulate₁ a x.1)
    (hides₂ : Hybrid (fun a r => (topUp a r).map Prod.fst) fun a _ => simulate₂ a) :
    (fun a => (triple (decompose a ()) (topUp a)).map fun x => (x.1, x.2.1)) ≈ₕ
      fun a => (simulatedLists (simulate₁ a ()) (simulate₂ a)).prod (unif (Family d l a)) := by
  have first := hides₂.reduce (X' := fun _ => Unit)
    (fun a _ => (unif (Fin (q a ^ d) → Frame (q a ^ l) (Fin (q a ^ (l + 1))))).bind fun O =>
      (unif (Family d (l + 1) a)).bind fun U => (decompose a () U).map fun y => ((O, U), y))
    (fun _ _ z j => (z.1.2 j - ∑ k, z.2.2 k • z.2.1 k j).rank)
    (fun _ _ z Δ => .pure (bothLists z.1.1 z.2.1 Δ, fun j => (z.1.1 j).1 * z.1.2 j * (z.1.1 j).2))
    (.of_forall fun _ _ => rfl) (.of_forall fun _ _ => rfl)
  have second := hides₁.reduce (X' := fun _ => Unit)
    (fun a _ => (unif (Fin (q a ^ d) → Frame (q a ^ l) (Fin (q a ^ (l + 1))))).prod (unif (Family d (l + 1) a)))
    (fun _ _ z => ((), z.2))
    (fun a _ z Γ => (simulate₂ a).map fun Δ => (bothLists z.1 Γ Δ, fun j => (z.1 j).1 * z.2 j * (z.1 j).2))
    (.of_forall fun _ _ => rfl) (.of_forall fun _ _ => rfl)
  refine (first.trans second).trans (Hybrid.use (framed_alike d l)
    (fun a _ z => (simulate₁ a ()).bind fun Γ => (simulate₂ a).map fun Δ => (bothLists z.1 Γ Δ, z.2))
    (.of_forall fun _ _ => rfl) (.of_forall fun a _ => ?_))
  beta_reduce
  rw [simulatedLists, Law.prod_bind, Law.prod, Law.bind_bind]
  exact Law.bind_congr _ fun O => Law.bind_comm ((simulate₁ a ()).bind fun Γ => (simulate₂ a).map fun Δ => bothLists O Γ Δ)
    (unif (Family d l a)) fun list U => .pure (list, U)

end

theorem sized_entry (Λ : ℕ) : Sized (fun a : α => Entry Λ a) 10 := by
  refine ⟨by fast, ((Sized.const (Fin Λ)).prod ((Sized.digits 4).prod (.digits 4))).card_le.mono fun a le => ?_⟩
  rw [Finite.card_option]
  exact le.trans_lt (Nat.pow_lt_pow_succ (two_le_q a))

end TopUp

open TopUp in
/-- **Lemma 15.1.** A decomposition can be given an error that is exactly noise, at the price of a few digits. -/
theorem top_up {d l κ e : ℕ} (h : AllDecomposable α d (l + 1) κ e) (spare : 2 * D * (d + 1) ≤ e)
    (admissible : d < longest α) : HasUniformError α d l (κ + 16) (e + 16) := by
  obtain ⟨L, E, decompose, simulate₁, hdecompose, hsimulate₁, low, hides₁⟩ := h
  obtain ⟨Λ, topUp, simulate₂, htopUp, hsimulate₂, hides₂, missing⟩ := secret_noise α d l e spare admissible
  have hK := (Sized.const_mul (α := α) L κ).mono (n := κ + 15) (by omega)
  have hK' := (sized_entry (α := α) Λ).mono (n := κ + 15) (by omega)
  refine .of_sized (hK.sum hK') _ _ (triple_hides hK.listed hK'.listed hdecompose hsimulate₁ hsimulate₂ hides₁ hides₂) ?_
    (papprox_triple hK.listed hK'.listed hdecompose htopUp)
  filter_upwards [low, missing, eventually_le_q E] with a low missing le
  exact triple_error (fun U y mem j => by grw [low () U y mem j, le, pow_succ']) (q_pow_le a (by omega)) missing

end PlantedXor
