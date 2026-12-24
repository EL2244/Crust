import EitherKEM.Hashing.Hiding
/-!
# What one component contributes to a game

Once the hash function and the secrets of a component are drawn, a game needs only its public key, its secret ζ, its
challenges with their keys, and its decapsulation function. We call these a *run* of the component.
-/
noncomputable section
namespace EitherKEM
open Classical ShannonKEM.KEM
open ShannonKEM (Bits)
variable {P : Params} {Coins PK CT α κ Ω Q A : Type} {J : ℕ} {u : Usage}

namespace Combiner

/-- What an attacker on one component is given. -/
structure View (P : Params) (PK CT : Type) (J : ℕ) where
  pk : Bits PK
  ζ : Seed
  ct : Fin J → Bits CT
  key : Fin J → Key P

/-- The same, with the function that returns the validity bit and the key of any ciphertext. -/
structure Run (P : Params) (PK CT : Type) (J : ℕ) extends View P PK CT J where
  decaps : Bits CT → Bits Unit × Key P

/-- No challenge fails to decrypt. -/
def Run.Correct (a : Run P PK CT J) : Prop := ∀ c, a.decaps (a.ct c) = (1, a.key c)

/-- The seed of a component, and the coins of its challenges. -/
abbrev Secrets (Coins : Type) (J : ℕ) : Type := MasterSeed × (Fin J → Coins)

end Combiner

namespace Component
open Combiner
variable (K : Component P Coins PK CT)

/-- The run for the secrets `ω`, unless key generation fails. -/
def run (ω : Secrets Coins J) (H : P.Hash) : Option (Run P PK CT J) :=
  (K.keyPair H ω.1).map fun pk =>
    { pk, ζ := K.ζ H ω.1, ct := fun c => (K.encaps H pk (ω.2 c)).1, key := fun c => (K.encaps H pk (ω.2 c)).2
      decaps := K.decaps H ω.1 }

/-- The mean of `g` over the hash function. As in the games, it counts as 0 if key generation fails. -/
def average (ω : Secrets Coins J) (g : P.Hash → Run P PK CT J → ℝ) : ℝ :=
  (unif P.Hash).ex fun H => (K.run ω H).elim 0 (g H)

/-- The component reads only these domains of the hash function. -/
def Uses (domains : List ℕ) : Prop :=
  ∀ {α κ : Type} {J : ℕ} (R : Region P α κ), R.domain ∉ domains →
    ∀ (ω : Secrets Coins J) H F, K.run ω (R.write H F) = K.run ω H

/-- A union bound over the challenges. -/
theorem pr_not_correct {δ : ℝ} (rarely : ∀ σ x, (unif P.Hash).pr (¬ K.Agrees · σ x) ≤ δ) (ω : Secrets Coins J) :
    (unif P.Hash).pr (fun H => ∃ a, K.run ω H = some a ∧ ¬ a.Correct) ≤ J * δ := by
  have union := (unif P.Hash).pr_exists_le_card_mul_const fun c => rarely ω.1 (ω.2 c)
  rw [Fintype.card_fin] at union
  refine le_trans (Law.pr_mono _ ?_) union
  rintro H ⟨a, run, fails⟩
  obtain ⟨pk, generated, rfl⟩ := Option.map_eq_some_iff.1 run
  obtain ⟨c, wrong⟩ := not_forall.1 fails
  refine ⟨c, fun ⟨pk', generated', right⟩ => ?_⟩
  obtain rfl := Option.some.inj (generated.symm.trans generated')
  exact wrong right

end Component

/-! ## Games that output 0 if key generation fails -/

namespace Combiner
variable (o : Option α)

theorem elim_ex (μ : Law Ω) (g : α → Ω → ℝ) : o.elim 0 (fun a => μ.ex (g a)) = μ.ex fun ω => o.elim 0 (g · ω) := by
  cases o
  exacts [(μ.ex_const 0).symm, rfl]

theorem elim_mem_Icc {g : α → ℝ} (h : ∀ a, g a ∈ Set.Icc 0 1) : o.elim 0 g ∈ Set.Icc 0 1 := by
  cases o
  exacts [⟨le_rfl, zero_le_one⟩, h _]

theorem observer_elim {f : α → P.Hash → (Q → A) → ℝ} (h : ∀ a, Observer u (f a)) :
    Observer u fun H D => o.elim 0 (f · H D) := by
  cases o with
  | some a => exact h a
  | none =>
    exact ⟨fun _ _ => ⟨le_rfl, zero_le_one⟩, fun μ _ _ _ _ _ rare _ => by
      simpa using u.notices_nonneg ((μ.pr_nonneg _).trans (rare 0))⟩

theorem probes_elim {g : α → (Q → Bits κ) → ℝ} (h : ∀ a, Probes u (g a)) : Probes u fun F => o.elim 0 (g · F) := by
  cases o with
  | some a => exact h a
  | none => exact ⟨fun _ => ⟨le_rfl, zero_le_one⟩, fun _ _ _ _ nonneg _ => by simpa using u.notices_nonneg nonneg⟩

end Combiner
end EitherKEM
