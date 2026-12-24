import EquivalenceEncryption.Implementation.IsotropicVectors
import Shared.Algebra.QuadraticSpaces.Witt
import Shared.Cryptography.Approximate.Loops

/-! # Drawing a self-dual code

Start from the zero code and, `n / 2` times, add a uniform isotropic vector that is orthogonal to the code and outside it. This
process treats isometric codes alike. By Witt's theorem all self-dual codes are isometric, so the result is uniform. -/

noncomputable section
namespace EquivalenceEncryption
open Matrix Complexity Cryptography LinearCode QuadraticSpace

namespace CodeSampler
variable {p : OddPrime} {n j : ℕ} {H : Code p n}

/-- One step: add a uniform vector that extends the code. -/
def step (H : Code p n) : Law (Code p n) := ((unif _).cond (Extends H)).map (adjoin H)

/-- The code after `j` steps. -/
def grown (p : OddPrime) (n : ℕ) : ℕ → Law (Code p n)
  | 0 => .pure ⊥
  | j + 1 => (grown p n j).bind step

theorem incomplete_of_dim (orthogonal : H ≤ dual H) (small : 2 * dim H < n) : Incomplete H := by
  refine ⟨orthogonal, fun le => ?_⟩
  have := SelfDual.two_mul_dim (le_antisymm le orthogonal)
  omega

/-- Each step keeps the code self-orthogonal and adds one to its dimension. -/
theorem of_mem_grown (four : 4 ∣ n) (small : 2 * j ≤ n) (drawn : H ∈ (grown p n j).support) : H ≤ dual H ∧ dim H = j := by
  induction j generalizing H with
  | zero =>
    obtain rfl : H = ⊥ := by simpa [grown] using drawn
    exact ⟨bot_le, finrank_bot ..⟩
  | succ j ih =>
    obtain ⟨H, before, after⟩ := Law.mem_support_bind.1 drawn
    obtain ⟨v, hv, rfl⟩ := Law.mem_support_map.1 after
    obtain ⟨orthogonal, rfl⟩ := ih (by omega) before
    obtain ⟨-, mem, isotropic, outside⟩ :=
      (Law.mem_support_cond (pr_unif_pos ((incomplete_of_dim orthogonal (by omega)).exists_extends four))).1 hv
    exact ⟨Submodule.sup_span_le_ortho orthogonal mem isotropic, Submodule.finrank_sup_span_singleton outside⟩

theorem extends_smul (g : Orthogonal (𝔽 p) (Fin n → 𝔽 p)) (H : Code p n) (v : Fin n → 𝔽 p) :
    Extends (g • H) (g v) ↔ Extends H v := by
  have orthogonal : g • dual H = dual (g • H) := g.smul_ortho H
  have length : g v ⬝ᵥ g v = v ⬝ᵥ v := g.form_map v v
  rw [Extends, Extends, ← orthogonal, length, g.apply_mem_smul, g.apply_mem_smul]

/-- A step commutes with isometries. -/
theorem step_smul (g : Orthogonal (𝔽 p) (Fin n → 𝔽 p)) (H : Code p n) : step (g • H) = (step H).map (g • ·) := by
  have vectors : (unif _).cond (Extends (g • H)) = ((unif _).cond (Extends H)).map g := by
    conv_lhs => rw [← law_bijective g.bijective, law, Law.cond_map]
    simp only [extends_smul]
  rw [step, step, vectors, Law.map_map, Law.map_map]
  exact Law.map_congr _ fun v => by rw [adjoin, adjoin, g.smul_sup, g.smul_span_singleton]

/-- So the whole process is invariant under isometries. -/
theorem map_smul_grown (g : Orthogonal (𝔽 p) (Fin n → 𝔽 p)) (j : ℕ) : (grown p n j).map (g • ·) = grown p n j := by
  induction j with
  | zero => rw [grown, Law.map_pure, g.smul_bot]
  | succ j ih =>
    conv_rhs => rw [grown, ← ih, Law.map_bind]
    rw [grown, Law.bind_map]
    exact Law.bind_congr _ fun H => (step_smul g H).symm

/-- After `n / 2` steps, the code is a uniform self-dual code. -/
theorem grown_half (p : OddPrime) (four : 4 ∣ n) : grown p n (n / 2) = uniformSelfDual p n := by
  refine eq_unif_cond (fun C drawn => ?_) fun C D hC hD => ?_
  · obtain ⟨orthogonal, half⟩ := of_mem_grown four (by omega) drawn
    exact Submodule.selfDual_of_finrank orthogonal (by rw [Module.finrank_fin_fun]; exact (congrArg _ half).trans (by omega))
  · obtain ⟨g, rfl⟩ := exists_smul_eq (X := C) (Y := D) hC.ge hD.ge
      (Nat.eq_of_mul_eq_mul_left two_pos (hC.two_mul_dim.trans hD.two_mul_dim.symm))
    rw [← Law.mass_map_of_injective _ (MulAction.injective g) C, map_smul_grown]

end CodeSampler

universe u
variable {α : Type u} {e : α → Tree} {p : α → OddPrime} {n : α → ℕ}

theorem ptime_zeroCode (hp : PTime e p) (hn : PTime e n) : PTime e fun a => (⊥ : Code (p a) (n a)) :=
  (ptime_ofGenerator (A := fun a => (0 : Table (p a) (n a))) hp hn (by polytime)).congr fun _ =>
    (Submodule.span_eq_bot.2 (Set.forall_mem_range.2 fun _ => rfl)).symm

open CodeSampler in
/-- **A uniform self-dual code can be drawn in time polynomial in `n` and `log p`.** -/
theorem papprox_uniformSelfDual (hp : PTime e p) (hn : PTime e n) (four : ∀ a, 4 ∣ n a) :
    PApprox e fun a => uniformSelfDual (p a) (n a) := by
  obtain ⟨vector, fast, uniform⟩ := exists_papprox_extends (e := ext e fun a => Code (p a) (n a)) (H := fun x => x.2)
    hp.weaken hn.weaken .var fun x => four x.1
  have fastStep : PApprox (ext e fun a => Code (p a) (n a)) fun x => (vector x).map (adjoin x.2) := fast.map (by polytime)
  refine (PApprox.randomSteps (n := n) (k := fun a => n a / 2) (x := fun _ => ⊥)
    (f := fun a _ H => (vector ⟨a, H⟩).map (adjoin H)) (bounded_code hp hn) hn
    (fastStep.pull (fun x : Σ a, Fin (n a) × Code (p a) (n a) => ⟨x.1, x.2.2⟩) (ptree_ext.node PTime.var.snd))
    (ptime_zeroCode hp hn) (by polytime)).congr fun a => ?_
  suffices same : ∀ j, 2 * j ≤ n a →
      grown (p a) (n a) j = randomSteps (fun (_ : Fin (n a)) H => (vector ⟨a, H⟩).map (adjoin H)) ⊥ j by
    rw [← grown_half _ (four a), same _ (by omega)]
  intro j small
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [randomSteps, dite_eq_left (by omega), ← ih (by omega), grown]
    refine Law.bind_congr_support _ fun H drawn => ?_
    obtain ⟨orthogonal, rfl⟩ := of_mem_grown (four a) (by omega) drawn
    have incomplete : Incomplete H := incomplete_of_dim orthogonal (by omega)
    rw [uniform ⟨a, H⟩ incomplete, step]

end EquivalenceEncryption
