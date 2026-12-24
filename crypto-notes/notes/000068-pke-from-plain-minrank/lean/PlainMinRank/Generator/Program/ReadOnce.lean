import PlainMinRank.Generator.Program.Operators

/-!
# The merged operator is computed by a read-once program (Steps 4 and 5 of Lemma 23.5)

The program reads the operators of the run, one after another, and each of its matrices is an affine function of the operator that
it reads. Programs are described from the end backwards, by a row vector for each layer.
-/

noncomputable section
namespace PlainMinRank.Program
open Complexity Matrix

section
variable {A S ι : Type} [AddCommGroup A] [Fintype S] [Fintype ι] {n n' : ℕ}

/-- The row vector `f O` is a fixed one times a matrix for each of `O (n - 1), …, O 0`. -/
def Layers : ℕ → ((ℕ → A) → S → F2) → Prop
  | 0, f => ∃ finish, ∀ O, f O = finish
  | n + 1, f => ∃ g, ∃ Ψ : A → Matrix S S F2, Affine Ψ ∧ Layers n g ∧ ∀ O, f O = g (fun s => O (s + 1)) ᵥ* Ψ (O 0)

namespace Layers
variable {f g : (ℕ → A) → S → F2}

/-- One program after another, on the same states. -/
theorem append (hf : Layers n f) (hg : Layers n' g) (c : S → F2) :
    Layers (n' + n) fun O => (g (fun s => O (s + n)) ⬝ᵥ c) • f O := by
  induction n generalizing f with
  | zero =>
    obtain ⟨finish, hf⟩ := hf
    cases n' with
    | zero => exact hg.elim fun last hg => ⟨(last ⬝ᵥ c) • finish, by simp [hf, hg]⟩
    | succ n' =>
      obtain ⟨g', Ψ, hΨ, rest, hg⟩ := hg
      refine ⟨g', fun a => Ψ a * vecMulVec c finish, by affine, rest, fun O => ?_⟩
      simp only [hf, add_zero, ← vecMul_vecMul, ← hg, vecMul_vecMulVec]
  | succ n ih =>
    obtain ⟨f', Ψ, hΨ, rest, hf⟩ := hf
    exact ⟨_, Ψ, hΨ, ih rest, fun O => by simp only [hf, smul_vecMul]; rfl⟩

/-- Programs side by side, each on its own copy of the states. -/
theorem parallel {f : ι → (ℕ → A) → S → F2} (h : ∀ i, Layers n (f i)) : Layers n fun O (a : ι × S) => f a.1 O a.2 := by
  classical
  induction n generalizing f with
  | zero =>
    choose finish h using h
    exact ⟨fun a => finish a.1 a.2, by simp [h]⟩
  | succ n ih =>
    choose g Ψ hΨ rest h using h
    refine ⟨_, fun x => .of fun a b => if a.1 = b.1 then Ψ b.1 x a.2 b.2 else 0, by affine, ih rest, fun O => funext fun a => ?_⟩
    simp [h, vecMul, dotProduct, Fintype.sum_prod_type_right]

/-- The matrices of all layers, and the row vectors between them. -/
theorem unroll (h : Layers n f) : ∃ (Ψ : ℕ → A → Matrix S S F2) (finish : S → F2), (∀ s, Affine (Ψ s)) ∧
    ∀ O, ∃ v : ℕ → S → F2, v 0 = f O ∧ v n = finish ∧ ∀ s < n, v s = v (s + 1) ᵥ* Ψ s (O s) := by
  induction n generalizing f with
  | zero => exact h.elim fun finish h => ⟨0, finish, fun _ => .const 0, fun O => ⟨fun _ => finish, (h O).symm, rfl, by simp⟩⟩
  | succ n ih =>
    obtain ⟨g, Ψ₀, hΨ₀, rest, h⟩ := h
    obtain ⟨Ψ, finish, hΨ, ih⟩ := ih rest
    refine ⟨fun s => Nat.casesOn s Ψ₀ Ψ, finish, fun s => Nat.casesOn s hΨ₀ hΨ, fun O => ?_⟩
    obtain ⟨v, first, last, step⟩ := ih fun s => O (s + 1)
    refine ⟨fun s => Nat.casesOn s (f O) v, rfl, last, fun s hs => ?_⟩
    cases s
    exacts [(h O).trans (congrArg (· ᵥ* _) first.symm), step _ (by omega)]

end Layers

/-- A read-once program of length `n` with the states `S` computes `f` on all valid inputs. -/
def Computes (S : Type) [Fintype S] (valid : Set A) (n : ℕ) (f : (ℕ → A) → F2) : Prop :=
  ∃ g, ∃ start : S → F2, Layers n g ∧ ∀ O, (∀ s, O s ∈ valid) → f O = g O ⬝ᵥ start

namespace Computes
variable {valid : Set A} {f g : (ℕ → A) → F2}

theorem letter [Nonempty S] {ℓ : A → F2} (h : Affine ℓ) : Computes S valid 1 fun O => ℓ (O 0) := by
  classical
  obtain ⟨a⟩ := ‹Nonempty S›
  exact ⟨_, Pi.single a 1, ⟨fun _ => Pi.single a 1, fun x => .of fun _ _ => ℓ x, by affine, ⟨_, fun _ => rfl⟩, fun _ => rfl⟩,
    by simp [vecMul]⟩

/-- A product of functions of consecutive parts of the input needs no new states. -/
theorem mul (hf : Computes S valid n f) (hg : Computes S valid n' g) :
    Computes S valid (n' + n) fun O => f O * g fun s => O (s + n) := by
  obtain ⟨f', start, hf', hf⟩ := hf
  obtain ⟨g', c, hg', hg⟩ := hg
  exact ⟨_, start, hf'.append hg' c, fun O h => by simp [hf O h, hg _ fun s => h (s + n), mul_comm]⟩

theorem one [Nonempty S] (n : ℕ) : Computes S valid n fun _ => 1 := by
  classical
  induction n with
  | zero => exact ‹Nonempty S›.elim fun a => ⟨fun _ => Pi.single a 1, Pi.single a 1, ⟨_, fun _ => rfl⟩, by simp⟩
  | succ n ih => simpa using (letter (.const 1)).mul ih

/-- A sum needs a copy of the states for each term. -/
theorem sum {F : ι → (ℕ → A) → F2} (h : ∀ i, Computes S valid n (F i)) (eq : ∀ O, (∀ s, O s ∈ valid) → f O = ∑ i, F i O) :
    Computes (ι × S) valid n f := by
  choose g start layers h using h
  exact ⟨_, fun a => start a.1 a.2, .parallel layers, fun O hO => by simp [eq O hO, h _ O hO, dotProduct, Fintype.sum_prod_type]⟩

end Computes
end

variable {Z P R : Type} [Fintype Z] [DecidableEq Z] [Fintype P] [DecidableEq P] [Fintype R] {𝒜 : Subalgebra F2 (Matrix P P F2)}

/-- A read-once program for the coordinates of the merged operator of a run of order `k`, and for the constant 1. -/
structure MergeProgram (𝒜 : Subalgebra F2 (Matrix P P F2)) (Z R S : Type) [Fintype Z] [DecidableEq Z] [Fintype R] [Fintype S]
    (k : ℕ) where
  basis : R → Operator Z P
  layer : ℕ → Operator Z P → Matrix S S F2
  start : Option R → S → F2
  finish : S → F2
  state : (ℕ → Operator Z P) → ℕ → S → F2
  affine_layer (s : ℕ) : Affine (layer s)
  last (O) : state O (steps k) = finish
  step (O) : ∀ s < steps k, state O s = state O (s + 1) ᵥ* layer s (O s)
  value (O) : (∀ s e e', O s e e' ∈ 𝒜) →
    state O 0 ⬝ᵥ start none = 1 ∧ codeword basis (fun r => state O 0 ⬝ᵥ start (some r)) = merged k O

/-- Each merge guesses one coordinate of each of its two operators, so the width grows by a factor `|R|²` with each order. -/
theorem exists_mergeProgram_of_coordinates [Nonempty R] (basis : R → Operator Z P) (φ : Operator Z P →+ R → F2)
    (eq : ∀ V : Operator Z P, (∀ e e', V e e' ∈ 𝒜) → codeword basis (φ V) = V) (k : ℕ) :
    ∃ (S : Type) (_ : Fintype S), Fintype.card S = (Fintype.card R + 1) * (Fintype.card R ^ 2) ^ k ∧
      Nonempty (MergeProgram 𝒜 Z R S k) := by
  let valid := {V : Operator Z P | ∀ e e', V e e' ∈ 𝒜}
  have coordinates : ∃ (S : Type) (_ : Fintype S) (_ : Nonempty S), Fintype.card S = (Fintype.card R ^ 2) ^ k ∧
      ∀ r, Computes S valid (steps k) fun O => φ (merged k O) r := by
    induction k with
    | zero => exact ⟨Unit, inferInstance, inferInstance, rfl, fun r =>
        ⟨fun _ _ => 1, fun _ => φ (merged 0 0) r, ⟨_, fun _ => rfl⟩, by simp [merged, dotProduct]⟩⟩
    | succ k ih =>
      obtain ⟨S, _, _, card, ih⟩ := ih
      refine ⟨(R × R) × S, inferInstance, inferInstance, by simp only [Fintype.card_prod, card]; ring, fun r => ?_⟩
      rw [show steps (k + 1) = 1 + steps k + steps k by rw [steps]; omega]
      refine .sum (fun c : R × R => (ih c.1).mul ((ih c.2).mul
        (.letter (ℓ := fun V => φ (act (basis c.1) (act (basis c.2) V)) r) (by affine)))) fun O hO => ?_
      conv_lhs => rw [merged, ← eq _ (merged_mem k fun s _ => hO s), ← eq _ (merged_mem k fun s _ => hO (s + steps k))]
      simp only [codeword, map_sum, ZMod.map_smul, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Fintype.sum_prod_type_right, zero_add, mul_left_comm]
  obtain ⟨S, _, _, card, coordinates⟩ := coordinates
  have all (r : Option R) : Computes S valid (steps k) fun O => r.elim 1 (φ (merged k O)) := by
    cases r
    exacts [.one _, coordinates _]
  choose g start layers value using all
  obtain ⟨Ψ, finish, hΨ, run⟩ := (Layers.parallel layers).unroll
  choose v first last step using run
  classical
  refine ⟨Option R × S, inferInstance, by simp [card],
    ⟨basis, Ψ, fun r a => if a.1 = r then start r a.2 else 0, finish, v, hΨ, last, step, fun O hO => ?_⟩⟩
  have (r : _) : (v O 0 ⬝ᵥ fun a => if a.1 = r then start r a.2 else 0) = r.elim 1 (φ (merged k O)) := by
    simp [first, value r O hO, dotProduct, Fintype.sum_prod_type_right, -Fintype.sum_option]
  simp only [this]
  exact ⟨rfl, eq _ (merged_mem k fun s _ => hO s)⟩

/-- The coordinates of an operator are those of its matrices, in any basis of `𝒜`. -/
theorem exists_mergeProgram [Nonempty P] (𝒜 : Subalgebra F2 (Matrix P P F2)) (Z : Type) [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (k : ℕ) : ∃ (R S : Type) (_ : Fintype R) (_ : Fintype S), Fintype.card R = (2 * Fintype.card Z) ^ 2 * Module.finrank F2 𝒜 ∧
      Fintype.card S = (Fintype.card R + 1) * (Fintype.card R ^ 2) ^ k ∧ Nonempty (MergeProgram 𝒜 Z R S k) := by
  have b := Module.finBasis F2 𝒜
  have := b.index_nonempty
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (p := 𝒜.toSubmodule) b.equivFun.toLinearMap
  have expand (A : 𝒜) : ∑ c, φ A c • (b c).1 = A := by
    rw [show φ A = b.equivFun A from LinearMap.congr_fun hφ A]
    exact_mod_cast b.sum_equivFun A
  obtain ⟨S, _, h⟩ := exists_mergeProgram_of_coordinates (𝒜 := 𝒜)
    (fun (r : ((Bool × Z) × Bool × Z) × Fin (Module.finrank F2 𝒜)) e e' => if (e, e') = r.1 then (b r.2).1 else 0)
    (.mk' (fun V r => φ (V r.1.1 r.1.2) r.2) fun _ _ => by ext; simp) (fun V hV => by
      funext e e'
      simp only [codeword, Finset.sum_apply, Pi.smul_apply]
      rw [Fintype.sum_prod_type_right]
      simpa using expand ⟨_, hV e e'⟩) k
  exact ⟨_, S, _, _, by simp [sq], h⟩

end PlainMinRank.Program
