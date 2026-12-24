import EKEM.Scheme.Coordinates

/-! # Subspaces and linear maps of words -/

noncomputable section
namespace EKEM
open Matrix

/-- The code of the words `(x, x T)`, without a pad. -/
def matrixCode (T : Matrix (Fin R) (Fin R) F) : Submodule F Word where
  carrier := {c | zPart c = xPart c ᵥ* T}
  zero_mem' := by simp
  add_mem' := by simp +contextual [add_vecMul, -Prod.forall]
  smul_mem' := by simp +contextual [smul_vecMul, -Prod.forall]

theorem mem_matrixCode {T : Matrix (Fin R) (Fin R) F} {c : Word} : c ∈ matrixCode T ↔ zPart c = xPart c ᵥ* T := .rfl

/-- The words that vanish at the positions in `S`. -/
def vanishing (S : Finset (Fin n)) : Submodule F Word where
  carrier := {c | ∀ i ∈ S, positions c i = 0}
  zero_mem' _ _ := rfl
  add_mem' h h' i hi := (congrArg₂ (· + ·) (h i hi) (h' i hi)).trans (add_zero _)
  smul_mem' a _ h i hi := mul_eq_zero_of_right a (h i hi)

theorem mem_vanishing {S : Finset (Fin n)} {c : Word} : c ∈ vanishing S ↔ ∀ i ∈ S, positions c i = 0 := .rfl

theorem vanishing_anti {S S' : Finset (Fin n)} (h : S ⊆ S') : vanishing S' ≤ vanishing S := fun _ hc i hi => hc i (h hi)

def firstBlock : Word →ₗ[F] Block := .fst F _ _ ∘ₗ .snd F _ _
def secondBlock : Word →ₗ[F] Block := .snd F _ _ ∘ₗ .snd F _ _

@[simp] theorem firstBlock_apply (c : Word) : firstBlock c = block₁ c := rfl
@[simp] theorem secondBlock_apply (c : Word) : secondBlock c = block₂ c := rfl

theorem isLinear_messageVector : IsLinearMap F messageVector := by
  constructor <;> refine fun _ _ => Prod.ext (by simp [messageVector]) (funext fun i => ?_) <;>
    by_cases h : i.val < κ <;> simp [messageVector, h]

@[simp] theorem messageVector_zero : messageVector 0 = 0 := map_zero (isLinear_messageVector.mk' _)

theorem messageVector_injective : Function.Injective messageVector := fun K K' h => funext fun i => by
  have lt : i.val < w := by have := i.2; have := κ_eq; have := w_eq; omega
  have entry (K : Message) : (messageVector K).2 ⟨i, lt⟩ = K i := dite_eq_left i.2
  rw [← entry K, h, entry]

/-- The words whose second block stands for a message. -/
def messageWords : Submodule F Word := (LinearMap.range (isLinear_messageVector.mk' _)).comap secondBlock

theorem mem_messageWords {c : Word} : c ∈ messageWords ↔ ∃ K, messageVector K = block₂ c := .rfl

theorem mem_messageWords_of_zero {c : Word} (h : block₂ c = 0) : c ∈ messageWords :=
  ⟨0, messageVector_zero.trans h.symm⟩

theorem x_eq_zero_of_mem_messageWords {c : Word} (h : c ∈ messageWords) : (block₂ c).1 = 0 := by
  obtain ⟨K, hK⟩ := mem_messageWords.1 h
  rw [← hK, messageVector]

end EKEM
