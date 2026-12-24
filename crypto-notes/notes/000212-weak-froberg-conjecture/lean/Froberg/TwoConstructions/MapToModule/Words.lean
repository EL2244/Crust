import Froberg.TwoConstructions.MapToModule.Extension
/-!
# The tree of words

The vertices are the words of length less than k = dᵢ in some of the variables. The copy of X at the empty word is
attached to A by ψ, and the copy at a word aw is attached to that at w by the variable a. In this way every additional
relation in degree D becomes yᵢ^k times a new element.
-/
namespace Froberg.Dual
open Module
universe u

variable {F : Type u} [Field F]
variable {M : Type u} [AddCommGroup M] [Module F M]
variable {σ : Type}

/-- The product of the letters of a word. -/
def word (v : σ → End F M) (w : List σ) : End F M := (w.map v).prod

theorem commute_word {v : σ → End F M} {f : End F M} (h : ∀ a, Commute f (v a)) (w : List σ) : Commute f (word v w) :=
  Commute.list_prod_right _ _ (List.forall_mem_map.2 fun a _ => h a)

theorem lowerBy_le_words (v : σ → End F M) (R : Submodule F M) (j : ℕ) :
    ∀ U : Submodule F M, (∀ w : List σ, w.length = j → ∀ m ∈ R, word v w m ∈ U) → lowerBy v j R ≤ U := by
  induction j with
  | zero => exact fun U h m hm => h [] rfl m hm
  | succ j ih =>
    intro U h
    exact lowerOnce_le fun a => ih (U.comap (v a)) fun w hw m hm =>
      h (a :: w) (by rw [List.length_cons, hw]) m hm

/-- Words of length less than `d`. -/
abbrev Words (σ : Type) (d : ℕ) : Type := {w : List σ // w.length < d}

noncomputable instance Words.fintype [Fintype σ] (d : ℕ) : Fintype (Words σ d) :=
  (List.finite_length_lt σ d).fintype

/-- The parent of a word is the word without its first letter. That of the empty word is the root. -/
def Words.parent {d : ℕ} : Words σ d → Option (Words σ d)
  | ⟨[], _⟩ => none
  | ⟨_ :: w, h⟩ => some ⟨w, Nat.lt_of_succ_lt h⟩

/-- The map that attaches a word to its parent. -/
def Words.edge {d : ℕ} (ψ : End F M) (v : σ → End F M) : Words σ d → End F M
  | ⟨[], _⟩ => ψ
  | ⟨a :: _, _⟩ => v a

/-- Each factor `y` moves one step towards the root. -/
theorem pow_length_succ_entry {d : ℕ} {y ψ : End F M} {v : σ → End F M} (hc : ∀ a, Commute y (v a))
    (ξ : Option (Words σ d) → M) (hξ : ∀ w, y (ξ (some w)) = Words.edge ψ v w (ξ (Words.parent w))) (w : List σ)
    (h : w.length < d) : (y ^ (w.length + 1)) (ξ (some ⟨w, h⟩)) = word v w (ψ (ξ none)) := by
  induction w with
  | nil => exact hξ ⟨[], h⟩
  | cons a w ih =>
    rw [pow_succ, End.mul_apply, hξ]
    exact (((hc a).pow_left _).apply_comm _).trans (congrArg (v a) (ih (Nat.lt_of_succ_lt h)))

/-- **Equation (10.7).** -/
theorem pow_entry {d : ℕ} {y ψ : End F M} {v : σ → End F M} (hc : ∀ a, Commute y (v a)) (ξ : Option (Words σ d) → M)
    (hξ : ∀ w, y (ξ (some w)) = Words.edge ψ v w (ξ (Words.parent w))) (w : Words σ d) :
    (y ^ d) (ξ (some w)) = word v w.1 ((y ^ (d - (w.1.length + 1))) (ψ (ξ none))) := by
  rw [← ((commute_word hc w.1).pow_left _).apply_comm, ← pow_length_succ_entry hc ξ hξ w.1 w.2, ← End.mul_apply,
    pow_sub_mul_pow y w.2]

/-- These maps glue copies of X to A. -/
theorem isGluing_words {n : ℕ} {Λ : Type} {i : Λ} (P : AdmissibleMap F n Λ i) {v : σ → End F P.A.M}
    (hv : ∀ q, v q ∈ P.A.maps) (d : ℕ) :
    IsGluing P (Words.parent (σ := σ) (d := d)) (Words.edge P.ψ v) fun w => w.1.length := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨_ | ⟨a, w⟩, h⟩ w' e
    · cases e
    · cases e
      exact Nat.lt_succ_self _
  · rintro ⟨_ | ⟨a, w⟩, h⟩
    · exact P.commute
    · exact P.A.commuting.commute _ (hv a)
  · rintro ⟨_ | ⟨a, w⟩, h⟩
    · exact P.zero
    · exact (P.lowers _ (hv a)).1
  · rintro ⟨_ | ⟨a, w⟩, h⟩
    · exact P.succ
    · exact (P.lowers _ (hv a)).2

end Froberg.Dual
