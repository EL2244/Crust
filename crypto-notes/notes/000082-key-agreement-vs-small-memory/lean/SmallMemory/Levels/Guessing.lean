import SmallMemory.Levels.Paths

/-!
# Eve cannot guess the tokens that are in no table (Lemma 7.3)

A token that is in no table affects the oracle only through the test of whether an input is valid. We let that test accept a whole
set of tokens. Eve's amplitude is then a polynomial in these sets, which vanishes when one of them is empty.
-/

noncomputable section
namespace SmallMemory
open Finset Function Shared.Quantum
variable {X Y Work Row : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  [Fintype Work] [DecidableEq Work] [DecidableEq Row]
variable {Vertex Index Name Token : Type} [Fintype Token] [DecidableEq Token] [Nontrivial Token] {k : ℕ}

/-- For the rows in `S`, an input `x` is valid only if the token `guess x` lies in the row's set. -/
def Layout.check (L : Layout X Y Row) (S : Finset Row) (guess : X → Token) (Z : S × Token → Bool) : Layout X Y Row where
  lower := L.lower
  row x := (L.row x).filter fun ρ => ∀ h : ρ ∈ S, Z (⟨ρ, h⟩, guess x)

variable (P : Program X Y Work) (J : X → Option Y) (a q : ℕ) (f : Row → Y) {A S : Finset Row} {ψ : Ket ((X × Y) × Work)}

theorem ex_weight_check_le (L : Layout X Y Row) (guess : X → Token) (sub : S ⊆ A) (hS : S.Nonempty) (hψ : IsState ψ) :
    ((unif (S → Token)).ex fun y => weight (P.amplitude (L.check S guess fun z => z.2 = y z.1) J a q f A) ψ) ≤
      (Real.exp 1 ^ 4 * (2 * q : ℕ) ^ 2 / Fintype.card Token) ^ #S := by
  have : Nonempty S := hS.to_subtype
  rw [← Fintype.card_coe S]
  refine ex_singletons_le (P := fun Z => weight (P.amplitude (L.check S guess Z) J a q f A) ψ) (hasDegree_weight ?_ ψ)
    (fun _ => weight_nonneg _ _) (fun _ => (weight_le_sq (P.gain_amplitude_le ..) hψ).trans (by norm_num)) fun Z ρ empty => ?_
  · refine (DegreeIn.sum fun B _ => (P.hasDegree_run a q fun x => ?_).map _ (smul_add _)).map _ (smul_add _)
    rcases hx : L.row x with _ | ρ
    · exact ⟨∅, by simp, fun _ _ _ => by simp [Layout.oracle, Layout.check, hx]⟩
    by_cases hρ : ρ ∈ S
    · exact ⟨{(⟨ρ, hρ⟩, guess x)}, by simp, fun Z Z' same => by
        simp [Layout.oracle, Layout.check, hx, Option.filter_some, hρ, show Z _ = Z' _ from same _ (mem_singleton_self _)]⟩
    · exact ⟨∅, by simp, fun _ _ _ => by simp [Layout.oracle, Layout.check, hx, Option.filter_some, hρ]⟩
  · have untouched (B) : (L.check S guess Z).oracle J f (insert ρ.1 B) = (L.check S guess Z).oracle J f B := funext fun x => by
      rcases hx : (L.check S guess Z).row x with _ | σ
      · simp [Layout.oracle, hx]
      · have : σ ≠ ρ := by rintro rfl; simp [Layout.check, Option.filter_eq_some_iff, empty] at hx
        simp [Layout.oracle, hx, this]
    simp [Program.amplitude, touching_eq_zero (U := P.paths (L.check S guess Z) J f a q) (sub ρ.2) fun B => by
      rw [Program.paths, Program.paths, untouched], weight]

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype Token] in
/-- If token number `ℓ ρ` of each row in `S` is in no table, then changing these tokens changes only the test for them. -/
theorem Wiring.exists_climb_eq_check (W : Wiring X Y Vertex Index Name Token Row k) (L : Layout X Y (Vertex × Index))
    {π : Vertex → Index → Name} {ℓ : Row → Fin k} (missing : ∀ ρ ∈ S, ∀ u i, W.needs ρ (ℓ ρ) ≠ (u, π u i))
    (token : Vertex × Name → Token) :
    ∃ (L' : Layout X Y Row) (guess : X → Token), ∀ y : S → Token,
      W.climb L π (extend (fun ρ : S => W.needs ρ (ℓ ρ)) y token) = L'.check S guess fun z => z.2 = y z.1 := by
  have needs_eq {ρ σ m m'} : W.needs ρ m = W.needs σ m' ↔ ρ = σ ∧ m = m' :=
    (W.needs_injective.eq_iff (a := (ρ, m)) (b := (σ, m'))).trans Prod.ext_iff
  refine ⟨⟨(W.climb L π token).lower, fun x => ((partialInv W.input x).filter fun p =>
      ∀ m, p.1 ∈ S ∧ m = ℓ p.1 ∨ p.2 m = token (W.needs p.1 m)).map Prod.fst⟩,
    fun x => (partialInv W.input x).elim (Classical.arbitrary _) fun p => p.2 (ℓ p.1), fun y => ?_⟩
  generalize hnew : extend (fun ρ : S => W.needs ρ (ℓ ρ)) y token = new
  have changed (ρ) (h : ρ ∈ S) : new (W.needs ρ (ℓ ρ)) = y ⟨ρ, h⟩ :=
    hnew ▸ Injective.extend_apply (f := fun ρ : S => W.needs ρ (ℓ ρ)) (fun _ _ h => Subtype.ext (needs_eq.1 h).1) y token ⟨ρ, h⟩
  have kept (name) (h : ∀ ρ ∈ S, W.needs ρ (ℓ ρ) ≠ name) : new name = token name :=
    hnew ▸ extend_apply' _ _ _ fun ⟨ρ, e⟩ => h ρ ρ.2 e
  have valid (ρ) (ys : Fin k → Token) : (∀ m, new (W.needs ρ m) = ys m) ↔
      (∀ m, ρ ∈ S ∧ m = ℓ ρ ∨ ys m = token (W.needs ρ m)) ∧ ∀ h : ρ ∈ S, ys (ℓ ρ) = y ⟨ρ, h⟩ := by
    have := fun m => kept (W.needs ρ m)
    simp only [ne_eq, needs_eq] at this
    have := changed ρ
    clear kept changed hnew missing needs_eq
    grind
  refine Layout.ext ?_ (funext fun x => Option.ext fun ρ => ?_)
  · have : W.filling π new = W.filling π token := funext fun r => by
      rw [filling, filling, kept _ fun ρ hρ => missing ρ hρ _ _]
    simp only [climb, Layout.check, this]
  · rw [climb_row_eq_some, ← W.input_injective.isPartialInv]
    rcases hx : partialInv W.input x with _ | ⟨σ, ys⟩
    · simp [Layout.check, hx]
    · by_cases h : σ = ρ
      · simp [Layout.check, hx, h, Option.filter_eq_some_iff, Option.filter_some, eq_comm (a := ys), funext_iff (g := ys), valid,
          or_iff_not_imp_left]
      · simp [Layout.check, hx, h, Option.filter_eq_some_iff, Option.filter_some]

/-- **Lemma 7.3.** If each of the rows in `S` needs a token that is in no table, then the amplitude of touching them is tiny. -/
theorem Wiring.ex_weight_le_of_missing [Finite Vertex] [Finite Name] (W : Wiring X Y Vertex Index Name Token Row k)
    (L : Layout X Y (Vertex × Index)) {π : Vertex → Index → Name} (sub : S ⊆ A) (hS : S.Nonempty)
    (missing : ∀ ρ ∈ S, ∃ ℓ, ∀ u i, W.needs ρ ℓ ≠ (u, π u i)) (hψ : IsState ψ) :
    ((unif (Vertex × Name → Token)).ex fun token => weight (P.amplitude (W.climb L π token) J a q f A) ψ) ≤
      (Real.exp 1 ^ 4 * (2 * q : ℕ) ^ 2 / Fintype.card Token) ^ #S := by
  have : Nonempty (Fin k) := ⟨(missing _ hS.choose_spec).choose⟩
  choose! ℓ missing using missing
  have injective : Injective fun ρ : S => W.needs ρ (ℓ ρ) := fun ρ σ h =>
    Subtype.ext (congrArg Prod.fst (W.needs_injective (a₁ := (ρ, ℓ ρ)) (a₂ := (σ, ℓ σ)) h))
  rw [← ex_unif_comp (law_extend injective), ex_unif_pair]
  refine Law.ex_le_const _ fun token => ?_
  obtain ⟨L', guess, h⟩ := W.exists_climb_eq_check L missing token
  simp only [h]
  exact ex_weight_check_le P J a q f L' guess sub hS hψ

end SmallMemory
