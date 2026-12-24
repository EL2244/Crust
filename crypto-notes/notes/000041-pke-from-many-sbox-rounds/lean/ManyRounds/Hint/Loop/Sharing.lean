import BlockCiphers.SchemeSecurity.Background.Circuits.ShamirSecretSharing
import ManyRounds.Hint.Loop.Strings

/-! # It is enough to handle the answers yes

Each question has a string for yes and a string for no. We write one public note, and one private note for each
question. Whoever reads the private notes of the answers yes learns the true string of every question and nothing else.

Suppose that w answers are yes. Then the answer to e is no exactly if w of the *other* answers are yes. So we split its
string for no into shares, any w of which determine it, and put one share in the note of each other question. -/

noncomputable section
namespace ManyRounds.Loop
open Pke Pke.Kdm.Shamir Finset Function Classical

variable {K Q B : Type} [Field K] [Fintype Q] (point : Option Q ↪ K)

/-- A note has a string of field elements for every question. -/
abbrev Note (K Q B : Type) : Type := Q → B → K

/-- The public note and the private ones. -/
abbrev Notes (K Q B : Type) : Type := Note K Q B × (Q → Note K Q B)

/-- The coefficients of one polynomial for each element of each string for no. -/
abbrev Coefficients (K Q B : Type) [Fintype Q] : Type := Q → B → Fin (Fintype.card Q) → K

/-- The polynomial that the first w coefficients form. -/
def polynomial (w : Fin (Fintype.card Q + 1)) (ρ : Fin (Fintype.card Q) → K) : Polynomial.degreeLT K w :=
  (Polynomial.degreeLTEquiv K w).symm fun i => ρ (i.castLE w.is_le)

theorem polynomial_add (w : Fin (Fintype.card Q + 1)) (ρ ρ' : Fin (Fintype.card Q) → K) :
    polynomial w (ρ + ρ') = polynomial w ρ + polynomial w ρ' := by
  unfold polynomial
  generalize (Polynomial.degreeLTEquiv K w).symm = ofCoefficients
  rw [← map_add]
  exact congrArg ofCoefficients (funext fun _ => rfl)

theorem polynomial_surjective (w : Fin (Fintype.card Q + 1)) : Surjective (polynomial (K := K) w) := fun p =>
  ⟨fun i => if h : i.val < w then Polynomial.degreeLTEquiv K w p ⟨i, h⟩ else 0,
    (congrArg (Polynomial.degreeLTEquiv K w).symm (funext fun i => dite_eq_left i.2)).trans
      ((Polynomial.degreeLTEquiv K w).symm_apply_apply p)⟩

def share (w : Fin (Fintype.card Q + 1)) (strings : Q → F2 → B → K) (ρ : Coefficients K Q B) : Notes K Q B :=
  (fun e b => strings e 0 b - value point (polynomial w (ρ e b)) none,
    fun e' e b => if e' = e then strings e 1 b else value point (polynomial w (ρ e b)) (some e'))

def combine (ζ : Q → F2) (notes : Notes K Q B) : Q → B → K := fun e b =>
  if ζ e = 1 then notes.2 e e b else notes.1 e b + recover point ζ fun e' => notes.2 e' e b

/-- The public notes agree, and so do the private notes of the answers yes. -/
def SameOnYes {A : Type} (ζ : Q → F2) (notes notes' : A × (Q → A)) : Prop :=
  notes.1 = notes'.1 ∧ ∀ e, ζ e = 1 → notes.2 e = notes'.2 e

variable {point} {ζ : Q → F2} {strings strings' : Q → F2 → B → K}

theorem combine_share {ρ : Coefficients K Q B} {notes : Notes K Q B}
    (same : SameOnYes ζ notes (share point (weight ζ) strings ρ)) : combine point ζ notes = fun e => strings e (ζ e) := by
  funext e b
  unfold combine
  by_cases yes : ζ e = 1
  · rw [ite_eq_left yes, same.2 e yes, yes]
    exact ite_eq_left rfl
  · rw [ite_eq_right yes, same.1, F2.ne_one_iff.1 yes,
      recover_eq point (m := ζ) (τ := weight ζ) rfl (polynomial (weight ζ) (ρ e b)) fun e' yes' => by
        rw [same.2 e' yes']
        exact ite_eq_right fun h : e' = e => yes (h ▸ yes')]
    exact sub_add_cancel _ _

/-- A shift of the coins makes up for any change in the false strings. -/
theorem share_hides (agree : ∀ e, strings e (ζ e) = strings' e (ζ e)) : ∃ δ : Coefficients K Q B, ∀ ρ,
    SameOnYes ζ (share point (weight ζ) strings ρ) (share point (weight ζ) strings' (ρ + δ)) := by
  have shift (e : Q) (b : B) : ∃ q : Polynomial.degreeLT K (weight ζ),
      value point q none = strings' e 0 b - strings e 0 b ∧ ∀ e', ζ e' = 1 → e' ≠ e → value point q (some e') = 0 := by
    by_cases yes : ζ e = 1
    · obtain ⟨q, secret, shares⟩ := exists_vanishing point (S := (univ.filter fun e => ζ e = 1).erase e) (τ := weight ζ)
        (card_erase_lt_of_mem (mem_filter.2 ⟨mem_univ _, yes⟩)) (strings' e 0 b - strings e 0 b)
      exact ⟨q, secret, fun e' yes' ne => shares e' (mem_erase.2 ⟨ne, mem_filter.2 ⟨mem_univ _, yes'⟩⟩)⟩
    · have same := agree e
      rw [F2.ne_one_iff.1 yes] at same
      exact ⟨0, by rw [same, sub_self]; exact Polynomial.eval_zero, fun _ _ _ => Polynomial.eval_zero⟩
  choose q secret shares using shift
  choose δ hδ using fun e b => polynomial_surjective (weight ζ) (q e b)
  refine ⟨δ, fun ρ => ⟨funext fun e => funext fun b => ?_, fun e' yes => funext fun e => funext fun b => ?_⟩⟩
  · simp only [share, Pi.add_apply, polynomial_add, value_add, hδ, secret]
    ring
  · by_cases h : e' = e
    · have same := agree e'
      rw [yes, h] at same
      simp only [share, h, ite_true, same]
    · simp only [share, h, ite_false, Pi.add_apply, polynomial_add, value_add, hδ, shares e b e' yes h, add_zero]

variable (point) [Bits K] [LinearBits K] [Fintype B]

theorem share_isAffine (w : Fin (Fintype.card Q + 1)) :
    IsAffine fun p : (Q → F2 → B → K) × Coefficients K Q B => share point w p.1 p.2 := by
  refine IsAffine.of_additive fun p p' => Prod.ext ?_ ?_
  · funext e b
    simp only [share, Prod.fst_add, Prod.snd_add, Pi.add_apply, polynomial_add, value_add]
    ring
  · funext e' e b
    by_cases h : e' = e <;>
      simp only [share, Prod.fst_add, Prod.snd_add, Pi.add_apply, polynomial_add, value_add, h, ite_true, ite_false]

theorem combine_size {T : ℕ} (two : 2 ≤ T) (hQ : Fintype.card Q ≤ T) (hB : Fintype.card B ≤ T) (hK : len K ≤ T) :
    HasCirc (fun p : (Q → F2) × Notes K Q B => combine point p.1 p.2) (T ^ 12) := by
  have entry (e : Q) (b : B) := HasCirc.ite (α := (Q → F2) × Notes K Q B) (c := fun p => p.1 e)
    (f := fun p => p.2.2 e e b) (IsProj.hasCirc (s := 0) (by fun_prop)) (IsProj.hasCirc (s := 0) (by fun_prop))
    (HasCirc.add (f := fun p => p.2.1 e b) (IsProj.hasCirc (s := 0) (by fun_prop))
      ((hasCirc_recover point).comp_proj (f := fun p : (Q → F2) × Notes K Q B => (p.1, fun e' => p.2.2 e' e b))
        (by fun_prop)))
  refine (HasCirc.pi_const fun e => HasCirc.pi_const fun b => entry e b).mono ?_
  monomial_bound two

end ManyRounds.Loop
