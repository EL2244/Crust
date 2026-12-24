import OptimalRounds.Definitions
import OptimalRounds.Sparse.ColumnGraph

/-!
# One round of the sparse cipher

In the proof a state is a function from positions to words, and a position is a pair of a column and a row. Most of the
argument knows only that a round takes each input column to an output column. The inverse round does the same for the
reversed graph, so such facts serve for both directions of the cipher.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Equiv Finset Function AESIndependence

/-- A state has a word of `b` bits at each position. -/
abbrev State (Pos : Type) (b : ℕ) := Pos → Word b

/-- `P` holds for the round `R` and for its inverse. -/
structure BothWays {V : Type} (R : Perm V) (P : Perm V → Prop) : Prop where
  forward : P R
  backward : P R⁻¹

theorem BothWays.inv {V : Type} {R : Perm V} {P : Perm V → Prop} (h : BothWays R P) : BothWays R⁻¹ P :=
  ⟨h.backward, h.forward⟩

theorem BothWays.mono {V : Type} {R : Perm V} {P Q : Perm V → Prop} (h : BothWays R P) (imp : ∀ R, P R → Q R) :
    BothWays R Q :=
  ⟨imp _ h.forward, imp _ h.backward⟩

theorem BothWays.and {V : Type} {R : Perm V} {P Q : Perm V → Prop} (hP : BothWays R P) (hQ : BothWays R Q) :
    BothWays R fun R => P R ∧ Q R :=
  ⟨⟨hP.forward, hQ.forward⟩, hP.backward, hQ.backward⟩

variable {Pos : Type} [Fintype Pos] {m a b : ℕ}

/-- `R` maps the value of each input column bijectively to the value of the matching output column. -/
def Columnwise (H : ColumnGraph Pos m a) (R : Perm (State Pos b)) : Prop :=
  ∀ c x x', (∀ i, H.input i = c → x i = x' i) ↔ ∀ i, H.output i = c → R x i = R x' i

theorem Columnwise.inv {H : ColumnGraph Pos m a} {R : Perm (State Pos b)} (h : Columnwise H R) :
    Columnwise H.reverse R⁻¹ := fun c x x' => by
  simpa using (h c (R⁻¹ x) (R⁻¹ x')).symm

/-- The components of a sparse cipher, with the hypotheses of Theorem 11.2 on the S-box and the matrices. -/
structure Design (m a b : ℕ) where
  sbox : Perm (Word b)
  mix : Fin m → (Fin a → Word b) ≃+ (Fin a → Word b)
  shuffle : Perm (Fin m × Fin a)
  generation : Generation sbox
  mds : ∀ c, IsMDS (mix c)

namespace Design

variable (σ : Design m a b)

/-- The column graph of the cipher. -/
abbrev graph : ColumnGraph (Fin m × Fin a) m a := .ofPerm σ.shuffle

/-- The round without its key, the paper's `R = L S`. -/
def round : Perm (State (Fin m × Fin a) b) :=
  (Equiv.curry _ _ _).symm.permCongr (Cipher.round ⟨fun _ _ => σ.sbox, σ.mix, σ.shuffle⟩)

theorem round_apply (x : State (Fin m × Fin a) b) (i : Fin m × Fin a) :
    σ.round x i = σ.mix (σ.shuffle.symm i).1 (fun j => σ.sbox (x ((σ.shuffle.symm i).1, j))) (σ.shuffle.symm i).2 :=
  rfl

theorem round_shuffle (x : State (Fin m × Fin a) b) (c : Fin m) (j : Fin a) :
    σ.round x (σ.shuffle (c, j)) = σ.mix c (fun j => σ.sbox (x (c, j))) j := by
  simp only [round_apply, symm_apply_apply]

theorem columnwise : Columnwise σ.graph σ.round := fun c x x' =>
  calc (∀ i : Fin m × Fin a, i.1 = c → x i = x' i)
    _ ↔ σ.mix c (fun j => σ.sbox (x (c, j))) = σ.mix c fun j => σ.sbox (x' (c, j)) := by
      rw [(σ.mix c).injective.eq_iff, funext_iff]
      exact ⟨fun h j => by rw [h _ rfl], by rintro h i rfl; exact σ.sbox.injective (h i.2)⟩
    _ ↔ ∀ i, (σ.shuffle.symm i).1 = c → σ.round x i = σ.round x' i :=
      ⟨by rintro h i rfl; rw [round_apply, round_apply, h],
        fun h => funext fun j => by simpa only [round_shuffle] using h (σ.shuffle (c, j)) (by simp)⟩

end Design

end OptimalRounds.Sparse
