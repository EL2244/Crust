import PlantedXor.IdentityFactor.Diagonal
import PlantedXor.IdentityFactor.TallPad
import PlantedXor.Shortening.Iterated

/-!
# From short blocks to tall blocks

Mask all the blocks with the pad for tall matrices. The block-diagonal matrix becomes `T⁰ + G T' + G' Ξ`, where `T⁰` is
public, `G` and `G'` are spanned, `T'` has shorter blocks, and `Ξ` has so many spare digits that Lemma 13.2 applies to it.
-/

noncomputable section
namespace PlantedXor.IdentityFactor
open Complexity Cryptography Filter Matrix

set_option synthInstance.maxSize 2048

variable {D : ℕ} {α : Type} [Setting D α] {K J Z A B T X : α → Type} [∀ a, Coded (K a)] [∀ a, Coded (J a)]
  [∀ a, Coded (Z a)] [∀ a, Coded (A a)] [∀ a, Coded (B a)] [∀ a, Coded (T a)] [∀ a, Coded (X a)] [∀ a, Fintype (K a)]
  [∀ a, Fintype (J a)] [∀ a, Fintype (Z a)] [∀ a, Fintype (A a)] [∀ a, Fintype (B a)] [∀ a, Fintype (T a)]
  [∀ a, Fintype (X a)] [∀ a, DecidableEq (Z a)] {κ κ' e : ℕ}

/-- The rule (Direct sum): spanned blocks make up a spanned matrix. -/
theorem decomposable_spanned_blocks (C : ℕ) (short : ∀ a, Nat.card (K a) ≤ C * q a ^ κ) (hK : Listed code K)
    (hJ : Listed code J) (hZ : Listed code Z) (hA : Listed code A) (hB : Listed code B) :
    Decomposable (fun a (Γ : K a → J a × Z a → Matrix (A a) (B a) F2) (key : K a → F2) j =>
      blockDiagonal fun z => ∑ k, key k • Γ k (j, z)) κ e :=
  .linear (fun _ Γ k j => blockDiagonal fun z => Γ k (j, z)) (fun _ _ key => key) C (.of_forall short)
    (.of_forall fun _ Γ key j => by ext; simp [blockDiagonal_apply, Matrix.sum_apply])

/-- The rule (Public). -/
theorem decomposable_public_blocks (hJ : Listed code J) (hZ : Listed code Z) (hA : Listed code A) (hB : Listed code B) :
    Decomposable (fun a (M : J a × Z a → Matrix (A a) (B a) F2) (_ : Unit) j => blockDiagonal fun z => M (j, z)) κ e :=
  .linear (fun _ M (_ : Unit) j => blockDiagonal fun z => M (j, z)) (fun _ _ _ _ => 1) 1
    (.of_forall fun a => by rw [Nat.card_unique, one_mul]; exact Nat.pow_pos (q_pos a)) (.of_forall fun _ _ _ _ => by simp)

variable [∀ a, DecidableEq (B a)]

/-- **The factor `Ξ`.** Its blocks are `I ⊗ x`, so the digits of `I` are spare. -/
theorem decomposable_spread {d z o n w g : ℕ} (hJ : Sized J d) (hZ : Sized Z z) (hX : Sized X o) (hB : Sized B n)
    (long : shorteningCost D * (g + 1) ≤ w) (spare : 8 * D * (d + z + o + w) ≤ n) (error : o + z + n ≤ e + g)
    (admissible : d + z + o + 2 * w + 2 ≤ longest α) :
    Decomposable (fun a (_ : Unit) (x : J a × Z a → X a → F2) j => blockDiagonal fun z => spread (B a) (x (j, z))) w e := by
  classical
  have members := hJ.listed
  have blocks := hZ.listed
  have entries := hX.listed
  have columns := hB.listed
  have shortened := (iterated_shortening ((hJ.prod hZ).prod hX) members (hX.prod hZ) (hZ.mono (Nat.le_add_left z o)) hB long
    spare error admissible).comap
    (fun a (_ : Unit) k j => of fun y z => if y.2 = z ∧ k = ((j, z), y.1) then 1 else 0)
    fun a _ (x : J a × Z a → X a → F2) k => x k.1 k.2
  refine (shortened.submatrix (fun _ j => j) (fun a (y : (X a × B a) × Z a) => ((y.1.1, y.2), y.1.2))
    fun a (y : B a × Z a) => (y.2, y.1)).congr (.of_forall fun a _ x j => ?_)
  ext ⟨⟨o, i⟩, z⟩ ⟨i', z'⟩
  by_cases same : z = z' <;> simp [blockDiagonal_apply, spread, Matrix.sum_apply, Matrix.one_apply, same]

/-- **One use of the pad.** If the shorter blocks `T'` and the factor `Ξ` can be decomposed, then so can the tall blocks. The
coefficient vector gains the `κ` digits of the pad's, and the errors add up. -/
theorem DiagonalDecomposable.taller (shorter : DiagonalDecomposable J Z T B κ' e)
    (vectors : Decomposable (fun a (_ : Unit) (x : J a × Z a → X a → F2) j =>
      blockDiagonal fun z => spread (B a) (x (j, z))) κ' e)
    (pad : Masking fun a (_ : Unit) (M : J a × Z a → Matrix (A a) (B a) F2)
      (p : PadPublic (K a) (J a × Z a) (A a) (B a) (T a) (X a)) s => M = unmask p s)
    (C : ℕ) (short : ∀ a, Nat.card (K a) ≤ C * q a ^ κ) (hK : Listed code K) (hJ : Listed code J) (hZ : Listed code Z)
    (hA : Listed code A) (hB : Listed code B) (hT : Listed code T) (hX : Listed code X) :
    DiagonalDecomposable J Z A B (κ + κ') e := by
  have T₀ := (decomposable_public_blocks (κ := κ + κ') (e := e) hJ hZ hA hB).comap
    (fun a (p : Unit × PadPublic (K a) (J a × Z a) (A a) (B a) (T a) (X a)) => p.2.1)
    fun a _ (_ : (J a → Z a → Matrix (A a) (B a) F2) × PadSecret (K a) (J a × Z a) (B a) (T a) (X a)) => ()
  have G := decomposable_spanned_blocks (e := e) C short hK hJ hZ hA hT
  have G' := decomposable_spanned_blocks (e := e) C short hK hJ hZ hA (hX.prod hB)
  have all := T₀.add (Decomposable.add
    (Decomposable.mul (G.comap (fun _ p k j => (p.2.2 k j).1) fun _ _ s => s.2.1)
      (Decomposable.comap shorter (fun _ _ => ()) fun _ _ s j z => (s.2.2 (j, z)).1))
    (Decomposable.mul (G'.comap (fun _ p k j => (p.2.2 k j).2) fun _ _ s => s.2.1)
      (vectors.comap (fun _ _ => ()) fun _ _ s j => (s.2.2 j).2)))
  refine Decomposable.after_exact pad (fun _ p => p) (fun _ _ M j => M j.1 j.2) all (.of_forall fun a _ M p s eq j => ?_)
  simp only [← blockDiagonal_mul, ← blockDiagonal_add]
  refine congrArg blockDiagonal (funext fun z => (congrFun eq (j, z)).trans ?_)
  simp [unmask, evalPad, Prod.fst_sum, Prod.snd_sum]

end PlantedXor.IdentityFactor
