import WalkingOut.Codes.Moves
import WalkingOut.Codes.RowReduction
import WalkingOut.Definitions.Walk

/-!
# Each step of the walk on codes takes polynomial time

A step consists of a few moves and masks, each of which is a matrix product followed by a row reduction. Since the field
may vary with the parameter, the same rules give Turing machines over a fixed field, and circuits of size `poly(n, q)`
over every field. The notation is explained in `Runs/PolynomialTime`.
-/

noncomputable section
namespace WalkingOut
open Complexity Cryptography Matrix
open SearchToDecision (MonomialMap)
open scoped RightActions

/-- A machine holds a mask as the pair `(π, γ)`. -/
instance {F : Type} [Field F] [Coded F] {n : ℕ} : Coded (Mask F n) :=
  .comap (fun g => (g.perm, g.scalar)) fun _ _ same => MonomialMap.ext (Prod.mk.inj same).1 (Prod.mk.inj same).2

/-- A circuit holds it as its matrix, so its bits have the same positions. -/
instance {F : Type} [Field F] [Bits F] [Coded (Idx F)] {n : ℕ} : Coded (Idx (Mask F n)) :=
  (inferInstance : Coded (Idx (Matrix (Fin n) (Fin n) F)))

instance {F : Type} [Field F] [Bits F] [Coded (Idx F)] {n : ℕ} : Coded (Idx (GL (Fin n) F)) :=
  (inferInstance : Coded (Idx (Matrix (Fin n) (Fin n) F)))

universe u
variable {α : Type u} {e : α → Complexity.Tree} {F : α → Type} [∀ a, Field (F a)] [∀ a, Coded (F a)] {n k : α → ℕ}
  {x : ∀ a, Code (F a) (n a) (k a)} {g : ∀ a, Mask (F a) (n a)} {M N : ∀ a, GL (Fin (n a)) (F a)}

/-! ## Invertible matrices and masks -/

@[ptime] theorem ptime_glVal (hM : PTime e M) : PTime e fun a => (M a).val := hM
@[ptime] theorem ptime_perm (hg : PTime e g) : PTime e fun a => (g a).perm := PTree.fst hg
@[ptime] theorem ptime_scalar (hg : PTime e g) : PTime e fun a => (g a).scalar := PTree.snd hg

@[ptime] theorem ptime_maskMk {π : ∀ a, Equiv.Perm (Fin (n a))} {γ : ∀ a, Fin (n a) → (F a)ˣ} (hπ : PTime e π)
    (hγ : PTime e γ) : PTime e fun a => MonomialMap.mk (π a) (γ a) := hπ.pair hγ

@[ptime] theorem bounded_gl (field : Bounded e F) (hn : PTime e n) :
    Bounded e fun a => (Matrix (Fin (n a)) (Fin (n a)) (F a))ˣ :=
  (Bounded.matrix (.fin hn) (.fin hn) field).of_codes (fun _ => Units.val) fun _ _ => rfl

/-- The group `GL` consists of the units among the matrices, and `ptime` looks for it under that name. -/
@[ptime] theorem pspace_gl [∀ a, Bits (F a)] [∀ a, Coded (Idx (F a))] (written : PSpace e F) (hn : PTime e n) :
    PSpace e fun a => (Matrix (Fin (n a)) (Fin (n a)) (F a))ˣ :=
  pspace_comap (fun _ => Units.val) (pspace_matrix (.fin hn) (.fin hn) written) (ptime_glVal .var) PTree.self.snd

variable [∀ a, Finite (F a)] (field : PRing e F) (hn : PTime e n)
include field hn

@[ptime] theorem ptime_glMul (hM : PTime e M) (hN : PTime e N) : PTime e fun a => M a * N a :=
  show PTime e fun a => (M a).val * (N a).val by ptime

@[ptime] theorem ptime_maskMatrix (hg : PTime e g) : PTime e fun a => (g a).matrix := by
  unfold MonomialMap.matrix
  ptime

@[ptime] theorem ptime_toGL (hg : PTime e g) : PTime e fun a => (g a).toGL := ptime_maskMatrix field hn hg

/-- A mask can be read from its matrix, which has one nonzero entry in each column. -/
theorem ptime_mask_of_matrix (hg : PTime e fun a => (g a).matrix) : PTime e g := by
  obtain ⟨G, hG, same⟩ : ∃ G : ∀ a, Matrix (Fin (n a)) (Fin (n a)) (F a), PTime e G ∧ ∀ a, G a = (g a).matrix :=
    ⟨_, hg, fun _ => rfl⟩
  have hπ : PTime e fun a => (g a).perm := .equiv <| .lam (.fin hn) <|
    .of_unique (p := fun (x : Σ a, Fin (n a)) i => G x.1 i x.2 ≠ 0) (.fin hn.weaken) (by ptime)
      (by simp [same, MonomialMap.matrix])
  have entries : PTime (ext e fun a => Fin (n a)) fun x => G x.1 ((g x.1).perm x.2) x.2 := by ptime
  have hγ : PTime (ext e fun a => Fin (n a)) fun x => ((g x.1).scalar x.2).val :=
    entries.congr (by simp [same, MonomialMap.matrix])
  exact ptime_maskMk hπ (.lam (f := fun a => (g a).scalar) (.fin hn) hγ)

@[ptime] theorem pspace_mask [∀ a, Bits (F a)] [∀ a, Coded (Idx (F a))] (written : PSpace e F) :
    PSpace e fun a => MonomialMap (F a) (Fin (n a)) :=
  let input (p : Σ a, Mask (F a) (n a)) : Complexity.Tree := .node (e p.1) (enc p.2.matrix)
  have given : PTree input fun p => e p.1 := PTree.self.fst
  pspace_comap (fun a (g : Mask (F a) (n a)) => g.matrix) (pspace_matrix (.fin hn) (.fin hn) written) (by ptime)
    (ptime_mask_of_matrix (field.pull _ given) (hn.pull _ given) PTree.self.snd)

/-- The matrix of a move differs from the identity in at most one entry. -/
@[ptime] theorem ptime_move {u : ∀ a, MoveIndex (F a) (n a)} (hu : PTime e u) : PTime e fun a => move (u a) := by
  have entries : PTime e fun a => (u a).elim (1 : Matrix (Fin (n a)) (Fin (n a)) (F a)) fun (i, j, c) =>
      if i = j then 1 else 1 + of fun r l => if i = r ∧ j = l then -c else 0 := by ptime
  refine entries.congr (g := fun a => (move (u a)).val) fun a => ?_
  obtain _ | ⟨i, j, c⟩ := u a
  · rfl
  · by_cases same : i = j <;> simp [move, same, transvection, single]

/-! ## Operations on codes -/

/-- To act on a code, multiply its matrix and reduce the rows. -/
theorem ptime_smul_gl (hx : PTime e x) (hM : PTime e M) : PTime e fun a => x a <• M a :=
  ptime_of_generator (G := fun a => (x a).matrix * (M a).val) field hn (by ptime) fun a =>
    (Code.ofGenerator_mul (x a).ofGenerator_matrix (M a)).symm

theorem ptime_smul_mask (hx : PTime e x) (hg : PTime e g) : PTime e fun a => x a <• g a :=
  ptime_smul_gl field hn hx (ptime_toGL field hn hg)

-- The more special rule has to be tried first.
attribute [ptime] ptime_smul_mask ptime_smul_gl

@[ptime] theorem ptime_hasZeroColumn (hx : PTime e x) : PTime e fun a => hasZeroColumn (x a) := by
  classical
  have rows : Listed e fun a => Fin (k a) := (ptime_codeMatrix hx).rows.listed
  have entries : PTime e fun a => decide (∃ j, ∀ r, (x a).matrix r j = 0) := by ptime
  exact entries.congr fun a => by simp [← hasZeroColumn_iff_matrix]

variable (hk : PTime e k) {A : ∀ a, Matrix (Fin (k a)) (Fin (n a - k a)) (F a)} {t : α → ℕ}
include hk

@[ptime] theorem ptime_baseMatrix (hA : PTime e A) : PTime e fun a => baseMatrix (A a) := by
  unfold baseMatrix
  ptime

@[ptime] theorem ptime_correctIndex (hA : PTime e A) (ht : PTime e t) (hg : PTime e g) :
    PTime e fun a => correctIndex (A a) (t a) (g a) := by
  dsimp only [correctIndex]
  ptime

variable [∀ a, Fact (k a ≤ n a)]

@[ptime] theorem ptime_baseCode (hA : PTime e A) : PTime e fun a => baseCode (A a) :=
  ptime_of_generator field hn (ptime_baseMatrix field hn hk hA) fun _ => rfl

@[ptime] theorem ptime_stair (hA : PTime e A) (ht : PTime e t) : PTime e fun a => stair (A a) (t a) := by
  unfold stair
  ptime

/-- **One run of the walk on codes takes polynomial time.** -/
theorem onCodes_polynomial : PConversation e fun a => onCodes (F a) (n a) (k a) where
  opening := by dsimp only [onCodes]; ptime
  request := by dsimp only [onCodes]; ptime
  answer := by dsimp only [onCodes]; ptime
  guess := by dsimp only [onCodes]; ptime

end WalkingOut
