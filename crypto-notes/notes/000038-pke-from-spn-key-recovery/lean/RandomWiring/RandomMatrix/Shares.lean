import RandomWiring.RandomMatrix.Moves

/-!
# Sending shares through the S-boxes

The solver is shown all rows of the inverse matrices except one for each word. With them, whoever knows the key can see
each output of the first S-boxes except for one hidden bit. For any two key words, some pair of plaintext words can then
be told apart under the first key word and not under the second. The hint for a guess `ζ` is split into one share for
each competing guess `ζ'`, and this share is sent so as to be readable under `ζ` and lost under `ζ'`. This file shows
that the hints for the right guesses are a known function of the key (the first half of Lemma 17.4). There is one hint
for each guess at a key word, and `Algorithms/Solver` turns these into the paper's hints for bits.
-/

-- The inputs of the circuits are deeply nested tables.
set_option synthInstance.maxSize 2048

noncomputable section
namespace RandomWiring.RandomMatrix
open Complexity Cryptography Matrix

variable {F ι : Type} [Words F] {a h : ℕ} {S : Equiv.Perm F}

/-- A word without its hidden bit. -/
def visible (hidden : Fin (width F)) (x : F) : Str (width F) := Function.update (toBits x) hidden 0

/-- The word in which only the hidden bit is set. -/
def hiddenBit (hidden : Fin (width F)) : F := toBits.symm (Pi.single hidden 1)

theorem visible_eq_iff {hidden : Fin (width F)} {x y : F} :
    visible hidden x = visible hidden y ↔ ∃ c : F2, y = x + c • hiddenBit hidden := by
  refine ⟨fun same => ⟨toBits y hidden - toBits x hidden, toBits.injective (funext fun b => ?_)⟩,
    fun ⟨c, flipped⟩ => funext fun b => ?_⟩
  · by_cases here : b = hidden
    · simp [hiddenBit, ZMod.map_smul, here]
    · simpa [visible, hiddenBit, ZMod.map_smul, here] using (congrFun same b).symm
  · by_cases here : b = hidden <;> simp [visible, hiddenBit, ZMod.map_smul, flipped, here]

/-- For any two key words, a way to encode a bit as a plaintext word so that it is readable under the first and lost
under the second. -/
structure Code (S : Equiv.Perm F) where
  hidden : Fin (width F)
  word : F → F → F2 → F
  readable : ∀ ζ ζ', ζ ≠ ζ' → visible hidden (S (word ζ ζ' 0 + ζ)) ≠ visible hidden (S (word ζ ζ' 1 + ζ))
  lost : ∀ ζ ζ' b, visible hidden (S (word ζ ζ' b + ζ')) = visible hidden (S (word ζ ζ' 0 + ζ'))

/-- Encode 0 as a word at which the two moves that flip the hidden bit differ, and 1 as its image under the second
move. -/
theorem exists_code (differ : MovesDiffer S) (hidden : Fin (width F)) : ∃ C : Code S, C.hidden = hidden := by
  have nonzero : hiddenBit hidden ≠ 0 := by simp [hiddenBit]
  choose! start differs using fun ζ ζ' ne => Function.ne_iff.1 (differ ζ ζ' _ ne nonzero)
  refine ⟨⟨hidden, fun ζ ζ' b => move S ζ' (b • hiddenBit hidden) (start ζ ζ'), fun ζ ζ' ne same => ?_,
    fun ζ ζ' b => (visible_eq_iff.2 ⟨b, by simp⟩).symm⟩, rfl⟩
  obtain ⟨c, flipped⟩ := visible_eq_iff.1 same
  rw [zero_smul, one_smul, move_zero, ← box_move, S.injective.eq_iff, add_left_inj] at flipped
  rcases F2.eq_zero_or_one c with rfl | rfl
  · exact nonzero (by simpa [flipped] using box_move S ζ' (hiddenBit hidden) (start ζ ζ'))
  · exact differs ζ ζ' ne (by rw [flipped, one_smul])

/-! ## The plaintexts -/

/-- For each position, each guess and each competing guess, a share with the bits `ι`. -/
abbrev Shares (F ι : Type) (a h : ℕ) : Type := Fin h × Fin a → F → F → ι → F2

/-- The hint for a guess is the sum of its shares. -/
def hint (shares : Shares F ι a h) (q : Fin h × Fin a) (ζ : F) : ι → F2 :=
  fun t => ∑ ζ' ∈ Finset.univ.erase ζ, shares q ζ ζ' t

/-- The name of a plaintext: the half of each column that carries shares, the guesses `ζ` and `ζ'` to which these shares
belong, and the bit of the shares that is sent. -/
abbrev Message (F ι : Type) : Type := F2 × F × F × ι

/-- The half of its column in which a position lies. -/
def half (j : Fin a) : F2 := if j.val < a / 2 then 0 else 1

/-- What the solver is shown: the visible rows of the inverse matrices, and the ciphertexts. -/
abbrev View (F ι : Type) [Words F] (a h : ℕ) : Type :=
  (Fin h → Fin a → Fin (width F) → Fin a × Fin (width F) → F2) × (Message F ι → Block F a h)

namespace Code
variable (C : Code S) (G : Block F a h → Equiv.Perm (Block F a h))

/-- One half of a plaintext carries a bit of a share at each position, and the other half has random filler words. -/
def plaintext (shares : Shares F ι a h) (filler : Message F ι → Block F a h) (θ : Message F ι) : Block F a h :=
  fun y j => if half j = θ.1 then C.word θ.2.1 θ.2.2.1 (shares (y, j) θ.2.1 θ.2.2.1 θ.2.2.2) else filler θ y j

/-- The view for the plaintexts `x`, as a part of the attacker's input. -/
def view (x : Message F ι → Block F a h) (input : (Fin h → BitMatrix F a) × (Block F a h → Block F a h)) :
    View F ι a h :=
  (fun y j b c => if b = C.hidden then 0 else input.1 y (j, b) c, fun θ => input.2 (x θ))

theorem isProj_view [Finite ι] (x : Message F ι → Block F a h) : IsProj (C.view x) := by
  have entry (r c : Fin a × Fin (width F)) : IsProj fun A : BitMatrix F a => A r c := fun _ => .inl ⟨⟨r, c, ()⟩, rfl⟩
  exact IsProj.prodMk (.pi fun y => .pi fun j => .pi fun b => .pi fun c =>
    .ite _ (.const 0) ((entry (j, b) c).comp ((IsProj.apply y).comp IsProj.id.fst))) (by fun_prop)

/-! ## The known function -/

/-- Read a bit from the visible part of an S-box output, supposing that the key word is `ζ`. -/
def read (ζ ζ' : F) (seen : Str (width F)) : F2 := if seen = visible C.hidden (S (C.word ζ ζ' 1 + ζ)) then 1 else 0

/-- Undo the later rounds with the key, apply the visible rows, and add up the shares for the key word. -/
def labels (z : View F ι a h × (Fin h × Fin a → F)) (q : Fin h × Fin a) (t : ι) : F2 :=
  ∑ ζ' ∈ Finset.univ.erase (z.2 q), C.read (z.2 q) ζ' fun b =>
    z.1.1 q.1 q.2 b ⬝ᵥ flat ((G fun y j => z.2 (y, j)).symm (z.1.2 (half q.2, z.2 q, ζ', t)) q.1)

/-- **The hints for the right guesses are a known function of the key.** -/
theorem labels_view (shares : Shares F ι a h) (filler : Message F ι → Block F a h) (α : Fin h → Mixer F a)
    (k : Block F a h) :
    C.labels G (C.view (C.plaintext shares filler) (fun y => matrixOf (α y).symm, encrypt S G α k),
        fun q => k q.1 q.2) =
      fun q => hint shares q (k q.1 q.2) := by
  have rows (y j) (v : Fin a → F) :
      (fun b => (fun c => if b = C.hidden then 0 else matrixOf (α y).symm (j, b) c) ⬝ᵥ flat (α y v)) =
        visible C.hidden (v j) := by
    funext b
    by_cases here : b = C.hidden
    · simp [visible, here, dotProduct]
    · have product := congrFun (matrixOf_mulVec (α y).symm (α y v)) (j, b)
      rw [LinearEquiv.symm_apply_apply] at product
      simp only [visible, Function.update_of_ne here, ite_eq_right here]
      exact product
  refine funext fun q => funext fun t => Finset.sum_congr rfl fun ζ' competing => ?_
  simp only [view, encrypt, Equiv.symm_apply_apply, rows]
  rcases F2.eq_zero_or_one (shares q (k q.1 q.2) ζ' t) with value | value <;>
    simp [read, plaintext, value, C.readable _ _ (Finset.ne_of_mem_erase competing).symm]

theorem size_labels [Fintype ι] {n : ℕ} (invert : HasCirc (fun p : Block F a h × Block F a h => (G p.1).symm p.2) n)
    (bounds : 32 ≤ n ∧ h ≤ n ∧ a ≤ n ∧ Fintype.card ι ≤ n ∧ Fintype.card F ≤ n ∧ width F ≤ n) :
    HasCirc (C.labels (ι := ι) G) (n ^ 9) := by
  obtain ⟨large, _, _, _, _, _⟩ := bounds
  have bits (y : Fin h) : IsProj fun x : Block F a h => flat (x y) := fun c => .inl ⟨⟨y, c.1.1, c.1.2⟩, rfl⟩
  have product := hasCirc_dotProduct_of_isProj (α := (Fin a × Fin (width F) → F2) × (Fin a × Fin (width F) → F2))
    IsProj.id.fst IsProj.id.snd
  have seen (q : Fin h × Fin a) (θ : Message F ι) : HasCirc (fun (z : View F ι a h × (Fin h × Fin a → F)) b =>
      z.1.1 q.1 q.2 b ⬝ᵥ flat ((G fun y j => z.2 (y, j)).symm (z.1.2 θ) q.1)) _ :=
    HasCirc.pi_const fun b => product.comp₂ (s := 0) (IsProj.hasCirc (by fun_prop)) ((bits q.1).comp_circ
      (invert.comp_proj (f := fun z : View F ι a h × (Fin h × Fin a → F) => (fun y j => z.2 (y, j), z.1.2 θ))
        (by fun_prop)))
  refine (HasCirc.pi_const fun q => HasCirc.pi_const fun t =>
    HasCirc.cases (t := 0) ((IsProj.apply q).comp IsProj.id.snd).hasCirc fun ζ =>
      (HasCirc.sum (Finset.univ.erase ζ) fun ζ' _ =>
        (HasCirc.table (C.read ζ ζ')).comp (seen q (half q.2, ζ, ζ', t))).mono
        (Nat.mul_le_mul_right _ (Finset.card_le_univ _))).mono ?_
  rw [show Fintype.card (Str (width F)) = Fintype.card F by simp [card_word]]
  simp only [Fintype.card_prod, Fintype.card_fin, len_fun, len_F2, len_word]
  monomial_bound large

end Code
end RandomWiring.RandomMatrix
