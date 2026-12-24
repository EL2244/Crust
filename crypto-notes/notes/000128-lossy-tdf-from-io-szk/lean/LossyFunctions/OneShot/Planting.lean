import LossyFunctions.OneShot.Partners
import LossyFunctions.OneShot.Programs

/-!
# Planting the claw-free function in the three programs

Fix the extra syndrome `α`. Three changes turn the programs into ones that call the claw-free function `F` and have no
use for its keys. The name of `h` is made from `F h`. An input is replaced by its partner when its position has
`J ⬝ᵥ α = 1`. And each coset is shifted so that its points carry the input itself, from which the second program can
read it. This file has the algebra.
-/

noncomputable section
namespace LossyFunctions.OneShot
open Complexity Cryptography Function Matrix

section
variable {X Y : Type} [DecidableEq Y] {e e' : X → Y} {d d' : Y → X}

/-- Exchanges `e x` with `e' x` for every `x`, given left inverses of the two maps. -/
def exchange (e e' : X → Y) (d d' : Y → X) (y : Y) : Y :=
  if e (d y) = y then e' (d y) else if e' (d' y) = y then e (d' y) else y

theorem exchange_left (h : LeftInverse d e) (x : X) : exchange e e' d d' (e x) = e' x := by simp [exchange, h x]

theorem exchange_involutive (h : LeftInverse d e) (h' : LeftInverse d' e') (apart : ∀ x x', e x ≠ e' x') :
    Involutive (exchange e e' d d') := by
  have back (x) : exchange e e' d d' (e' x) = e x := by simp [exchange, h' x, apart]
  intro y
  by_cases first : e (d y) = y
  · rw [← first, exchange_left h, back]
  by_cases second : e' (d' y) = y
  · rw [← second, back, exchange_left h]
  simp [exchange, first, second]

end

variable {n N : ℕ}

/-- The programs after the three changes. -/
def planted (F : Str (n + 1) → Str N) (α : Str n) (π : Equiv.Perm (Point n)) (σ : Equiv.Perm (Str (N + 1 + 1)))
    (cosets : Str (N + 1 + 1) → Coset n) : Table (N + 1 + 1) (n + (n + 1)) :=
  table
    (fun x =>
      let J := left (π x)
      let z := right (π x)
      let y := σ.symm (Fin.cons 1 (Fin.cons (z 0 + J ⬝ᵥ α) (F z) : Str (N + 1)))
      Fin.append y (Fin.append J ((cosets y).value J + z)))
    (fun s => π.symm (Fin.append (left (right s)) ((cosets (left s)).value (left (right s)) + right (right s))))
    (Orthogonal cosets (· = α))

/-- If the two halves of `F` have disjoint images, then the name determines `J ⬝ᵥ α`. -/
theorem difference_planted {F : Str (n + 1) → Str N} (disjoint : ∀ z z', F z = F z' → z 0 = z' 0) (α π σ cosets x) :
    difference (planted F α π σ cosets) x ⬝ᵥ α = 0 := by
  unfold difference
  split_ifs with same
  · simp only [planted, forward_table, left_append, right_append, σ.symm.injective.eq_iff, Fin.cons_inj, true_and]
      at same ⊢
    rw [disjoint _ _ same.2] at same
    rw [add_dotProduct, add_left_cancel same.1, LinearBits.add_self]
  · simp

/-- The length of a name. It leaves room for an output of the claw-free function and two more bits. -/
abbrev nameLength (n : ℕ) : ℕ := clawLength n + 1 + 1

variable (P : PermutableFamily) (n k : ℕ) (K : (Str k × Str k) × Str k) (α : Str n) (π : Equiv.Perm (Point n))
  (σ : Equiv.Perm (Str (nameLength n))) (cosets : Str (nameLength n) → Coset n)

/-- What takes the place of the padded string. -/
def label (h : Str (n + 1)) : Str (nameLength n) :=
  Fin.cons 1 (Fin.cons (h 0) (clawProgram P false n k K h) : Str (clawLength n + 1))

/-- The keys recover `h` from its label. -/
def unlabel (y : Str (nameLength n)) : Str (n + 1) :=
  preimage P n k K ((Fin.tail y : Str (clawLength n + 1)) 0) (Fin.tail (Fin.tail y : Str (clawLength n + 1)))

/-- The first change. -/
def relabel (y : Str (nameLength n)) : Str (nameLength n) :=
  exchange (pad (clawLength n + 1)) (label P n k K) (unpad n) (unlabel P n k K) y

/-- The programs after the first change. -/
def labelled : Table (nameLength n) (n + (n + 1)) :=
  programs (fun x => π x) (fun x => π.symm x) (fun h => σ.symm (label P n k K h)) (fun y => unlabel P n k K (σ y))
    cosets (· = α)

/-- The second change. -/
def turnWhen (x : Point n) : Point n := Fin.append (left x) (turn P n k K (left x ⬝ᵥ α) (right x))

/-- The programs after the second change. -/
def turned : Table (nameLength n) (n + (n + 1)) :=
  programs (fun x => turnWhen P n k K α (π x)) (fun x => π.symm (turnWhen P n k K α x))
    (fun h => σ.symm (label P n k K h)) (fun y => unlabel P n k K (σ y)) cosets (· = α)

/-- The third change: what is added to the coset that belongs to `h`. -/
def shift (h : Str (n + 1)) : Coset n := (h, fun j => α j • (h + turn P n k K 1 h))

variable {P n k K}

theorem unpad_pad : LeftInverse (unpad n) (pad (clawLength n + 1)) := fun h => by
  simp [unpad, pad, fit_fit (.inl ((succ_le_clawLength n).trans (Nat.le_succ _)))]

theorem wellFormed_reference : WellFormed (reference π σ cosets fun _ => False) :=
  ⟨π, fun h => σ.symm (pad _ h), fun y => unpad n (σ y), cosets, fun h => by simp [unpad_pad h], rfl⟩

theorem unlabel_label : LeftInverse (unlabel P n k K) (label P n k K) := fun h => by
  simp only [unlabel, label, Fin.tail_cons, Fin.cons_zero, preimage_clawProgram]

theorem relabel_involutive : Involutive (relabel P n k K) :=
  exchange_involutive unpad_pad unlabel_label (by simp [pad, label])

theorem turnWhen_involutive : Involutive (turnWhen P n k K α) := fun x => by simp [turnWhen]

/-- After the first change the names are made from labels. -/
theorem programs_relabel :
    programs (fun x => π x) (fun x => π.symm x) (fun h => σ.symm (relabel P n k K (pad _ h)))
      (fun y => unpad n (relabel P n k K (σ y))) cosets (· = α) = labelled P n k K α π σ cosets := by
  have moves (h) : relabel P n k K (pad _ h) = label P n k K h := exchange_left unpad_pad h
  simp only [moves]
  refine table_congr (leftInverse_programs (name := fun h => σ.symm (label P n k K h))
    (unname := fun y => unpad n (relabel P n k K (σ y))) π.symm_apply_apply (fun h => ?_) cosets)
    (leftInverse_programs (name := fun h => σ.symm (label P n k K h)) (unname := fun y => unlabel P n k K (σ y))
      π.symm_apply_apply (fun h => by simp [unlabel_label h]) cosets) rfl rfl
  simp only [Equiv.apply_symm_apply, ← moves, relabel_involutive _, unpad_pad h]

theorem value_add_shift (c : Coset n) (J : Str n) (h : Str (n + 1)) :
    Coset.value (c + shift P n k K α h) J = c.value J + turn P n k K (J ⬝ᵥ α) h := by
  have : turn P n k K (J ⬝ᵥ α) h = h + (J ⬝ᵥ α) • (h + turn P n k K 1 h) := by
    rcases F2.eq_zero_or_one (J ⬝ᵥ α) with e | e <;> rw [e]
    · rw [turn_zero, zero_smul, add_zero]
    · rw [one_smul, LinearBits.add_add_cancel_left]
  rw [this, shift]
  generalize h + turn P n k K 1 h = d
  simp only [Coset.value, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add, Finset.sum_add_distrib, dotProduct,
    Finset.sum_smul, mul_smul]
  exact add_add_add_comm _ _ _ _

/-- The shift adds a multiple of `α` to a syndrome, which the bloated third program cannot see. -/
theorem orthogonal_add_shift (h : Str (nameLength n) → Str (n + 1)) :
    Orthogonal (fun y => cosets y + shift P n k K α (h y)) (· = α) = Orthogonal cosets (· = α) := by
  have key (c : Coset n) (h v) : ∃ b : F2, Coset.syndrome (c + shift P n k K α h) v = c.syndrome v + b • α := by
    rw [shift]
    generalize h + turn P n k K 1 h = d
    exact ⟨d ⬝ᵥ right v, funext fun j => by simp [Coset.syndrome, add_assoc, mul_comm]⟩
  funext s
  obtain ⟨b, e⟩ := key (cosets (left s)) (h (left s)) (right s)
  simp only [Orthogonal, e]
  rcases F2.eq_zero_or_one b with rfl | rfl
  · simp
  · simp [LinearBits.add_eq_zero, or_comm]

/-- After all three changes, the programs use the claw-free function only in the forward direction. -/
theorem turned_add_shift :
    turned P n k K α π σ (fun y => cosets y + shift P n k K α (unlabel P n k K (σ y))) =
      planted (clawProgram P false n k K) α π σ cosets := by
  have inverse := leftInverse_programs (mix := fun x => turnWhen P n k K α (π x))
    (unmix := fun x => π.symm (turnWhen P n k K α x)) (name := fun h => σ.symm (label P n k K h))
    (unname := fun y => unlabel P n k K (σ y)) (fun x => by simp [turnWhen_involutive α _])
    (fun h => by simp [unlabel_label h]) fun y => cosets y + shift P n k K α (unlabel P n k K (σ y))
  refine table_congr inverse (fun x => by simp [LinearBits.add_add_cancel_left]) (funext fun x => ?_)
    (orthogonal_add_shift α cosets _)
  simp only [pointOf, turnWhen, left_append, right_append, Equiv.apply_symm_apply, unlabel_label _, value_add_shift,
    turn_turn]
  simp only [label, turn_apply_zero, clawProgram_turn]

end LossyFunctions.OneShot
