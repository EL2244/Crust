import KRW.Inversion.Basic

/-! # Ciphertexts and puzzles (Definitions 9.1 and 9.2) -/

noncomputable section

namespace KRW

open Complexity Matrix

variable {Λ T : Type} [Fintype Λ] [Fintype T] [DecidableEq T] {l t : ℕ}

/-- A ciphertext `(Y, Z)`. The type `Λ` has `λ` elements, and `T` has `t`. -/
abbrev Ciphertext (Λ T : Type) : Type := Matrix Λ T F2 × Matrix T T F2

/-- `(Y, Z)` encrypts `μ` under the key `R` if `Z = R Y + μ I`. -/
def Encrypts (R : Matrix T Λ F2) (c : Ciphertext Λ T) (μ : F2) : Prop := c.2 = R * c.1 + μ • 1

/-- A random encryption of `μ` under a random key. -/
def encryption (l t : ℕ) (μ : F2) : Law (Ciphertext (Fin l) (Fin t)) :=
  law fun ω : Matrix (Fin t) (Fin l) F2 × Matrix (Fin l) (Fin t) F2 => (ω.2, ω.1 * ω.2 + μ • 1)

/-- A puzzle is a public key `(U, B)` and a ciphertext. -/
abbrev Puzzle (l t : ℕ) : Type := (UT l × Matrix (Fin t) (Fin l) F2) × Ciphertext (Fin l) (Fin t)

namespace Puzzle

/-- The secret key `B U⁻¹`. -/
def key (χ : Puzzle l t) : Matrix (Fin t) (Fin l) F2 := χ.1.2 * χ.1.1.1⁻¹

/-- The puzzle encrypts the bit `b`. -/
def Holds (χ : Puzzle l t) (b : Bool) : Prop := Encrypts χ.key χ.2 (toF2 b)

def Valid (χ : Puzzle l t) : Prop := ∃ b, χ.Holds b

/-- A puzzle encrypts at most one bit. -/
theorem Holds.unique {χ : Puzzle l t} {b c : Bool} (h : χ.Holds b) (h' : χ.Holds c) (ht : 0 < t) : b = c := by
  have same : (toF2 b • 1 : Matrix (Fin t) (Fin t) F2) = toF2 c • 1 := add_left_cancel (Eq.trans (Eq.symm h) h')
  have same : toF2 b = toF2 c := by simpa using congrFun₂ same ⟨0, ht⟩ ⟨0, ht⟩
  rw [Bool.eq_iff_iff, ← toF2_eq_one, same, toF2_eq_one]

theorem Holds.true_iff {χ : Puzzle l t} {b : Bool} (h : χ.Holds b) (ht : 0 < t) : χ.Holds true ↔ b = true :=
  ⟨fun h' => h.unique h' ht, fun e => e ▸ h⟩

/-! A puzzle is the same as its bits. -/

def ofBits (x : PuzzleBit l t → Bool) : Puzzle l t :=
  ((.ofBits fun p => x (.U p), .of fun r a => toF2 (x (.B r a))),
    .of fun a c => toF2 (x (.Y a c)), .of fun r c => toF2 (x (.Z r c)))

def toBits (χ : Puzzle l t) : PuzzleBit l t → Bool
  | .U p => χ.1.1.toBits p
  | .B r a => χ.1.2 r a = 1
  | .Y a c => χ.2.1 a c = 1
  | .Z r c => χ.2.2 r c = 1

theorem ofBits_toBits (χ : Puzzle l t) : ofBits χ.toBits = χ :=
  Prod.ext (Prod.ext χ.1.1.ofBits_toBits (Matrix.ext fun _ _ => toF2_decide _))
    (Prod.ext (Matrix.ext fun _ _ => toF2_decide _) (Matrix.ext fun _ _ => toF2_decide _))

theorem toBits_ofBits (x : PuzzleBit l t → Bool) : (ofBits x).toBits = x :=
  funext fun v => by cases v <;> simp [toBits, ofBits, UT.toBits_ofBits]

theorem isProj_ofBits : IsProj (ofBits (l := l) (t := t)) :=
  have part {m n : ℕ} (v : Fin m → Fin n → PuzzleBit l t) :
      IsProj fun x : PuzzleBit l t → Bool => Matrix.of fun i j => toF2 (x (v i j)) :=
    isProj_matrix fun i j => isProj_toF2 (.apply (v i j))
  ((UT.isProj_ofBits.comp (.pi fun _ => .apply _)).prodMk (part .B)).prodMk ((part .Y).prodMk (part .Z))

theorem isProj_toBits : IsProj (toBits (l := l) (t := t)) := .pi fun
  | .U p => (UT.isProj_toBits p).comp IsProj.id.fst.fst
  | .B r a => isProj_decide (isProj_entry IsProj.id.fst.snd r a)
  | .Y a c => isProj_decide (isProj_entry IsProj.id.snd.fst a c)
  | .Z r c => isProj_decide (isProj_entry IsProj.id.snd.snd r c)

theorem mem_recover (ht : 0 < t) {x : PuzzleBit l t → Bool} {b : Bool} : b ∈ recover l t x ↔ (ofBits x).Holds b :=
  ⟨fun ⟨valid, e⟩ => e ▸ valid.choose_spec, fun h => ⟨⟨b, h⟩, Holds.unique (χ := ofBits x) (Exists.choose_spec ⟨b, h⟩) h ht⟩⟩

theorem Holds.mem_recover {χ : Puzzle l t} {b : Bool} (h : χ.Holds b) (ht : 0 < t) : b ∈ recover l t χ.toBits := by
  rwa [Puzzle.mem_recover ht, ofBits_toBits]

end Puzzle

end KRW
