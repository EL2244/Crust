import RigidMatrices.Universal.Bitwise

/-!
# The network and the index, as constraints

A layer of the network chooses between two entries by a control bit, which is one more unknown. A bit of the index is
determined by how it behaves under flips, and by its value at the first position.
-/

noncomputable section

namespace RigidMatrices

open Position

variable {Γ : Type} [Context Γ] {p : Γ → Layout} {n w v : Γ → ℕ}

/-- `n` stacks, as one array whose entries are strings of `n` bits. -/
def strings {μ ν : ℕ} (n : ℕ) (X : ℕ → Stack μ ν) (x : Position μ ν) (t : Fin n) : Bool := X t x

theorem strings_surjective {μ ν n : ℕ} (Z : Position μ ν → Fin n → Bool) : ∃ X, strings n X = Z :=
  ⟨fun t x => if h : t < n then Z x ⟨t, h⟩ else false, by ext x t; simp [strings]⟩

theorem strings_inj {μ ν n : ℕ} {X Y : ℕ → Stack μ ν} : strings n X = strings n Y ↔ ∀ t : Fin n, X t = Y t := by
  simp only [funext_iff, strings]
  exact forall_comm

/-- One control bit at each position steers all the bits of a string. -/
theorem mixes_iff {P : Type} {n : ℕ} {U V Y : P → Fin n → Bool} :
    Mixes U V Y ↔ ∃ control : P → Bool, ∀ t x, Y x t = (control x && U x t || !control x && V x t) := by
  refine ⟨fun h => ⟨fun x => Y x = U x, fun t x => ?_⟩, fun ⟨control, h⟩ x => ?_⟩
  · by_cases first : Y x = U x
    · simp [first]
    · simp [first, congrFun ((h x).resolve_left first) t]
  · cases e : control x
    exacts [.inr (funext fun t => by simp [h, e]), .inl (funext fun t => by simp [h, e])]

namespace Expressible

variable (hp : Layout.Known p) {X Y : Γ → ℕ → ℕ}
include hp

/-- The network, for strings of `2 b` bits. Each layer takes one new unknown for each bit, and one for the control. -/
theorem connector (hX : Addresses X) (hY : Addresses Y) :
    Expressible (fun γ => (p γ).language) w v fun γ y => Connector Position.flip ((p γ).μ + 2 * (p γ).ν)
      (strings (2 * (p γ).b) fun t => y (X γ t)) (strings (2 * (p γ).b) fun t => y (Y γ t)) := by
  have ⟨_, _, _, _, _, _⟩ := hp
  have one {μ ν n} {P : (Position μ ν → Fin n → Bool) → Prop} : (∃ Z, P Z) ↔ ∃ X, P (strings n X) :=
    Function.Surjective.exists strings_surjective
  have many {μ ν n} {P : (ℕ → Position μ ν → Fin n → Bool) → Prop} :
      (∃ Z, P Z) ↔ ∃ X : ℕ → _, P fun i => strings n (X i) :=
    Function.Surjective.exists fun Z => ⟨_, funext fun i => (strings_surjective (Z i)).choose_spec⟩
  simp only [Connector, Butterfly, one, many, strings_inj, mixes_iff]
  simp only [strings]
  bitwise

end Expressible

/-- The matrix whose only one is at the first position. -/
def origin (ν : ℕ) : BitMatrix ν := .of fun u v => u.val = 0 ∧ v.val = 0

/-- Bit `t` of the index is zero at the first position, and it changes under the flip of bit `t` and under no other. -/
theorem index_bit_iff {μ ν t : ℕ} {X : Stack μ ν} :
    (∀ x, X x = (number x).testBit t) ↔
      (∀ x, (X x && Stack.single (origin ν) x) = false) ∧
        ∀ s < μ + 2 * ν, ∀ x, X (Position.flip s x) = (X x ^^ decide (s = t)) := by
  have first (x : Position μ ν) : Stack.single (origin ν) x = decide (x = ofNat 0) := by
    simp [Stack.single, origin, ofNat, Prod.ext_iff]
  have zero : number (ofNat 0 : Position μ ν) = 0 := number_ofNat (Nat.two_pow_pos _)
  have flips {s} (lt : s < μ + 2 * ν) (x : Position μ ν) :
      (number (Position.flip s x)).testBit t = ((number x).testBit t ^^ decide (s = t)) := by
    rw [number_flip lt, Nat.testBit_xor, Nat.testBit_two_pow]
  constructor
  · refine fun h => ⟨fun x => ?_, fun s lt x => by rw [h, h, flips lt]⟩
    by_cases e : x = ofNat 0 <;> simp [h, first, e, zero]
  · rintro ⟨start, steps⟩
    refine Position.induction (by simpa [first, zero] using start (ofNat 0)) fun s lt x e => ?_
    rw [steps s lt, flips lt, e]

end RigidMatrices
