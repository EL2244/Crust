import OneWayToHiding.Memory.LookUps

/-! # The gates of the paper come in three shapes

NOT and CNOT are Toffoli gates with constant controls, and a plain reflection is a controlled one. All are their own inverses. -/

noncomputable section
namespace OneWayToHiding.Memory
open Matrix Shared.Quantum Function
variable {a b : ℕ} {Q : Type}

/-- The bit that a look-up brings to the bench, in her basis state `z`. -/
def Source.value (z : Q → Bool) : Source Q → Bool
  | .stay => false
  | .one => true
  | .hers q => z q

theorem Source.value_update [DecidableEq Q] {s : Source Q} {t : Q} (h : s ≠ .hers t) (z : Q → Bool) (v : Bool) :
    s.value (update z t v) = s.value z := by
  cases s
  exacts [rfl, rfl, update_of_ne (fun e => h (congrArg _ e)) _ _]

variable [Fintype Q] [DecidableEq Q] {u : ℝ} {array : Access Q}

/-- The operators of an attacker with the reflection `u` and the memory access `array`, and the identity. -/
inductive Shape (u : ℝ) (array : Access Q) : Op (Q → Bool) → Prop
  | idle : Shape u array 1
  | toffoli (t : Q) (c₁ c₂ : Source Q) : c₁ ≠ .hers t → c₂ ≠ .hers t → (∀ q, c₁ = .hers q → c₂ ≠ .hers q) →
    Shape u array (controlledOn t (fun z => c₁.value z && c₂.value z) (basisMap not))
  | turn (t : Q) (c : Source Q) : c ≠ .hers t → Shape u array (controlledOn t (fun z => c.value z) (reflection u))
  | access : Shape u array (basisMap array.apply)

theorem Shape.conjTranspose {U : Op (Q → Bool)} (h : Shape u array U) : Uᴴ = U := by
  cases h with
  | idle => exact conjTranspose_one
  | toffoli t c₁ c₂ h₁ h₂ =>
    exact conjTranspose_controlledOn (fun z v => by rw [Source.value_update h₁, Source.value_update h₂])
      (conjTranspose_basisMap_of_involutive Bool.not_not)
  | turn t c h => exact conjTranspose_controlledOn (Source.value_update h) (conjTranspose_reflection u)
  | access => exact conjTranspose_basisMap_of_involutive array.apply_involutive

theorem shape_of_gate {G : Set QGate} (g : PlacedGate G Q) (h : g.gate ∈ reflectionGates u) : Shape u array g.op := by
  obtain ⟨gate, mem, w⟩ := g
  have flips (t : Q) (c₁ c₂ : Source Q) (h₁ : c₁ ≠ .hers t) (h₂ : c₂ ≠ .hers t) (apart : ∀ q, c₁ = .hers q → c₂ ≠ .hers q) :
      Shape u array (basisMap fun z => update z t (xor (z t) (c₁.value z && c₂.value z))) := by
    have shape : Shape u array _ := .toffoli t c₁ c₂ h₁ h₂ apart
    rwa [controlledOn_not fun z v => by rw [Source.value_update h₁, Source.value_update h₂]] at shape
  have turns {k : ℕ} (w : Fin k ↪ Q) (t : Fin k) (f : Bits k → Bool) {M : Op (Bits k)}
      (hM : ∀ y x, M y x = ∑ v, if x = update y t v then (if f y then reflection u else 1) (y t) v else 0)
      (shape : Shape u array (controlledOn (w t) (fun z => f (z ∘ w)) (reflection u))) : Shape u array (onWires w M) := by
    rwa [show M = controlledOn t f (reflection u) from Matrix.ext hM, onWires_controlledOn]
  have ne {i j : Fin gate.arity} (h : i ≠ j) : Source.hers (w i) ≠ .hers (w j) := fun e => h (w.injective (Source.hers.inj e))
  simp only [reflectionGates, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [PlacedGate.op, onWires_not]
    simpa [Source.value] using flips (w 0) .one .one nofun nofun nofun
  · rw [PlacedGate.op, onWires_cnot]
    exact flips (w 1) .one (.hers (w 0)) nofun (ne (by decide)) nofun
  · rw [PlacedGate.op, onWires_toffoli]
    exact flips (w 2) (.hers (w 0)) (.hers (w 1)) (ne (by decide)) (ne (by decide)) fun _ e => e ▸ ne (by decide)
  · refine turns (k := 1) w 0 (fun _ => true) (fun y x => ?_) (.turn _ .one nofun)
    cases hx : x 0 <;> simp [funext_iff, Fin.forall_fin_one, hx]
  · refine turns (k := 2) w 1 (· 0) (fun y x => ?_) (.turn _ (.hers (w (0 : Fin 2))) (ne (by decide : (0 : Fin 2) ≠ 1)))
    show (if y 0 = x 0 then (if y 0 then reflection u else 1) (y 1) (x 1) else 0) = _
    cases hx : x 1 <;> cases hx' : x 0 <;> cases hy : y 0 <;> simp [funext_iff, Fin.forall_fin_two, hx, hx', hy]

end OneWayToHiding.Memory
