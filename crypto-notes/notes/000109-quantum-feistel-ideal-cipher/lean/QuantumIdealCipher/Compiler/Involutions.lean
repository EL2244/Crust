import QuantumIdealCipher.TestCircuits.Frame

/-! # Steps that are their own inverses

The compiler uses only such steps, so a compiled circuit is undone by reading it backwards. There are three kinds of
linear step: an involution of the control values, adding some words to others, and exchanging two words. We say that a
circuit *links* two sketches if it leads from the first to the second, and backwards from the second to the first. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix
variable {σ : Shape} {C W V A B : Type} [Fintype W] [DecidableEq W] [AddCommGroup V] [Module F2 V] [Fintype A]
  [Fintype B]

/-- Permutes the control values by an involution. -/
def Step.permute (f : C → C) (h : Function.Involutive f) : Step C W := .linear ⟨f, f, h, h⟩ fun _ => 1

/-- Applies to the words an involution, given by its rows, that the control value selects. -/
def Step.involution (M : C → W → Form W) (h : ∀ c i, combine (M c) (M c i) = .reg i) : Step C W :=
  have square (c) : of (M c) * of (M c) = 1 := Matrix.ext fun i j => by
    simpa [combine_eq_sum, Matrix.mul_apply, Matrix.one_eq_pi_single, Form.reg] using congrFun (h c i) j
  .linear 1 fun c => ⟨of (M c), of (M c), square c, square c⟩

/-- The rows of the map that adds to each register `dst b` the sum `M b` of the registers `src`. -/
def additionRows (src : A → W) (dst : B → W) (M : B → Form A) (i : W) : Form W :=
  .reg i + ∑ b, if dst b = i then combine (fun a => Form.reg (src a)) (M b) else 0

theorem combine_additionRows (src : A → W) (dst : B → W) (M : B → Form A) (x : W → V) (i : W) :
    combine x (additionRows src dst M i) = x i + ∑ b, if dst b = i then combine (fun a => x (src a)) (M b) else 0 := by
  have substituted (b) := map_combine (fun a => Form.reg (src a)) (combine x) (M b)
  simp only [combine_reg] at substituted
  simp only [additionRows, map_add, combine_reg, map_sum, apply_ite (combine x), substituted, map_zero]

/-- Adds sums of the registers `src` to the registers `dst`. -/
def Step.addition (src : A → W) (dst : B → W) (apart : ∀ a b, dst b ≠ src a) (M : C → B → Form A) : Step C W :=
  .involution (fun c => additionRows src dst (M c)) fun c i => by
    have unchanged (a) : additionRows src dst (M c) (src a) = .reg (src a) := by simp [additionRows, apart]
    simp only [combine_additionRows, unchanged]
    exact add_add_cancel_right _ _

/-- Exchanges the register `i` with a register that the control value selects. -/
def Step.exchange (i : W) (j : C → W) : Step C W :=
  .involution (fun c k => .reg (Equiv.swap i (j c) k)) fun c k => by simp

/-- Each named word after an addition is the sum of the old words that its row chooses. -/
theorem sums_additionRows {src : A → W} {dst : B → W} {M : B → Form A} {x y : W → Option V} {u : A → V} {v : B → V}
    (injective : Function.Injective dst) (source : ∀ a, x (src a) = some (u a)) (before : ∀ b, x (dst b) = some (v b))
    (after : ∀ b, y (dst b) = some (v b + combine u (M b))) (others : ∀ i, y i = x i ∨ ∃ b, dst b = i) (i : W) (w : V)
    (hi : y i = some w) : Sums x (additionRows src dst M i) w := by
  classical
  by_cases target : ∃ b, dst b = i
  · obtain ⟨b, rfl⟩ := target
    obtain rfl := Option.some.inj ((after b).symm.trans hi)
    simp only [additionRows, injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact (Sums.reg (before b)).add (.sum _ fun a _ => (Sums.reg (source a)).smul _)
  · simpa [additionRows, not_exists.1 target] using Sums.reg (((others i).resolve_right target).symm.trans hi)

namespace OracleCircuit
variable (O : Oracle σ V) (K : Submodule F2 V)

/-- The circuit takes `s` to `t`, and the same circuit read backwards takes `t` to `s`. -/
def Links (T : OracleCircuit σ C W) (s t : Sketch (σ.Request × C) (σ.Port ⊕ W) V) : Prop :=
  T.Moves O K s t ∧ Moves O K T.reverse t s

namespace Links
variable {O K} {T T' : OracleCircuit σ C W} {s m t : Sketch (σ.Request × C) (σ.Port ⊕ W) V} {c : σ.Request × C}
  {x y : σ.Port ⊕ W → Option V}

/-- Two sketches that describe the same states, with the same entries held by the oracle. -/
theorem nil (held : O.held (K ⊔ namedSpan t.2) = O.held (K ⊔ namedSpan s.2))
    (known : s.known (K ⊔ spanOf (O.held (K ⊔ namedSpan t.2))) = t.known (K ⊔ spanOf (O.held (K ⊔ namedSpan t.2)))) :
    Links O K [] s t :=
  ⟨.steps (T := []) (held ▸ known) held, .steps (T := []) known.symm held.symm⟩

theorem refl (s : Sketch (σ.Request × C) (σ.Port ⊕ W) V) : Links O K [] s s := nil rfl rfl

theorem append (h : T.Links O K s m) (h' : T'.Links O K m t) : (T ++ T').Links O K s t :=
  ⟨h.1.append h'.1, List.reverse_append ▸ h'.2.append h.2⟩

theorem cons {S} (h : Links O K [S] s m) (h' : T.Links O K m t) : Links O K (S :: T) s t := h.append h'

theorem reverse (h : T.Links O K s t) : Links O K T.reverse t s := ⟨h.2, (List.reverse_reverse T).symm ▸ h.1⟩

theorem cast (h : T.Links O K s m) (e : m = t) : T.Links O K s t := e ▸ h

/-- One step that does not change the span of the named words. -/
theorem single {S} (span : namedSpan t.2 = namedSpan s.2)
    (forward : TestCircuit.Moves [S] (K ⊔ spanOf (O.held (K ⊔ namedSpan s.2))) s t)
    (backward : TestCircuit.Moves [S] (K ⊔ spanOf (O.held (K ⊔ namedSpan t.2))) t s) : Links O K [some S] s t :=
  ⟨.steps forward (by rw [span]), .steps backward (by rw [span])⟩

theorem permute (f : σ.Request × C → σ.Request × C) (h : Function.Involutive f) :
    Links O K [some (.permute f h)] (c, x) (f c, x) := by
  have step (K' : Submodule F2 V) (c) : TestCircuit.Moves [.permute f h] K' (c, x) (f c, x) :=
    Prod.ext rfl (funext fun a => congrArg (knowledge K' x) (vecMul_one a))
  exact single rfl (step _ c) (by simpa only [h c] using step _ (f c))

theorem involution {M : σ.Request × C → σ.Port ⊕ W → Form (σ.Port ⊕ W)} (h)
    (forward : ∀ i v, y i = some v → Sums x (M c i) v) (backward : ∀ i v, x i = some v → Sums y (M c i) v) :
    Links O K [some (.involution M h)] (c, x) (c, y) := by
  refine single (le_antisymm ?_ ?_) (.linear 1 forward backward) (.linear 1 backward forward)
  · exact namedSpan_le.2 fun i v named => mem_namedSpan_iff.2 ⟨_, forward i v named⟩
  · exact namedSpan_le.2 fun i v named => mem_namedSpan_iff.2 ⟨_, backward i v named⟩

theorem exchange (i : σ.Port ⊕ W) (j : σ.Request × C → σ.Port ⊕ W) :
    Links O K [some (.exchange i j)] (c, x) (c, fun k => x (Equiv.swap i (j c) k)) :=
  involution _ (fun _ _ named => .reg named) fun _ _ named => .reg (by simpa using named)

theorem addition {src : A → σ.Port ⊕ W} {dst : B → σ.Port ⊕ W} {apart} {M : σ.Request × C → B → Form A} (u : A → V)
    (v : B → V) (injective : Function.Injective dst) (source : ∀ a, x (src a) = some (u a))
    (before : ∀ b, x (dst b) = some (v b)) (after : ∀ b, y (dst b) = some (v b + combine u (M c b)))
    (others : ∀ i, y i = x i ∨ ∃ b, dst b = i) : Links O K [some (.addition src dst apart M)] (c, x) (c, y) := by
  have source' (a) : y (src a) = some (u a) := ((others _).resolve_right (not_exists.2 (apart a))).trans (source a)
  exact involution _ (sums_additionRows injective source before after others)
    (sums_additionRows injective source' after (fun b => by rw [before, add_add_cancel_right])
      fun i => (others i).imp_left Eq.symm)

end Links
end OracleCircuit
end QuantumIdealCipher
