import ThreeXors.Background.Circuits.ValuesOfLayeredCircuits
import ThreeXors.ThreeObjects.HintProblem.ReductionsBetweenHintProblems
import Foundations.Bridge.PolySize
import Foundations.Circuit.Local
import Foundations.Math.Fold
import Foundations.Math.Log2
import Foundations.Math.Loss
import Foundations.Math.Rank
import Foundations.Notions.EveryLength
import Foundations.PolyTime.Bits.LinearHash
import Foundations.PolyTime.Bits.Padding
import Foundations.PolyTime.Bridge.FormulaProgram
import Foundations.PolyTime.Circuit.RichAdvice
import Foundations.PolyTime.Machine.Circuit
import Foundations.Prob.Beside
import Foundations.Prob.Guess
import Foundations.Prob.HashGiven
import Foundations.Prob.Queries
import Foundations.Prob.SharedCirc
import Foundations.Prob.Stream
import Foundations.Prob.XorLemma

/-! # Giving a layered circuit a prescribed shape

The schemes depend on the index sets of the layered circuits, so these sets must be known in advance (Definition 16.12).
In place of Lemma 16.13, we show that any layered circuit can be enlarged to prescribed sets of public bits, inputs and
wires, a prescribed depth, and prescribed wires for its inputs and outputs (`exists_padded`). This does not make its
hint problem any easier (`exists_padded_labels`). -/

open scoped Classical

noncomputable section

open Function

namespace Pke.Keys

/-- Adding hidden bits with a constant label does not make a hint problem easier. The reduction sets the new bits to 0
and fills in their labels itself. -/
theorem Solved.of_extend {R R' I I' P : Type} [Bits R] [Bits R'] [Finite I] [Finite I'] [Bits P] [Finite P] [Nonempty P]
    {φ : R × (I → F2) → I → P} {φ' : R' × (I' → F2) → I' → P} {v₀ : I} {Z : ℕ} {η : ℝ} {r : R → R'} (hr : IsProj r)
    {e : I → I'} (he : e.Injective) (p₀ : P)
    (eq : ∀ ρ c, φ' (r ρ, extend e c 0) = extend e (φ (ρ, c)) fun _ => p₀) (h : Solved φ' (e v₀) Z η) :
    Solved φ v₀ Z η := by
  have := h.of_reduction (φ := φ) (v₀ := v₀) (Ω := I' → F2 → P) (Ξ := Unit) (T := 0) (ε := 0) le_rfl
    (M := fun ω p => (r p.1, extend e p.2 (plant₂ (fun _ => p₀) 0 ω))) (fun _ => IsProj.hasCirc (by fun_prop))
    fun ρ c => ⟨fun _ => (r ρ, extend e c 0), fun _ => he.extend_apply .., .of_eq ?_⟩
  · simpa using this
  · let put (u : I' → F2 → P) := (r ρ, plant₂ (φ' (r ρ, extend e c 0)) (extend e c 0) u)
    refine Eq.trans ?_ ((law_comp (law_extend he) put).trans (law_snd put).symm)
    refine law_congr fun p => Prod.ext rfl (funext₂ fun i b => ?_)
    by_cases hi : ∃ a, e a = i
    · obtain ⟨a, rfl⟩ := hi
      simp only [put, eq, plant₂, he.extend_apply]
    · simp only [put, eq, plant₂, extend_apply' _ _ _ hi]

end Pke.Keys

namespace Pke.BiasedNoise.Layered

open Finset

variable {Q I W Q' I' W' : Type} (Γ : Layered Q I W)

/-- The same circuit on larger index sets. The new wires read the inputs `idle` at level 0 and are zero above it. -/
noncomputable def widen (q : Q → Q') (i : I → I') (idle : W' → I') (ι : W → W') : Layered Q' I' W' where
  inp := extend ι (fun w => i (Γ.inp w)) idle
  coef e := extend ι (fun w => extend (Option.map ι) (fun a => extend (Option.map ι)
    (fun b => (Γ.coef e w a b).map q id) fun _ => .inr 0) fun _ _ => .inr 0) fun _ _ _ => .inr 0

open Classical in
/-- Coefficients making a wire either a copy of the wire `s` one level down or zero. -/
noncomputable def copy (s a b : Option W) : Q ⊕ F2 := .inr (if a ≠ none ∧ a = s ∧ b = none then 1 else 0)

/-- Insert a new first level: level 0 reads `inp`, and the wire `w` of level 1 is a copy of the wire `src w`
of level 0. -/
noncomputable def reroute (inp : W → I) (src : W → W) : Layered Q I W where
  inp := inp
  coef
    | 0, w => copy (some (src w))
    | l + 1, w => Γ.coef l w

/-- At level `e + 1` the wire `w` is a copy of the wire `sel w` of level `e`, or zero; each higher level
repeats the one below it. -/
noncomputable def delay (e : ℕ) (sel : W → Option W) : Layered Q I W where
  inp := Γ.inp
  coef l w := if l < e then Γ.coef l w else copy (if l = e then sel w else some w)

variable [Fintype W] [Fintype W']

/-- The old wires keep their values in the wider circuit. -/
theorem val_widen (q : Q → Q') (i : I → I') (idle : W' → I') {ι : W → W'} (hι : ι.Injective) (ρ : Q' → F2)
    (c : I' → F2) (e : ℕ) (w : W) :
    (Γ.widen q i idle ι).val ρ c e (ι w) = Γ.val (fun x => ρ (q x)) (fun x => c (i x)) e w := by
  have inj := Option.map_injective hι
  induction e generalizing w with
  | zero => simp only [val_zero, widen, hι.extend_apply]
  | succ e ih =>
    have opt (a) : (Γ.widen q i idle ι).optVal ρ c e (a.map ι) =
        Γ.optVal (fun x => ρ (q x)) (fun x => c (i x)) e a := by
      cases a
      exacts [rfl, ih _]
    rw [val_succ, val_succ]
    refine (Fintype.sum_of_injective _ inj _ _ (fun a ha => sum_eq_zero fun b _ => ?_) fun a =>
      Fintype.sum_of_injective _ inj _ _ (fun b hb => ?_) fun b => ?_).symm
    · simp [coefVal, widen, hι.extend_apply, extend_apply' _ _ _ ha]
    · simp [coefVal, widen, hι.extend_apply, inj.extend_apply, extend_apply' _ _ _ hb]
    · rw [opt, opt]
      simp only [coefVal, widen, hι.extend_apply, inj.extend_apply]
      cases Γ.coef e w a b <;> rfl

variable (ρ : Q → F2) (c : I → F2)

/-- A wire with the coefficients `copy s` has the value of `s` one level down. -/
theorem val_copy {l : ℕ} {w : W} {s : Option W} (h : Γ.coef l w = copy s) :
    Γ.val ρ c (l + 1) w = s.elim 0 (Γ.val ρ c l) := by
  simp only [val_succ, coefVal, h, copy]
  rw [Fintype.sum_eq_single s fun a ha => by simp [ha], Fintype.sum_eq_single none fun b hb => by simp [hb]]
  cases s <;> simp

/-- After rerouting, every value appears one level later. -/
theorem val_reroute {inp : W → I} {src : W → W} (h : ∀ w, inp (src w) = Γ.inp w) (l : ℕ) :
    (Γ.reroute inp src).val ρ c (l + 1) = Γ.val ρ c l := by
  induction l with
  | zero => exact funext fun w => (val_copy _ ρ c (s := some (src w)) rfl).trans (congrArg c (h w))
  | succ l ih =>
    funext w
    rw [val_succ, val_succ]
    simp only [optVal, ih]
    rfl

variable (e : ℕ) (sel : W → Option W)

/-- Delaying does not change the levels up to `e`. -/
theorem val_delay_of_le {l : ℕ} (h : l ≤ e) : (Γ.delay e sel).val ρ c l = Γ.val ρ c l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    funext w
    simp only [val_succ, optVal, ih (Nat.le_of_succ_le h)]
    simp only [coefVal, delay, Nat.lt_of_succ_le h, ite_true]

/-- Every level above `e` holds the selected values of level `e`. -/
theorem val_delay {l : ℕ} (h : e < l) (w : W) : (Γ.delay e sel).val ρ c l w = (sel w).elim 0 (Γ.val ρ c e) := by
  induction l, h using Nat.le_induction with
  | base => rw [val_copy _ ρ c (s := sel w) (by simp [delay]), val_delay_of_le _ _ _ _ _ le_rfl]
  | succ l h ih =>
    have lt : e < l := h
    exact (val_copy _ ρ c (s := some w) (by simp [delay, lt.ne', lt.not_gt])).trans ih

/-- A circuit of depth `e` fits into any shape with at least as many wires and two more levels, if every input is read
at level 0. Each wire of the last level carries the output that `sel` chooses for it, or zero. -/
theorem exists_padded (q : Q → Q') (i : I → I') {inp : W' → I'} (onto : inp.Surjective)
    (wires : Fintype.card W ≤ Fintype.card W') {e e' : ℕ} (deep : e + 2 ≤ e') (sel : W' → Option W) :
    ∃ Γ' : Layered Q' I' W', Γ'.inp = inp ∧ ∀ (ρ : Q' → F2) (c : I' → F2) (w : W'),
      Γ'.val ρ c e' w = (sel w).elim 0 (Γ.val (fun x => ρ (q x)) (fun x => c (i x)) e) := by
  obtain ⟨ι⟩ := Embedding.nonempty_of_card_le wires
  choose src hsrc using fun w => onto ((Γ.widen q i inp ι).inp w)
  refine ⟨((Γ.widen q i inp ι).reroute inp src).delay (e + 1) fun w => (sel w).map ι, rfl, fun ρ c w => ?_⟩
  rw [val_delay _ _ _ _ _ deep, val_reroute _ _ _ hsrc]
  cases sel w
  exacts [rfl, Γ.val_widen q i inp ι.injective ..]

end Pke.BiasedNoise.Layered

namespace Pke.IndependentFactors

open Filter Notions Pke.Keys Pke.BiasedNoise

/-- A label circuit fits into any larger shape, with prescribed output wires and a prescribed position of the bit to be
found. A solver for the new hint problem gives one for the old, with the same size and advantage. -/
theorem exists_padded_labels {r v w e r' v' w' e' : ℕ} {O : Type} [Finite O] (Γ : Layered (Fin r) (Fin v) (Fin w))
    (out : Fin v → O → Fin w) (v₀ : Fin v) {inp : Fin w' → Fin v'} {out' : Fin v' → O → Fin w'} (v₀' : Fin v')
    (hr : r ≤ r') (hv : v ≤ v') (hw : w ≤ w') (he : e + 2 ≤ e') (onto : inp.Surjective)
    (inj : (uncurry out').Injective) : ∃ Γ' : Layered (Fin r') (Fin v') (Fin w'), Γ'.inp = inp ∧ ∀ Z η,
      Solved (fun (p : V r' × V v') i o => Γ'.val p.1 p.2 e' (out' i o)) v₀' Z η →
      Solved (fun (p : V r × V v) i o => Γ.val p.1 p.2 e (out i o)) v₀ Z η := by
  obtain ⟨ι, hι, rfl⟩ : ∃ ι : Fin v → Fin v', ι.Injective ∧ ι v₀ = v₀' :=
    ⟨fun i => Equiv.swap (v₀.castLE hv) v₀' (i.castLE hv), (Equiv.injective _).comp (Fin.castLE_injective hv),
      Equiv.swap_apply_left ..⟩
  have hq := Fin.castLE_injective hr
  obtain ⟨Γ', first, val⟩ := Γ.exists_padded (Fin.castLE hr) ι onto (by simpa using hw) he
    (extend (uncurry out') (fun p => extend ι (fun i => some (out i p.2)) (fun _ => none) p.1) fun _ => none)
  refine ⟨Γ', first, fun Z η =>
    .of_extend (r := fun ρ => extend (Fin.castLE hr) ρ 0) (by fun_prop) hι 0 fun ρ c => ?_⟩
  funext i o
  rw [val, show out' i o = uncurry out' (i, o) from rfl, inj.extend_apply]
  by_cases hi : ∃ a, ι a = i
  · obtain ⟨a, rfl⟩ := hi
    simp only [hι.extend_apply, hq.extend_apply, Option.elim_some]
  · simp only [extend_apply' _ _ _ hi, Option.elim_none, Pi.zero_apply]

/-- Level 0 in Definition 16.12: the wire x reads the input x modulo the number of inputs. -/
def cyclicInput {v w : ℕ} (pos : 0 < v) (x : Fin w) : Fin v := ⟨x % v, Nat.mod_lt _ pos⟩

theorem cyclicInput_surjective {v w : ℕ} (pos : 0 < v) (h : v ≤ w) : (cyclicInput (w := w) pos).Surjective :=
  fun i => ⟨i.castLE h, Fin.ext (Nat.mod_eq_of_lt i.2)⟩

/-- The output wires in Definition 16.12: the bits of all labels, in order, are on the first wires. -/
def firstWires {v R κ w : ℕ} (h : v * (R * κ) ≤ w) (i : Fin v) (o : Fin R × Fin κ) : Fin w :=
  (finProdFinEquiv (i, finProdFinEquiv o)).castLE h

theorem firstWires_injective {v R κ w : ℕ} (h : v * (R * κ) ≤ w) : (uncurry (firstWires h)).Injective :=
  (Fin.castLE_injective h).comp (finProdFinEquiv.injective.comp (injective_id.prodMap finProdFinEquiv.injective))

end Pke.IndependentFactors
