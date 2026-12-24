import Vrf.Transparency.Main.Labels
import Vrf.Transparency.Main.Move
import Vrf.Transparency.Main.Simulator
import Vrf.Math.GF
/-! # Witnesses for Lemma 1, Lemma 2 and section 6 -/
noncomputable section
namespace Vrf.Transparency.Witness
open Common Finset Theft
open scoped Classical

/-! ## Lemma 1 -/
/-- An audit with one moved entry passes. -/
example : SameLeaves (fun y : ZMod 2 => if y = 0 then some 7 else none) (fun y => if y = 1 then some 7 else none) [(0, 1)] :=
  ⟨by decide, by decide, by decide⟩
/-- **A false parity bit.** If the row is read from a generation that is not odd, an accepted row does not keep the input. -/
theorem false_parity {F : Type} [Field F] (w : Fˣ) (h : (w : F) * w ≠ 1) :
    let E : Unit → Equiv.Perm F := fun _ => w.mulLeft
    let g : Gen Unit F := ⟨false, (), 1, 0⟩
    ¬ Keeps (label E g) (label E g) (Row E g g) := by
  intro E g k
  have := (k w (w * (w * w)) (by simp [Row, E, g, gamma, delta]) 1).1 (by simp [label, E, g])
  simp [label, E, g] at this
  exact h this
example : ∃ w : (Math.Gf 8)ˣ, (w : Math.Gf 8) * w ≠ 1 := ⟨.mk0 (Math.Gf.ofWord 2) (by decide +kernel), by
  show Math.Gf.ofWord 2 * Math.Gf.ofWord 2 ≠ (1 : Math.Gf 8); decide +kernel⟩

/-! ## Section 6 -/
theorem stay_eq {U Y : Type} [Fintype U] [Nonempty U] (old : U → Y) (keys : Finset (U → Y)) (N M : ℕ)
    (h : ∀ x : Fin N → U, ∃ L ∈ keys, M ≤ staying old L x) : stayChance old keys N M = 1 := by
  rw [stayChance, Set.eq_univ_of_forall (s := {x | _}) h, PMF.toOuterMeasure_apply]; simp
/-- The bound is met: one key that keeps half of the inputs keeps one entry with probability 1/2. -/
theorem tight : Private (id : Bool → Bool) (fun _ => true) (1 / 2) ∧ stayChance (id : Bool → Bool) {fun _ => true} 1 1 = 1 / 2 := by
  constructor
  · have : #{u : Bool | true = id u} = 1 := by simp [filter_eq']
    simp only [Private, this]; norm_num
  · have : {x : Fin 1 → Bool | ∃ L ∈ ({fun _ => true} : Finset (Bool → Bool)), 1 ≤ staying id L x} = {fun _ => true} := by
      ext x; simp only [mem_singleton, Set.mem_setOf_eq, exists_eq_left]; simp [staying, Finset.Nonempty, funext_iff]
    rw [stayChance, this, PMF.toOuterMeasure_apply_singleton]; simp
/-- A key that is not private keeps all entries. -/
theorem not_private {U Y : Type} [Fintype U] [Nonempty U] (old : U → Y) (N : ℕ) : stayChance old {old} N N = 1 :=
  stay_eq _ _ _ _ fun x => by simp [staying]
/-- Keys as large as the directory keep all entries, although each agrees with the old labelling on at most `N` inputs. -/
theorem large_keys {U : Type} [Fintype U] [Nonempty U] (N : ℕ) :
    stayChance (fun _ : U => true) {L | Private (fun _ => true) L (N / Fintype.card U)} N N = 1 := by
  refine stay_eq _ _ _ _ fun x => ⟨fun u => u ∈ univ.image x, mem_filter.2 ⟨mem_univ _, ?_⟩, by simp [staying]⟩
  rw [Private, div_mul_cancel₀ _ (by simp)]
  have : ({u | decide (u ∈ univ.image x) = true} : Finset U) = univ.image x := by ext; simp
  simpa [this] using (Nat.cast_le (α := ℝ)).2 (card_image_le (s := univ) (f := x))

/-! ## Lemma 2 -/
/-- Labels `k + x`, where the public key is the key if `binds`, and says nothing otherwise. -/
@[reducible] def shift (binds : Prop) : Labelling (fun _ : Empty => Unit) fun _ : Empty => Unit where
  PK := ZMod 2
  K := ZMod 2
  X := ZMod 2
  O := ZMod 2
  A := ZMod 2
  Y := ZMod 2
  opening := pure
  point _ := pure
  fits _ k o := binds → k = o
  lab _ _ k a := k + a
  apart _ _ k := add_right_injective k
/-- The simulator publishes the label 0 under the public key 0, and gives the key `f x`. -/
def guess (binds : Prop) (f : ZMod 2 → ZMod 2) : Server (shift binds) :=
  ⟨Unit, pure (0, ()), nofun, fun _ _ => pure (0, ()), fun x _ => pure (f x)⟩
theorem guess_blind (b f) : (guess b f).Blind := fun _ _ _ => rfl
theorem guess_passes (b f μ) : (guess b f).passes (cond · 1 0) μ =
    ((ind ((b → f 0 = 0) ∧ f 0 = 0) + ind ((b → f 1 = 0) ∧ f 1 + 1 = 0)) / 2).toReal := by
  simp only [Server.passes, ← mean_ind_true, Server.play, Server.look, guess, fixed_bind, fixed_pure, fixed_sample, mean_bind,
    mean_map, mean_pure]
  simp [Prog.bind_eq, Prog.pure_eq, Prog.bind, Prog.serve, fixed, mean_bool]
/-- With binding keys, a simulator passes with probability 1/2, so the bound is met. -/
theorem half (μ) : (guess True fun _ => 0).Blind ∧ (guess True fun _ => 0).passes (cond · 1 0) μ = 1 / 2 :=
  ⟨guess_blind _ _, by rw [guess_passes]; simp⟩
/-- Without binding, a simulator always passes. -/
theorem unbound (μ) : (guess False id).Blind ∧ (guess False id).passes (cond · 1 0) μ = 1 :=
  ⟨guess_blind _ _, by rw [guess_passes]; simp [CharTwo.add_self_eq_zero, one_add_one_eq_two, ENNReal.div_self]⟩

end Vrf.Transparency.Witness
