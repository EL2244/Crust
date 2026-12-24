import PermutablePRP.Definitions
import PermutablePRP.Trapdoor.Games

/-!
# A false preimage

This is the argument of Section 4, and the hybrids of Proposition 9.3. The program is altered so that it sends a second input
to the target, namely the preimage of a random `y'`, which it recognizes by `z = G y'`. Then

1. the inverter does not notice the alteration (`alteration_unnoticed`),
2. it finds the false preimage as often as the true one, since the cipher hides the swap of the two (`preimages_trade_places`),
3. and it cannot find the false preimage (`false_preimage_hidden`).

All of this holds for every fixed target.
-/

noncomputable section
namespace PermutablePRP.Trapdoor
open Complexity Cryptography Equiv

variable {n c T : ℕ} {P H : Type} [Bits P] [Bits H] {ε : ℝ}

/-- The game of Definition 9.1. -/
def original (target : Str n) (π : Perm (Str n)) : Game n where
  program := π
  oracle y := if y = target then none else some (π.symm y)
  goal x := π x = target

/-- The game in which every output `y` with `G y = z` is merged with the target. The cipher is computed by `f` and inverted by
`f'`, and the inverter has to find an input whose image is `wanted`. -/
def altered (G : Str n → Str n × Str n) (target : Str n) (z : Str n × Str n) (f f' : Str n → Str n)
    (wanted : Str n → Prop) : Game n where
  program x := if f x = target ∨ G (f x) = z then target else f x
  oracle y := if y = target ∨ G y = z then none else some (f' y)
  goal x := wanted (f x)

/-- The cipher `π` is output-permutable for `Γ`, with permuted keys of at most `c` bits that circuits of size `c` evaluate. -/
def Conceals (C : Tests) (π : Str n → Perm (Str n)) (Γ : Perm (Str n)) (c T : ℕ) (ε : ℝ) : Prop :=
  ∃ m ≤ c, ∃ (key : Bool → Str n → Str m) (eval evalInv : Str m → Str n → Str n),
    HasCirc (fun p : Str m × Str n => eval p.1 p.2) c ∧ HasCirc (fun p : Str m × Str n => evalInv p.1 p.2) c ∧
    (∀ b k, eval (key b k) = permuted .outputs Γ b (π k) ∧ evalInv (key b k) = (permuted .outputs Γ b (π k)).symm) ∧
    C.Indist T ε (law (key false)) (law (key true))

variable {G : Str n → Str n × Str n} {target : Str n}

/-! ## Three facts about the altered game -/

/-- A random string is almost never an output of the generator. -/
theorem pr_generated_le (G : Str n → Str n × Str n) : (unif _).pr (∃ y, G y = ·) ≤ 1 / 2 ^ n :=
  (Law.pr_exists_le_card_mul_const _ fun y => ((Law.pr_congr _ fun _ => eq_comm).trans (pr_unif_eq (G y))).le).trans (by simp)

/-- For such a string, the alteration never applies. -/
theorem altered_eq_original {z : Str n × Str n} (h : ¬∃ y, G y = z) (π : Perm (Str n)) :
    altered G target z π π.symm (· = target) = original target π := by
  simp only [altered, original, not_exists.1 h, or_false]
  exact Game.ext (funext fun _ => ite_eq_right_iff.2 Eq.symm) rfl rfl

/-- Swapping two merged outputs changes neither the program nor the oracle. It changes only which input wins. -/
theorem altered_swap (π : Perm (Str n)) (y' : Str n) :
    altered G target (G y') ⇑(swap target y' * π) (swap target y' * π).symm (· = target) =
      altered G target (G y') π π.symm (· = y') := by
  have inverse (y) : (swap target y' * π).symm y = π.symm (swap target y' y) := rfl
  refine Game.ext (funext fun x => ?_) (funext fun y => ?_) (funext fun x => ?_) <;>
    simp only [altered, Perm.mul_apply, inverse, swap_apply_def] <;> grind

/-- The altered game has small circuits if its ingredients do. -/
theorem small_altered (hn : n < c) (hG : HasCirc G c) (short : len H ≤ 2 * c) {z : H → Str n × Str n} (hz : IsProj z)
    {f f' : H → Str n → Str n} (hf : HasCirc (fun p : H × Str n => f p.1 p.2) c)
    (hf' : HasCirc (fun p : H × Str n => f' p.1 p.2) c) {wanted : H → Str n → Prop}
    (hwanted : Decides (fun p : H × Str n => wanted p.1 p.2) (5 * c)) :
    Small (fun h => altered G target (z h) (f h) (f' h) (wanted h)) (12 * c) := by
  have merged := (Decides.eq ((IsProj.id (α := H × Str n)).snd.hasCirc (s := 0)) (.const target)).or
    (.eq (hG.comp_proj IsProj.id.snd) (hz.comp IsProj.id.fst))
  have image := (IsProj.id.fst.hasCirc (s := 0)).prodMk hf
  have present : IsProj (some : Str n → Option (Str n)) := by
    rintro (_ | i)
    exacts [.inr ⟨1, rfl⟩, .inl ⟨i, rfl⟩]
  refine ⟨by omega, ((merged.ite (.const target) (IsProj.id.snd.hasCirc (s := 0))).comp image).mono ?_,
    (merged.ite (.const none) (present.comp_circ hf')).mono ?_, (hwanted.comp image).mono (by omega)⟩ <;>
    simp only [len_prod, len_fun, len_F2, len_option, Fintype.card_fin] <;> omega

theorem decides_target (hn : n < c) : Decides (fun p : H × Str n => p.2 = target) (5 * c) :=
  (Decides.eq (IsProj.id.snd.hasCirc (s := 0)) (.const target)).mono (by simp; omega)

/-! ## The hybrids -/

variable {C : Tests} {O : ProgramObfuscator (Str n) (Str n) P} {A : Inverter n P}
  (secure : Obfuscates C O A (12 * c) T ε) (hn : n < c) (hG : HasCirc G c)
include secure hn hG

/-- **Hybrids 1 and 2.** An inverter that finds the preimage still does so after the program is altered. -/
theorem alteration_unnoticed (generator : C.FooledBy G T ε) {π : Perm (Str n)} {D} (le : D.1 ≤ c) (computes : Implements D π)
    (inverse : HasCirc π.symm c) : (O.obf D).ex ((original target π).given A target) ≤
      ((unif (Str n)).ex fun y' => wins O A target (altered G target (G y') π π.symm (· = target))) + (4 * ε + 1 / 2 ^ n) := by
  let game (z : Str n × Str n) := altered G target z π π.symm (· = target)
  have small : Small game (12 * c) := small_altered hn hG (by simp; omega) .id
    ((computes.hasCirc.mono le).comp_proj IsProj.id.snd) (inverse.comp_proj IsProj.id.snd) (decides_target hn)
  have nonneg : 0 ≤ ε :=
    have ⟨le, computes⟩ := (exists_smallest (game 0).program).choose_spec _
      (small.program.comp_proj ((IsProj.const 0).prodMk .id))
    (abs_nonneg _).trans (secure.any_circuit small target 0 le computes)
  -- With a uniform `z`, the alteration almost surely never applies.
  have first := (unif (Str n × Str n)).ex_le_add_pr (bad := (∃ y, G y = ·))
    (φ := fun z => (O.obf D).ex ((original target π).given A target) - wins O A target (game z)) nonneg
    (fun z => (sub_le_self _ (wins_nonneg _)).trans (Law.ex_le_const _ fun _ => Law.pr_le_one _ _)) fun z outside => by
      have same : game z = original target π := altered_eq_original outside π
      exact same ▸ (abs_le.1 (secure.any_circuit small target z (D := D) (by omega) (same ▸ computes))).2
  rw [Law.ex_sub, Law.ex_const] at first
  -- The generator's output looks uniform.
  have second := secure.replace small target generator.symm
  rw [ex_law] at second
  linarith [pr_generated_le G]

/-- **Hybrids 3 and 4.** If the cipher hides the swap, then the false preimage is found as often as the true one. -/
theorem preimages_trade_places {π : Str n → Perm (Str n)} {y' : Str n} (hidden : Conceals C π (swap target y') c T ε) :
    ((unif (Str n)).ex fun k => wins O A target (altered G target (G y') (π k) (π k).symm (· = target))) ≤
      ((unif (Str n)).ex fun k => wins O A target (altered G target (G y') (π k) (π k).symm (· = y'))) + 3 * ε := by
  obtain ⟨m, short, key, eval, evalInv, forward, backward, correct, alike⟩ := hidden
  -- The game can be played from a permuted key alone.
  have small : Small (fun key => altered G target (G y') (eval key) (evalInv key) (· = target)) (12 * c) :=
    small_altered hn hG (by simp; omega) (.const _) forward backward (decides_target hn)
  simpa only [ex_law, correct, permuted, altered_swap] using secure.replace small target alike

/-- **Hybrids 5 and 6.** To find the false preimage would be to invert the generator. -/
theorem false_preimage_hidden (generator : C.FooledBy G T ε) {π : Perm (Str n)} (forward : HasCirc π c)
    (inverse : HasCirc π.symm c) :
    ((unif (Str n)).ex fun y' => wins O A target (altered G target (G y') π π.symm (· = y'))) ≤ 3 * ε + 1 / 2 ^ n := by
  let game (z : Str n × Str n) := altered G target z π π.symm (G · = z)
  have small : Small game (12 * c) := small_altered hn hG (by simp; omega) .id (forward.comp_proj IsProj.id.snd)
    (inverse.comp_proj IsProj.id.snd) ((Decides.eq (hG.comp_proj IsProj.id.snd) IsProj.id.fst).mono (by simp; omega))
  have hopeless := (unif (Str n × Str n)).ex_le_add_pr (bad := (∃ y, G y = ·)) (φ := fun z => wins O A target (game z)) le_rfl
    (fun _ => wins_le_one _) fun z outside => Law.ex_le_const _ fun _ => (Law.pr_eq_zero _ fun _ h => outside ⟨_, h⟩).le
  have relaxed (y' : Str n) : wins O A target (altered G target (G y') π π.symm (· = y')) ≤ wins O A target (game (G y')) :=
    Law.ex_mono _ fun _ => Law.pr_mono _ fun _ h => congrArg G h
  have random := secure.replace small target generator
  rw [ex_law] at random
  linarith [pr_generated_le G, (unif (Str n)).ex_mono relaxed]

/-- The three steps together: the obfuscated cipher is hard to invert at any given target. -/
theorem true_preimage_hidden (generator : C.FooledBy G T ε) {π : Str n → Perm (Str n)} {D : Str n → Netlist _ _}
    (computes : ∀ k, (D k).1 ≤ c ∧ Implements (D k) (π k)) (inverse : ∀ k, HasCirc (π k).symm c)
    (hidden : ∀ y', Conceals C π (swap target y') c T ε) :
    ((unif (Str n)).ex fun k => (O.obf (D k)).ex ((original target (π k)).given A target)) ≤ 10 * ε + 2 * (1 / 2 ^ n) := by
  have unnoticed := (unif (Str n)).ex_mono fun k =>
    alteration_unnoticed (target := target) secure hn hG generator (computes k).1 (computes k).2 (inverse k)
  have traded := (unif (Str n)).ex_mono fun y' => preimages_trade_places secure hn hG (hidden y')
  have unfound := (unif (Str n)).ex_le_const fun k =>
    false_preimage_hidden (target := target) secure hn hG generator ((computes k).2.hasCirc.mono (computes k).1) (inverse k)
  rw [Law.ex_add, Law.ex_const] at unnoticed traded
  rw [Law.ex_comm (unif (Str n)) (unif (Str n))] at unnoticed unfound
  linarith

end PermutablePRP.Trapdoor
