import OneWayHelp.Generator.Statement
import OneWayHelp.Machines.Primitives
import OneWayHelp.Machines.Random
import OneWayHelp.Protocol.Estimates

/-!
# From a test of many pads to an inverter

The generator is applied to the first bits of a password. A test that tells `κ⁸` of its outputs from uniform strings
gives, by the hybrid argument, a test of one output, and so an inverter of the one-way function.
-/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography

section Hybrid
variable {ι : Type} [Finite ι] {n s k : ℕ} (rank : ι ≃ Fin n) (G : Str s → Str k) (D : (ι → Str k) → Law Bool)

/-- The first `i` strings are outputs of the generator, and the others are uniform. -/
def hybridPads (i : ℕ) : Law (ι → Str k) := Law.pi fun j => if (rank j).val < i then law G else unif (Str k)

/-- The test that puts its input in place `i` of that hybrid. -/
def hybridTest (i : Fin n) (y : Str k) : Law Bool :=
  (hybridPads rank G i).bind fun pads => D fun j => if rank j = i then y else pads j

theorem exists_hybridTest [NeZero n] : ∃ i, (((law G).iid ι).ex fun y => (D y).pr (· = true)) -
    ((unif (ι → Str k)).ex fun y => (D y).pr (· = true)) ≤ n * preference G (hybridTest rank G D i) := by
  classical
  let accepts (i : ℕ) : ℝ := (hybridPads rank G i).ex fun y => (D y).pr (· = true)
  have put (i : Fin n) (ν : Law (Str k)) : (ν.ex fun y => (hybridTest rank G D i y).pr (· = true)) =
      (Law.pi fun j => if rank j = i then ν else if (rank j).val < i.val then law G else unif (Str k)).ex
        fun y => (D y).pr (· = true) := by
    have update {X : Type} (x : ι → X) (y : X) :
        (fun j => if rank j = i then y else x j) = Function.update x (rank.symm i) y :=
      funext fun j => by simp only [Function.update_apply, Equiv.eq_symm_apply]
    simp only [hybridTest, update, Law.pi_update, Law.pr_bind, Law.ex_bind, Law.ex_map]
    exact Law.ex_comm ..
  have step (i : Fin n) : preference G (hybridTest rank G D i) = accepts (i + 1) - accepts i := by
    refine congrArg₂ (· - ·) ((put i (law G)).trans ?_) ((put i (unif _)).trans ?_) <;>
      refine congrArg (fun μ : ι → Law (Str k) => (Law.pi μ).ex _) (funext fun j => ?_) <;>
      simp only [Fin.ext_iff] <;> split_ifs <;> first | rfl | omega
  refine (exists_large_step accepts n).imp fun i large => ?_
  rw [step, unif_fun ι]
  refine le_trans (le_of_eq ?_) large
  simp only [accepts, hybridPads, Fin.is_lt, ite_true, Nat.not_lt_zero, ite_false]

end Hybrid

namespace Generator
variable (H : Generator)

/-- The generator that stretches a password to the length of a block. -/
def pad {ℓ : ℕ} (f : Str ℓ → Str ℓ) (κ : Param) (p : Password κ) : Block κ :=
  H.run f (κ.val ^ 3) fun i => orZero p i.val

theorem preference_pad {ℓ : ℕ} (f : Str ℓ → Str ℓ) {κ : Param} (le : H.seed ℓ ≤ κ.val) (D : Block κ → Law Bool) :
    preference (H.pad f κ) D = preference (H.run f (κ.val ^ 3)) D := by
  refine congrArg (· - _) ((Law.ex_congr _ fun p => ?_).trans
    (ex_unif_comp (law_coordinates (Ω := F2) (Fin.castLE_injective le)) _))
  refine congrArg (fun x => (D (H.run f _ x)).pr (· = true)) (funext fun i => ?_)
  exact dite_eq_left (i.2.trans_le le)

/-- The inverter that comes from an advantage of `ℓ⁻ᶜ` succeeds with probability `ℓ ^ -H.exponent c`. -/
def exponent (c : ℕ) : ℕ := (H.secure c).choose

/-- The helper's parameter `κ` suits the length `ℓ`: a password holds a seed, `κ` is polynomial, and `ℓ` is large. -/
structure Suits (c ℓ : ℕ) (κ : Param) : Prop where
  seed : H.seed ℓ ≤ κ.val
  polynomial : 4 * κ.val ^ 8 ≤ ℓ ^ c
  large : (H.secure c).choose_spec.choose < ℓ

variable {α Q A : Type} [Coded Q] [Coded A] {e : α → Tree} {O : α → Q → A} {ℓ : α → ℕ} {κ : α → Param}
  {f : ∀ a, Str (ℓ a) → Str (ℓ a)}

theorem oTime_pad (hℓ : PTime e ℓ) (hκ : PTime e κ) (hf : Offers e f O) :
    OTime (ext e fun a => Password (κ a)) (fun p => H.pad (f p.1) (κ p.1) p.2) fun p => O p.1 :=
  have seed := H.seed_time.call hℓ
  H.run_time (e := ext e fun a => Password (κ a)) (O := fun p => O p.1) (f := fun p => f p.1)
    (k := fun p => (κ p.1).val ^ 3) (x := fun p i => orZero p.2 i.val) hℓ.weaken (by ptime)
    (hf.weaken fun a => Password (κ a)) (by ptime)

/-- Whatever can run a test that prefers the generator's pads by `1 / 4` can invert the one-way function. -/
theorem exists_inverter (c : ℕ) (hℓ : PTime e ℓ) (hκ : PTime e κ) (hf : Offers e f O)
    {D : ∀ a, (Index (κ a) → Block (κ a)) → Law Bool}
    (hD : OPPT (ext e fun a => Index (κ a) → Block (κ a)) (fun p => D p.1 p.2) fun p => O p.1) :
    ∃ I : ∀ a, Law (Str (ℓ a) → Str (ℓ a)), OffersRandom e I O ∧ ∀ a, H.Suits c (ℓ a) (κ a) →
      1 / 4 ≤ (((law (H.pad (f a) (κ a))).iid (Index (κ a))).ex fun y => (D a y).pr (· = true)) -
        ((unif (Index (κ a) → Block (κ a))).ex fun y => (D a y).pr (· = true)) →
      1 ≤ 2 * ((κ a).val : ℝ) ^ 8 * (ℓ a : ℝ) ^ H.exponent c * (I a).ex (inverts (f a)) := by
  have hG := H.oTime_pad hℓ hκ hf
  have places : PTime e fun a => (κ a).val ^ 4 * (κ a).val ^ 4 := by ptime
  -- an inverter for each place in the hybrid, with its coins flipped in advance
  obtain ⟨R, hR, works⟩ := (H.secure c).choose_spec.choose_spec
    (e := ext e fun a => Fin ((κ a).val ^ 4 * (κ a).val ^ 4))
    (O := fun p => O p.1) (f := fun p => f p.1) (k := fun p => (κ p.1).val ^ 3)
    (D := fun p => hybridTest finProdFinEquiv (H.pad (f p.1) (κ p.1)) (D p.1) p.2) hℓ.weaken (by ptime)
    (hf.weaken fun a => Fin ((κ a).val ^ 4 * (κ a).val ^ 4)) (by oracletime)
  obtain ⟨r, g, hr, hg, eq⟩ := OPPT.common (e := ext e fun a => Fin ((κ a).val ^ 4 * (κ a).val ^ 4))
    (O := fun p => O p.1) (X := fun p => Str (ℓ p.1)) (f := R) hR (by ptime)
  refine ⟨fun a => (guessIndex _).bind fun i => law (g ⟨a, i⟩), (oppt_guessIndex places).bind_offersRandom
    (Ω := fun a => Str (ℓ a) → Str (ℓ a)) (S := fun p => law (g p)) ⟨r, g, hr, hg, fun _ => rfl⟩, fun a suits gap => ?_⟩
  obtain ⟨i, le⟩ := exists_hybridTest finProdFinEquiv (H.pad (f a) (κ a)) (D a)
  have count : (((κ a).val ^ 4 * (κ a).val ^ 4 : ℕ) : ℝ) = ((κ a).val : ℝ) ^ 8 := by push_cast; ring
  have posκ : 0 < (κ a).val := NeZero.pos _
  have posℓ : (0 : ℝ) < ℓ a := Nat.cast_pos.2 (Nat.zero_lt_of_lt suits.large)
  have cells : (0 : ℝ) < 4 * ((κ a).val : ℝ) ^ 8 := by positivity
  rw [count, H.preference_pad _ suits.seed] at le
  have inverted := works ⟨a, i⟩ suits.large.le
    (((Nat.pow_le_pow_right posκ (by omega)).trans (Nat.le_mul_of_pos_left _ four_pos)).trans suits.polynomial)
    ((one_div_le_one_div_of_le cells (by exact_mod_cast suits.polynomial)).trans ((div_le_iff₀ cells).2 (by linarith)))
  have rate : inversionRate (f a) (R ⟨a, i⟩) = (law (g ⟨a, i⟩)).ex (inverts (f a)) := by
    simp only [inversionRate, eq ⟨a, i⟩]
    exact Law.ex_comm (unif (Str (ℓ a))) (unif (Str (r ⟨a, i⟩))) _
  have guessed := le_ex_guessIndex (φ := fun i => (law (g ⟨a, i⟩)).ex (inverts (f a)))
    (fun _ => Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..) i
  rw [count] at guessed
  rw [Law.ex_bind]
  linarith [(div_le_iff₀ (pow_pos posℓ (H.exponent c))).1 ((inverted.trans_eq rate).trans guessed)]

end Generator
end OneWayHelp
