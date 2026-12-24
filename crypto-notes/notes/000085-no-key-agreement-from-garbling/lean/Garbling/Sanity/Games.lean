import Garbling.Definitions.Scheme
import Shared.Probability.Basic

/-!
# The games can be won

If a game could never be won, then the primitive would promise less than it should, and a separation from it would say
less. Each of the three games catches the obvious bad implementation.
-/

noncomputable section
namespace Garbling.Sanity
open Cryptography Classical

variable {ℓ : Lengths} (L : Language ℓ) (blind : Bool) {P : Call → List Bool}

/-- The identity is not one-way. -/
theorem identity_is_broken (h : ∀ v, P (.f v) = v) :
    (withGarbling L blind).BrokenBy P fun _ _ image => .pure image := by
  refine ⟨1, ((Filter.eventually_ge_atTop 1).mono fun κ large =>
    ⟨.oneWayness κ, [], rfl, (pow_one κ).ge, ?_⟩).frequently⟩
  have one : (1 : ℝ) ≤ κ := by exact_mod_cast large
  refine ((div_le_one (by linarith)).2 (by linarith)).trans (Law.const_le_ex _ fun v => ?_)
  simp [h, Law.pr_pure]

/-- A scheme is not private if a test `D` on the garbled pair tells apart two circuits, or two inputs, that have the
same output. -/
theorem leak_is_caught {ι : Shape} {C C' : Word ι.size} {x x' : Word ι.inputs} (D : List Bool → Bool)
    (same : (L.circuit ι C x).run P = (L.circuit ι C' x').run P) (yes : ∀ r, D (enc P ι r C x) = true)
    (no : ∀ r, D (enc P ι r C' x') = false) :
    1 ≤ (withGarbling L blind).advantage P (fun pair => .pure [D pair]) (.privacy ι C x) +
      (withGarbling L blind).advantage P (fun pair => .pure [D pair]) (.privacy ι C' x') := by
  show 1 ≤ distinguishing _ _ _ + distinguishing _ _ _
  simp only [distinguishing, same]
  generalize Law.mass ((simulated ℓ P ι _).bind _) _ = p
  have accepts (C x) : ((law fun r => enc P ι r C x).bind fun pair => .pure [D pair]).mass [true] =
      (unif _).pr fun r => [D (enc P ι r C x)] = [true] := rfl
  rw [accepts, accepts, Law.pr_eq_one_iff.2 fun r _ => by rw [yes],
    Law.pr_eq_zero _ fun r => by simp [no], zero_sub, abs_neg]
  linarith [le_abs_self (1 - p), le_abs_self p]

/-- A scheme that sends the circuit in the clear is broken, if for each `κ` two short descriptions that differ in their
first bit have the same output. -/
theorem clear_circuit_is_broken (clear : ∀ ι r C, P (.gb ι r C) = List.ofFn C)
    (same : ∀ κ, let ι : Shape := ⟨κ + 1, 2, 1, 1, by omega⟩
      (L.circuit ι (fun _ => true) default).run P = (L.circuit ι (fun _ => false) default).run P) :
    (withGarbling L blind).BrokenBy P fun _ _ pair => .pure [pair.headD false] := by
  refine ⟨2, ((Filter.eventually_ge_atTop 3).mono fun κ large => ?_).frequently⟩
  obtain ⟨κ, rfl⟩ : ∃ k, κ = k + 1 := ⟨κ - 1, by omega⟩
  let ι : Shape := ⟨κ + 1, 2, 1, 1, by omega⟩
  have both := leak_is_caught L blind (ι := ι) (·.headD false) (same κ) (fun r => by simp [enc, clear, ι])
    (fun r => by simp [enc, clear, ι])
  have small : 1 / ((κ + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / 2 := by
    have : (3 : ℝ) ≤ (κ + 1 : ℕ) := by exact_mod_cast large
    exact one_div_le_one_div_of_le two_pos (by nlinarith)
  have short : κ + 1 + 2 + 1 + 1 + 0 ≤ (κ + 1) ^ 2 := by nlinarith
  by_cases h : 1 / 2 ≤ (withGarbling L blind).advantage P (fun pair => .pure [pair.headD false])
    (.privacy ι (fun _ => true) default)
  · exact ⟨.privacy ι (fun _ => true) default, [], rfl, short, small.trans h⟩
  · exact ⟨.privacy ι (fun _ => false) default, [], rfl, short, small.trans (by linarith [not_le.1 h])⟩

/-- A scheme is not blind if a test `D` accepts all that the simulator outputs, and rejects some strings of the same
length. -/
theorem validity_test_is_caught {ι : Shape} (D : List Bool → Bool) (yes : ∀ y coins, D (P (.sim ι y coins)) = true) :
    (randomString (ℓ.pair ι)).pr (D · ≠ true) ≤
      (withGarbling L true).advantage P (fun pair => .pure [D pair]) (.blindness ι rfl) := by
  refine le_trans ?_ (le_abs_self _)
  simp only [Law.bind_pure_comp, Law.mass_map, simulated, Law.pr_bind, Law.pr_map, yes, Law.pr_true, Law.ex_const,
    List.cons.injEq, and_true, ne_eq, Law.pr_not, le_rfl]

/-- A scheme whose simulated pairs all begin with `1` is broken, if it promises to be blind. A string that the
simulator outputs has the length of a pair, so that length is positive. -/
theorem marked_pair_is_broken (length : ∀ ι y coins, (P (.sim ι y coins)).length = ℓ.pair ι)
    (marked : ∀ ι y coins, (P (.sim ι y coins)).headD false = true) :
    (withGarbling L true).BrokenBy P fun _ _ pair => .pure [pair.headD false] := by
  refine ⟨2, ((Filter.eventually_ge_atTop 3).mono fun κ large => ?_).frequently⟩
  let ι : Shape := ⟨κ, 2, 1, 1, by omega⟩
  have small : 1 / (κ : ℝ) ^ 2 ≤ 1 / 2 := by
    have : (3 : ℝ) ≤ κ := by exact_mod_cast large
    exact one_div_le_one_div_of_le two_pos (by nlinarith)
  refine ⟨.blindness ι rfl, [], rfl, (by nlinarith : κ + 2 + 1 + 1 + 0 ≤ κ ^ 2),
    small.trans (le_trans ?_ (validity_test_is_caught L (·.headD false) (marked ι)))⟩
  obtain ⟨n, eq⟩ : ∃ n, ℓ.pair ι = n + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun zero => ?_
    have := marked ι default []
    rw [List.length_eq_zero_iff.1 ((length ι default []).trans zero)] at this
    cases this
  rw [eq, randomString, law_finCons, Law.pr_bind, ex_unif]
  simp [-pr_law, List.ofFn_succ, law, -unif_map, Law.pr_map, Law.pr_true, Law.pr_false]

end Garbling.Sanity
