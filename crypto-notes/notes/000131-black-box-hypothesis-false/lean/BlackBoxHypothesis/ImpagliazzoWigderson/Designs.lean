import BlackBoxHypothesis.ImpagliazzoWigderson.HardCore
import Shared.Complexity.PolyTime.Search.Numbering
import Shared.LinearAlgebra.Estimates
import Shared.Probability.Extractors.Time

/-!
# Many calls from a short seed

This is the argument of Nisan and Wigderson. The seed is a table with `l` rows. Each call reads its input from the table, one bit
from each row, and two calls read the same bit in few rows. If two random functions look alike on one uniform input, then they look
alike on all the calls together: change one call at a time, and note that once the seed bits that it does not read are fixed, each
of the other calls is a small truth table.
-/

noncomputable section

namespace BlackBoxHypothesis.ImpagliazzoWigderson

open Complexity Cryptography Finset
open WeakDesign (Choice)
open NisanWigderson (Seed plant ex_plant)

variable {ι : Type} {l q T : ℕ}

/-- The bits that two different calls have in common take at most `T` values. -/
def IsDesign (D : ι → Choice l q) (T : ℕ) : Prop := ∀ a a', a ≠ a' → 2 ^ #{t | D a t = D a' t} ≤ T

/-! ## Finding a design -/

/-- The library's weak design, which is chosen greedily row by row, is also a design in this sense. -/
theorem isDesign_weakDesign (m : ℕ) {r : ℕ} (wide : 2 * l ≤ r * (q + 1)) : IsDesign (weakDesign m l q) (m * 2 ^ r) := by
  have wide' : (2 * l : ℝ) ≤ r * (q + 1) := by exact_mod_cast wide
  have overlap : Real.exp (l / (q + 1)) ≤ 2 ^ r :=
    calc _ ≤ Real.exp (r * 1 / 2) := Real.exp_le_exp.2 ((div_le_iff₀ (by positivity)).2 (by linarith))
      _ ≤ (1 + 1) ^ r := Real.exp_mul_div_two_le_one_add_pow zero_le_one one_le_two r
      _ = 2 ^ r := by rw [one_add_one_eq_two]
  have earlier {i j : Fin m} (lt : j < i) : 2 ^ #{t | weakDesign m l q j t = weakDesign m l q i t} ≤ m * 2 ^ r := by
    have total : WeakDesign.load (weakDesign m l q) i ≤ m * 2 ^ r := by
      exact_mod_cast (load_weakDesign_le m l q i).trans (mul_le_mul_of_nonneg_left overlap m.cast_nonneg)
    exact (single_le_sum (f := fun j => 2 ^ #{t | weakDesign m l q j t = weakDesign m l q i t}) (fun _ _ => Nat.zero_le _)
      (by simpa using lt)).trans total
  intro i j ne
  obtain lt | lt := lt_or_gt_of_ne ne
  · exact earlier lt
  · simpa only [eq_comm] using earlier lt

/-- Designs can be found in time polynomial in the number of calls. -/
theorem exists_ptime_design {α : Type} {e : α → Tree} {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] {l q r : α → ℕ}
    (hι : Listed e ι) (hl : PTime e l) (hq : PTime e q) (wide : ∀ a, 2 * l a ≤ r a * (q a + 1)) :
    ∃ D : ∀ a, ι a → Choice (l a) (q a), PTime e D ∧ ∀ a, IsDesign (D a) (Fintype.card (ι a) * 2 ^ r a) :=
  let ⟨number, hnumber, _⟩ := hι.exists_equivFin
  ⟨fun a i => weakDesign _ (l a) (q a) (number a i),
    .lam hι (.app _ _ (PTime.weakDesign (.fintypeCard hι) hl hq).weaken hnumber.unlam),
    fun a _ _ ne => isDesign_weakDesign _ (wide a) _ _ ((number a).injective.ne ne)⟩

/-! ## The hybrid argument -/

variable (D : ι → Choice l q) (shift : ι → Str l)

/-- The input of the call `a`. It may be shifted by any fixed string. -/
def input (z : Seed l q) (a : ι) : Str l := (fun t => z (t, D a t)) + shift a

theorem input_plant (z : Seed l q) (a : ι) (x : Str l) : input D shift (plant (D a) z (x - shift a)) a = x := by
  funext t
  simp [input, plant]

/-- As a function of the input of one call, the result of another call is a small truth table. -/
theorem hasCirc_other_call {D : ι → Choice l q} (design : IsDesign D T) {a a' : ι} (ne : a' ≠ a) (z : Seed l q)
    (f : Str l → F2) : HasCirc (fun x => f (input D shift (plant (D a) z (x - shift a)) a')) (T * (l + 2)) := by
  let table (u : {t // D a' t = D a t} → F2) : F2 :=
    f fun t => (if h : D a' t = D a t then u ⟨t, h⟩ - shift a t else z (t, D a' t)) + shift a' t
  refine ((HasCirc.table table).comp_proj (f := fun (x : Str l) t => x t.1) (by fun_prop)).mono ?_
  simp only [Fintype.card_fun, ZMod.card, len_fun, len_F2, mul_one, Fintype.card_subtype]
  exact Nat.mul_le_mul (design a' a ne) (Nat.add_le_add_right ((card_le_univ _).trans_eq (Fintype.card_fin l)) 2)

/-- The results of all the calls on a uniform seed, when the call `a` goes to a function that is drawn from `F a`. -/
def calls [Finite ι] (F : ι → Law (Str l → F2)) : Law (ι → F2) :=
  (Law.pi F).bind fun f => law fun (z : Seed l q) a => f a (input D shift z a)

variable [Fintype ι]

/-- All the calls can be simulated from one labelled input, which is planted as the call `a`. -/
theorem calls_update [DecidableEq ι] (F : ι → Law (Str l → F2)) (a : ι) (μ : Law (Str l → F2)) :
    calls D shift (Function.update F a μ) = (Law.pi F).bind fun f => (unif (Seed l q)).bind fun z =>
      (labelled μ).map fun p a' => if a' = a then p.2 else f a' (input D shift (plant (D a) z (p.1 - shift a)) a') := by
  refine Law.ext' fun φ => ?_
  simp only [calls, labelled, Law.pi_update, Law.ex_bind, Law.ex_map, ex_law]
  refine Law.ex_congr _ fun f => ?_
  rw [Law.ex_comm (unif (Seed l q)) μ]
  refine Law.ex_congr _ fun g => (ex_plant (D a) _).trans (Law.ex_congr _ fun z => ?_)
  rw [← ex_unif_comp (law_add_right (-shift a))]
  refine Law.ex_congr _ fun x => congrArg φ (funext fun a' => ?_)
  rw [← sub_eq_add_neg]
  split_ifs with h
  · rw [h, Function.update_self, input_plant]
  · rw [Function.update_of_ne h]

/-- **The hybrid argument of Nisan and Wigderson.** -/
theorem indist_calls {D : ι → Choice l q} (design : IsDesign D T) {μ ν : Law (Str l → F2)} {S s : ℕ} {γ : ℝ}
    (alike : labelled μ ≈[S, γ] labelled ν) (room : s + Fintype.card ι * (T * (l + 2)) ≤ S) :
    calls D shift (fun _ => μ) ≈[s, Fintype.card ι * γ] calls D shift fun _ => ν := by
  classical
  let hybrid (U : Finset ι) (a : ι) : Law (Str l → F2) := if a ∈ U then μ else ν
  have step (a : ι) (U : Finset ι) (new : a ∉ U) : calls D shift (hybrid (insert a U)) ≈[s, γ] calls D shift (hybrid U) := by
    have after : hybrid (insert a U) = Function.update (hybrid U) a μ :=
      funext fun a' => by by_cases h : a' = a <;> simp [hybrid, h]
    have before : Function.update (hybrid U) a ν = hybrid U :=
      funext fun a' => by by_cases h : a' = a <;> simp [hybrid, h, new]
    rw [after, ← congrArg (calls D shift) before, calls_update, calls_update]
    refine Indist.bind _ fun f => Indist.bind _ fun z => alike.map (.pi_const fun a' => ?_) room
    by_cases h : a' = a
    · simpa only [ite_eq_left h] using IsProj.id.snd.hasCirc
    · simpa only [ite_eq_right h] using (hasCirc_other_call shift design h z (f a')).comp_proj (IsProj.id.fst (γ := F2))
  simpa [hybrid] using Indist.chain_insert (H := fun U => calls D shift (hybrid U)) (e := fun _ => γ) (fun _ => 0)
    (fun a U new _ => step a U new) univ

end BlackBoxHypothesis.ImpagliazzoWigderson
