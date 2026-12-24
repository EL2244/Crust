import AC0OfParities.Definitions
import Shared.Complexity.Boolean.GateSets
import Shared.Complexity.Math.F2
import Shared.Algebra.MvPolynomial.Functions
import Shared.Probability.Fourier.Binary
import Shared.Probability.Basic

/-! # First facts about bits, circuits and advantage -/

namespace AC0OfParities

open Complexity

/-! ## Bits -/

theorem bit_cases (b : ZMod 2) : b = 0 ∨ b = 1 := F2.eq_zero_or_one b

@[simp] theorem toBool_ofBool : ∀ b, toBool (ofBool b) = b := by decide

@[simp] theorem ofBool_toBool : ∀ b, ofBool (toBool b) = b := by decide

attribute [scoped simp] ZMod.val_one

theorem bitSign_eq_one_sub (b : ZMod 2) : bitSign b = 1 - 2 * (b.val : ℝ) := by
  obtain rfl | rfl := bit_cases b <;> norm_num

/-! ## Sets of inputs -/

variable {Ω Ω' : Type} {A A' : Set (Ω → ZMod 2)} {f : Ω → ZMod 2} {s s' h h' : ℕ}

/-- The set contains the constant 1 and is closed under sums. The approximation of circuits uses nothing else about parities. -/
structure SumClosed (A : Set (Ω → ZMod 2)) : Prop where
  one_mem : (fun _ => 1) ∈ A
  add_mem : ∀ a ∈ A, ∀ b ∈ A, (fun z => a z + b z) ∈ A

theorem SumClosed.const_mem (hA : SumClosed A) (b : ZMod 2) : (fun _ => b) ∈ A := by
  obtain rfl | rfl := bit_cases b
  exacts [hA.add_mem _ hA.one_mem _ hA.one_mem, hA.one_mem]

theorem SumClosed.dotProduct_mem (hA : SumClosed A) {I : Type} [Fintype I] {α : Ω → I → ZMod 2} (hα : ∀ i, (α · i) ∈ A)
    (c : I → ZMod 2) : (fun z => α z ⬝ᵥ c) ∈ A := by
  simp only [dotProduct, ← Finset.sum_fn]
  refine Finset.sum_induction _ (· ∈ A) (fun a b ha hb => hA.add_mem a ha b hb) (hA.const_mem 0) fun i _ => ?_
  obtain e | e := bit_cases (c i) <;> simp [e, hα, hA.const_mem]

theorem sumClosed_polynomials (V : Type) (D : ℕ) : SumClosed (polynomials V D) :=
  ⟨HasDegreeLEIn.const 1, fun _ ha _ hb => HasDegreeLEIn.add ha hb⟩

theorem sumClosed_splitPolynomials (m D E : ℕ) : SumClosed (splitPolynomials m D E) where
  one_mem := ⟨_, HasDegreeLEIn.const 1, _, HasDegreeLEIn.const 0, by simp⟩
  add_mem := by
    rintro _ ⟨p, hp, q, hq, rfl⟩ _ ⟨p', hp', q', hq', rfl⟩
    exact ⟨_, HasDegreeLEIn.add hp hp', _, HasDegreeLEIn.add hq hq', funext fun z => by ring⟩

theorem rename_mem_parities {V W : Type} {a : (V → ZMod 2) → ZMod 2} (ha : a ∈ parities V) (e : V → W) :
    (fun z => a (z ∘ e)) ∈ parities W :=
  HasDegreeLEIn.comp_affine (g := fun z : W → ZMod 2 => z ∘ e) ha fun v => hasDegreeLE_apply (e v)

/-! ## Circuits -/

/-- A sum of bits and a constant is one gate of AC⁰[2]. -/
theorem inSizeDepth_sum_add {V : Type} [Fintype V] (b : ZMod 2) :
    InSizeDepth (.andOrMod 2) (fun x : V → Bool => toBool (∑ i, ofBool (x i) + b)) 1 1 := by
  refine (inSizeDepth_dvd 2 (fun _ => true) (!toBool b)).congr fun x => ?_
  have table : ∀ c b : ZMod 2, toBool (c + b) = (!toBool b ^^ decide (c = 0)) := by decide
  simp only [table, ofBool, Finset.sum_boole, ZMod.natCast_eq_zero_iff]

namespace HasCircuit

theorem mono (hf : HasCircuit A f s h) (hs : s ≤ s') (hh : h ≤ h') : HasCircuit A f s' h' :=
  let ⟨C, hC, eq⟩ := hf
  ⟨C, hC.mono hs hh, eq⟩

theorem input (hf : f ∈ A) : HasCircuit A f s h := ⟨_, .input ⟨f, hf⟩, fun _ => rfl⟩

theorem const (b : ZMod 2) : HasCircuit A (fun _ => b) s h := ⟨_, .const (toBool b), fun _ => rfl⟩

/-- A substitution is free if it turns inputs into inputs. -/
theorem comp {B : Set (Ω' → ZMod 2)} (hf : HasCircuit A f s h) (φ : Ω' → Ω) (hφ : ∀ a ∈ A, (fun z => a (φ z)) ∈ B) :
    HasCircuit B (fun z => f (φ z)) s h :=
  let ⟨_, hC, eq⟩ := hf
  ⟨_, hC.rename fun a => ⟨_, hφ a.1 a.2⟩, fun z => eq (φ z)⟩

theorem mono_inputs (hf : HasCircuit A f s h) (sub : A ⊆ A') : HasCircuit A' f s h := hf.comp id sub

end HasCircuit

/-! ## Advantage -/

variable [Finite Ω] [Nonempty Ω]

theorem advantage_self (f : Ω → ZMod 2) : advantage f f = 1 / 2 := by norm_num [advantage]

/-- The advantage is half of the correlation. -/
theorem advantage_eq (C f : Ω → ZMod 2) : advantage C f = |(unif Ω).ex fun z => bitSign (C z) * bitSign (f z)| / 2 := by
  rw [Law.ex_bitSign_mul, advantage, eq_div_iff two_ne_zero, ← abs_two, ← abs_mul, abs_two]
  congr 1
  ring

end AC0OfParities
