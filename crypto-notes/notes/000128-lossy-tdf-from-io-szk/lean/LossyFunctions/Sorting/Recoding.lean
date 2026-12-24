import LossyFunctions.Hybrids.Blind

/-!
# Writing a table in another way

A program maps strings to strings, while the proofs speak of rows, blanks and labels. What an observer cannot see in
one notation it cannot see in the other.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

variable [Regime] {s : Scale} {X X' Y Y' : Index → Type} [∀ i, Bits (X i)] [∀ i, Bits (X' i)] [∀ i, Bits (Y i)]
  [∀ i, Bits (Y' i)]

/-- An observer that notices neither swaps of entries nor the names of the values. -/
structure Blind [Attackers] [∀ i, DecidableEq (X i)] (s : Scale) (F : ∀ i, (X i → Y i) → ℝ) : Prop where
  observer : Observer s F
  swaps : BlindToSwaps s F
  names : BlindToNames s F

section
variable {F : ∀ i, (X i → Y i) → ℝ} {d : ∀ i, X i → X' i} {e : ∀ i, Y' i → Y i}

theorem Observer.recode [Attackers] (hF : Observer s F) (hd : Small s d) (he : Small s e) :
    Observer s fun i (g : X' i → Y' i) => F i fun x => e i (g (d i x)) :=
  fun g hg => hF _ (by small)

theorem BlindToNames.recode (hF : BlindToNames s F) (hd : Small s d) (he : Small s e) (inj : ∀* i, Injective (e i)) :
    BlindToNames s fun i (g : X' i → Y' i) => F i fun x => e i (g (d i x)) :=
  fun _ _ hg hg' same => hF _ _ (he.comp (hg.comp hd)) (he.comp (hg'.comp hd))
    ((inj.and same).mono fun _ h _ _ => h.1.eq_iff.trans ((h.2 _ _).trans h.1.eq_iff.symm))

variable [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (X' i)] [∀ i, Nonempty (X i)]

theorem BlindToSwaps.recode (hF : BlindToSwaps s F) (hd : Small s d) (he : Small s e) (bij : ∀* i, Bijective (d i)) :
    BlindToSwaps s fun i (g : X' i → Y' i) => F i fun x => e i (g (d i x)) := by
  intro g hg a b
  refine (hF _ (he.comp (hg.comp hd)) (fun i => invFun (d i) (a i)) fun i => invFun (d i) (b i)).trans
    (.of_eventuallyEq (bij.mono fun i bij => ?_))
  simp only [bij.1.map_swap, invFun_eq (bij.2 _)]

theorem Blind.recode [Attackers] (hF : Blind s F) (hd : Small s d) (he : Small s e) (bij : ∀* i, Bijective (d i))
    (inj : ∀* i, Injective (e i)) : Blind s fun i (g : X' i → Y' i) => F i fun x => e i (g (d i x)) :=
  ⟨Observer.recode hF.observer hd he, hF.swaps.recode hd he bij, hF.names.recode hd he inj⟩

end

/-- With one half fixed, the other is a table in which all swaps go unnoticed. -/
theorem BlindToSwapsInHalves.half [∀ i, DecidableEq (X i)] {F : ∀ i, (Bool × X i → Y i) → ℝ}
    (hF : BlindToSwapsInHalves s F) (half : Bool) {other : ∀ i, X i → Y i} (h : Small s other) :
    BlindToSwaps s fun i (g : X i → Y i) => F i fun x => if x.1 = half then g x.2 else other i x.2 := by
  refine fun g hg a b => (hF _ (by small) half a b).trans (.of_eq fun i => congrArg (F i) (funext fun x => ?_))
  obtain ⟨c, x⟩ := x
  simp only [Equiv.swap_apply_def]
  grind

end LossyFunctions
