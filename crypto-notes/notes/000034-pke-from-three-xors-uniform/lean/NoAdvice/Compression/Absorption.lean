import NoAdvice.Compression.PublicSet
import NoAdvice.Method.Private
import NoAdvice.Shifts.Notions
import ThreeXors.Compression.Noise.AbsorptionAndTranslation

/-! # Absorption and translation

Noise that hides a uniform shift hides every shift that an algorithm computes from the tables it is given. So the noise
absorbs multiples of its argument, and the noise of the mirror image hides a known summand of the argument. This is the
first part of Proposition 20.1. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 8192
open scoped NoAdvice.ContextFirst NoAdvice.Fast
namespace NoAdvice
open Pke Pke.Keys Pke.BiasedNoise Pke.BiasedNoise.Chart Unif
reuse Pke.BiasedNoise.Chart in ThreeXors.Compression.Noise.AbsorptionAndTranslation :
  fold_mul law_withFrame frameShift N_withFrame_add

/-! ## Equalities of laws -/

namespace Compression
variable {X G ι : Type} [Fintype X] [Fintype G] [Fintype ι] (U : ι → Keys.Sub X) {A B : BiasedNoise.Chart X G} (g₀ : G)
  (z : Tables A B → Option B.Lane → Table X) (m : Table X)

/-- The map of the reduction. It computes the shift z from the tables in the view, adds it to the noise on the public
set, and folds the result into one table. -/
def addShift (v : (ι → Table X) × Tables A B × (Option B.Lane → Table X)) : (ι → Table X) × Table X × Table X :=
  (v.1, zeros v.1, fold fun o => v.2.2 o + zeros v.1 * z v.2.1 o)

/-- The noise with the argument m, shifted by z before it is folded. -/
def shiftedNoise : Law (Table X) := law fun ω : Chart.Coins A B × Chart.Coins B A =>
  fold (N (ω.1.val.withFrame g₀ m) ω.2.val + z (ω.1.val.withFrame g₀ m))

theorem shiftedNoise_zero : shiftedNoise (A := A) (B := B) g₀ (fun _ _ => 0) m = law (block A B g₀ m) := by
  simp only [shiftedNoise, ← Pi.zero_def, Pi.zero_apply, add_zero]
  rfl

theorem addShift_view (s ω u) : addShift z (view U A B g₀ m s ω u) =
    (fun i => (s i : Table X), zeros fun i => (s i : Table X),
      fold (N (ω.1.val.withFrame g₀ m) ω.2.val + (u + z (ω.1.val.withFrame g₀ m))) *
        zeros fun i => (s i : Table X)) := by
  simp only [addShift, view, ← mul_add, fold_mul, add_assoc]
  rfl

/-- From the view without a shift, the reduction makes the noise shifted by z. -/
theorem addShift_real : seenOn (seedAtom U) (shiftedNoise g₀ z m) =
    (law fun p : _ × _ => view U A B g₀ m p.1 p.2 0).map (addShift z) := by
  simp only [seenOn, seedAtom, shiftedNoise, ← unifOn_pi, law_map, law_bind, addShift_view, zero_add]
  exact Eq.symm (law_prod _)

/-- In the view with a uniform shift, adding z makes no difference. -/
theorem addShift_uniform (mem : ∀ ω : Chart.Coins A B, z (ω.val.withFrame g₀ m) ∈ A.shifts B m) :
    (law fun p : (_ × _) × A.shifts B m => view U A B g₀ m p.1.1 p.1.2 p.2).map (addShift fun _ _ => 0) =
      (law fun p : (_ × _) × A.shifts B m => view U A B g₀ m p.1.1 p.1.2 p.2).map (addShift z) := by
  rw [law_map, law_map, ← law_comp_snd fun p : _ × Chart.Coins A B × _ => law_add_right (⟨_, mem p.2.1⟩ : A.shifts B m)]
  simp only [addShift_view, Submodule.coe_add, ← Pi.zero_def, Pi.zero_apply, add_zero]

variable {g₀} in
/-- The coin of one chart at g₀ serves as the mark, and that of the other is drawn first. -/
theorem law_mirror (pointed : B.Pointed g₀) (Ψ : Tables B A → Tables A B → Table X) :
    (law fun p : A.S × Chart.Coins B A × Chart.Coins A B => Ψ (p.2.1.val.withFrame g₀ p.1) p.2.2.val) =
      law fun p : A.M B g₀ × Chart.Coins A B × Chart.Coins B A => Ψ p.2.2.val (p.2.1.val.withFrame g₀ p.1) := by
  rw [law_withFrame (by rw [M, pointed.H_eq, sup_bot_eq]) fun T (ω : Chart.Coins A B) => Ψ T ω.val,
    law_withFrame rfl fun T' (ω : Chart.Coins B A) => Ψ ω.val T', ← law_equiv (Equiv.prodComm _ _)]
  rfl

end Compression

/-! ## The reductions -/

namespace SecureShifts
open Compression
variable {α : Type} [HasInput α] {e : α → Unif.Tree} {X ι : α → Type} [∀ a, Fintype (X a)] [∀ a, Coded (X a)]
  [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] {G : Type} [Coded G] [Fintype G] {g₀ : G} {U : ∀ a, ι a → Keys.Sub (X a)}
  {A B : ∀ a, BiasedNoise.Chart (X a) G} [∀ a, Coded (A a).Plane] [∀ a, Coded (B a).Plane]
  (h : SecureShifts e U A B g₀) (points : Unif.Listed e fun a => X a → F2) (hι : Unif.Listed e ι)
  (planes : Unif.Listed e fun a => (B a).Plane)
include h points hι planes

/-- A computed shift z goes unnoticed: both sides look like the noise with a uniform shift. -/
theorem shifted {κ : α → Type} [∀ a, Coded (κ a)] {c : ∀ a, Table (X a) × κ a → Prop}
    (z : ∀ a, Table (X a) × κ a → Tables (A a) (B a) → Option (B a).Lane → Table (X a))
    (mem : ∀ a k, c a k → ∀ ω : Chart.Coins (A a) (B a), z a k (ω.val.withFrame g₀ k.1) ∈ (A a).shifts (B a) k.1)
    (hz : PTime (ext e fun a => (Table (X a) × κ a) × Tables (A a) (B a)) fun p => z p.1 p.2.1 p.2.2) :
    AlikeOn e (fun a => seedAtom (U a)) c (fun a k => law (block (A a) (B a) g₀ k.1))
      fun a k => shiftedNoise g₀ (z a k) k.1 := by
  have views := Secure.pull h (e' := sub (ext e fun a => Table (X a) × κ a) fun p => c p.1 p.2)
    fun p => ⟨p.1.1, p.1.2.1⟩
  have plain := views.map (fun _ => addShift fun _ _ => 0) (by unfold addShift zeros fold pairs; ptime)
  have moved := views.map (fun p => addShift (z p.1.1 p.1.2)) (by unfold addShift zeros fold pairs; ptime)
  have both := plain.trans (moved.symm.congr
    (fun p => addShift_uniform (U p.1.1) g₀ (z p.1.1 p.1.2) p.1.2.1 (mem _ _ p.2)) fun _ => rfl)
  exact both.congr (fun _ => (congrArg _ (shiftedNoise_zero ..).symm).trans (addShift_real ..))
    fun _ => addShift_real ..

/-- **Absorption.** The noise hides the product of its argument and a cofactor. -/
theorem absorption : AlikeOn e (fun a => seedAtom (U a)) (fun a (k : Table (X a) × Table (X a)) => k.2 ∈ (A a).P)
    (fun a k => law (block (A a) (B a) g₀ k.1)) fun a k => law fun ω => block (A a) (B a) g₀ k.1 ω + k.1 * k.2 := by
  have moved := h.shifted points hι planes (c := fun a (k : Table (X a) × Table (X a)) => k.2 ∈ (A a).P)
    (fun _ k _ o => o.elim (k.1 * k.2) fun _ => 0)
    (fun _ _ ok _ o _ => by cases o; exacts [Submodule.mem_map_of_mem ok, zero_mem _]) (by ptime)
  exact moved.special (fun _ k => k) fun _ _ ok =>
    ⟨ok, rfl, law_congr fun _ => by simp [block, E, fold, add_right_comm]⟩

/-- **Translation.** The noise of the mirror image, at a uniform mark, hides a known summand ξ of its argument. -/
theorem translation (pointed : ∀ a, (B a).Pointed g₀) (frame : PTime e fun a => (B a).frame)
    (marks : NoAdvice.Coins e fun a => (A a).M (B a) g₀) : AlikeOn e (fun a => seedAtom (U a))
    (fun a ξ => ξ ∈ (A a).P ∧ ∀ l, (B a).frame l = g₀ → ∀ p ∈ (B a).L l, ξ * p ∈ (B a).C l)
    (fun a ξ => law fun p : (A a).S × _ => block (B a) (A a) g₀ (p.1 + ξ) p.2)
    fun a _ => law fun p : (A a).S × _ => block (B a) (A a) g₀ p.1 p.2 := by
  classical
  -- Adding ξ to the mark of one chart is a shift for the other.
  have moved := h.shifted points hι planes (c := fun a (k : Table (X a) × Table (X a)) =>
      k.2 ∈ (A a).P ∧ ∀ l, (B a).frame l = g₀ → ∀ p ∈ (B a).L l, k.2 * p ∈ (B a).C l) (fun _ k => frameShift g₀ k.2)
    (fun a k ok ω o _ => by
      rcases o with _ | l
      · exact ⟨k.2, ok.1, by simp [frameShift, Tables.withFrame, Tables.m, mul_comm]⟩
      · simp only [frameShift, Option.elim]
        split_ifs with eq
        · rw [Tables.w, Tables.withFrame, Function.update_of_ne (by simp)]
          exact ok.2 l eq _ (ω (.inr (.inr (.inr l)))).2
        · exact zero_mem _) (by unfold frameShift Tables.m Tables.w; ptime)
  -- The reduction draws the mark of the other chart.
  refine moved.symm.step points (fun a => (A a).M (B a) g₀) (fun _ ξ m => (m, ξ)) (fun _ _ _ => 0) (fun _ _ _ ok => ok)
    (fun a ξ => ?_) fun a _ => ?_
  · have left := law_mirror (A := A a) (pointed a) fun T T' => E (T.withFrame g₀ (T.m g₀ + ξ)) T'
    have again (T : Tables (B a) (A a)) (m) : (T.withFrame g₀ m).withFrame g₀ ((T.withFrame g₀ m).m g₀ + ξ) =
      T.withFrame g₀ (m + ξ) := by simp [Tables.withFrame, Tables.m]
    simp only [again] at left
    refine (left.trans (law_prod _)).trans (Law.bind_congr _ fun m => law_congr fun ω => Eq.trans ?_ (zero_add _).symm)
    dsimp only
    rw [E_comm, E, N_withFrame_add (pointed a)]
  · exact ((law_mirror (A := A a) (pointed a) E).trans (law_prod _)).trans (Law.bind_congr _ fun m => law_congr fun ω =>
      (E_comm ..).trans (zero_add _).symm)

end SecureShifts
end NoAdvice
