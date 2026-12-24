import NoAdvice.Method.FastTime
import NoAdvice.Shifts.Rules

/-! # The noise is computed from its tables

The distinguisher sees the seed, the given tables, and the noise polynomial at the common zeros of the seed. This view
is a short formula in the revealed tables and the free parts (Lemma 19.1(c)). -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Pke.IndependentFactors.Shift Unif Classical
open BiasedNoise Fast
fold_notions

variable {α G : Type} [Coded G] [Fintype G] {e : α → Unif.Tree} {X ι : α → Type} [∀ a, Coded (X a)] [∀ a, Fintype (X a)]
  [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] {A B : ∀ a, Chart (X a) G} [∀ a, Coded (A a).Plane] [∀ a, Coded (B a).Plane]
  {T : ∀ a, Chart.Tables (A a) (B a)} {m₀ : ∀ a, Table (X a)} {g₀ : G}

@[ptime] theorem ptime_withFrame (hT : PTime e T) (hm : PTime e m₀) : PTime e fun a => (T a).withFrame g₀ (m₀ a) := by
  unfold Chart.Tables.withFrame; ptime

variable (hZ : Unif.Listed e fun a => X a → F2)
include hZ

@[ptime] theorem ptime_zeros {κ : ∀ a, ι a → Table (X a)} (hκ : PTime e κ) : PTime e fun a => zeros (κ a) := by
  have := hκ.listed
  unfold zeros; ptime

@[ptime] theorem ptime_planeSum {z : ∀ a, ι a × Bool → Table (X a)} (hι : Unif.Listed e ι) (hz : PTime e z) :
    PTime e fun a => Chart.pairs (z a) := by unfold Chart.pairs; ptime

variable (hA : UChart e A) (hB : UChart e B)

include hA in
theorem ptime_chartLane {p : ∀ a, (A a).Lane → Table (X a)} (hT : PTime e T) (hp : PTime e p) :
    PTime e fun a => (T a).lane (p a) := by
  have ⟨_, _, _⟩ := hA
  unfold Chart.Tables.lane Chart.Tables.offset Chart.Tables.m Chart.Tables.t Chart.Tables.q; ptime

include hA hB

theorem ptime_noise {T' : ∀ a, Chart.Tables (B a) (A a)} (hT : PTime e T) (hT' : PTime e T') :
    PTime e fun a => Chart.N (T a) (T' a) := by
  have := hA.planes; have := hB.planes
  have := ptime_chartLane hZ hA (p := fun a => (T' a).w) hT (by unfold Chart.Tables.w; ptime)
  have := ptime_chartLane hZ hB (p := fun a => (T a).w) hT' (by unfold Chart.Tables.w; ptime)
  unfold Chart.N Chart.Tables.m; ptime

/-- The view of the distinguisher is computed from the revealed tables u and the free parts f. -/
theorem ptime_viewOf {β : α → F2} {f : ∀ a, Free (A a) (B a)} {u : ∀ a, Shift.Listed (ι a) (A a) (B a) → Table (X a)}
    (hι : Unif.Listed e ι) (hm : PTime e m₀) (hβ : PTime e β) (hf : PTime e f) (hu : PTime e u) :
    PTime e fun a => viewOf g₀ (m₀ a) (β a) (f a) (u a) := by
  have := hA.planes; have := hB.planes
  have hidden : PTime e fun a => others (f a) (u a) := PTime.congr (f := fun a =>
    Sum.elim (fun g => (f a).1 g + u a (.inr (.inr (.inr (.inl g))))) <| Sum.elim (fun l => ((f a).2 l).1) <|
      Sum.elim (fun x => u a (.inr (.inr (.inr (.inr (.inl x)))))) fun l => u a (.inr (.inr (.inr (.inr (.inr l))))))
    (by ptime) fun _ => funext (by rintro (_ | _ | _ | _) <;> rfl)
  have := ptime_noise hZ hA hB (T := fun a => Chart.Tables.withFrame (fun j => u a (.inr (.inl j))) g₀ (m₀ a))
    (by ptime) hidden
  have : PTime e fun a => shiftOf (m₀ a) (u a) := by unfold shiftOf; ptime
  unfold viewOf onZeros; ptime

end NoAdvice.Shifts
