import TwoSource.GoodSeeds
import TwoSource.Seeded.Time
import Shared.Complexity.PolyTime.Calculus.Strings

/-!
# The voters' function runs in polynomial time

It makes one round for each bit of the extended advice and of its complement. A round calls at most four seeded
extractors, and the state keeps its length.
-/

noncomputable section

namespace TwoSource

open Complexity

variable {α : Type*} {e : α → Tree} {n d l s r : α → ℕ} {x : ∀ a, BitString (n a)} {advice : ∀ a, BitString (l a)}

@[ptime] theorem ptime_prefixOf (hd : PTime e d) (hx : PTime e x) : PTime e fun a => prefixOf (d a) (x a) := by
  have hn := PTime.of_listed_fin hx.listed
  show PTime e fun a (i : Fin (d a)) => if h : i.1 < n a then x a ⟨i, h⟩ else 0
  ptime

@[ptime] theorem ptime_withComplement (hadvice : PTime e advice) (hr : PTime e r) :
    PTime e fun a => withComplement (advice a) (r a) := by
  have hl := PTime.of_listed_fin hadvice.listed
  unfold withComplement
  ptime

@[ptime] theorem ptime_lookAhead {q : ∀ a, BitString (s a ^ 8)} {b : α → Bool} (hs : PTime e s) (hx : PTime e x)
    (hq : PTime e q) (hb : PTime e b) : PTime e fun a => (flipFlop (n a) (s a) (r a)).lookAhead (x a) (q a) (b a) := by
  simp only [FlipFlop.lookAhead, FlipFlop.late, FlipFlop.early, flipFlop]
  ptime

@[ptime] theorem ptime_advCB {y : ∀ a, BitString (s a ^ 11)} (hs : PTime e s) (hr : PTime e r) (hx : PTime e x)
    (hy : PTime e y) (hadvice : PTime e advice) : PTime e fun a => advCB (s a) (r a) (x a) (y a) (advice a) := by
  have hl := PTime.of_listed_fin hadvice.listed
  have state : PTime e fun a => (flipFlop (n a) (s a) (r a)).state (x a) (y a) (withComplement (advice a)) (2 * l a) :=
    .recurrence (σ := fun a => (flipFlop (n a) (s a) (r a)).state (x a) (y a) (withComplement (advice a)))
      (f := fun a j q => seededExt (s a ^ 2) (s a ^ 8) (y a)
        ((flipFlop (n a) (s a) (r a)).lookAhead (x a) q (withComplement (advice a) j)))
      (by ptime) (fun _ _ _ => rfl) (by ptime) (ptime_prefixOf (by ptime) hy) (by ptime)
  show PTime e fun a => seededExt (s a ^ 2) (r a) (x a)
    (prefixOf (s a ^ 6) ((flipFlop (n a) (s a) (r a)).state (x a) (y a) (withComplement (advice a)) (2 * l a)))
  ptime

@[ptime] theorem ptime_readSeed (hs : PTime e s) (hx : PTime e x) : PTime e fun a => readSeed (s a) (x a) := by
  unfold readSeed
  ptime

@[ptime] theorem ptime_hCB {seed : ∀ a, BitString (d a)} (hs : PTime e s) (hr : PTime e r) (hx : PTime e x)
    (hseed : PTime e seed) (hadvice : PTime e advice) : PTime e fun a => hCB (s a) (r a) (x a) (seed a) (advice a) := by
  unfold hCB
  ptime

end TwoSource
