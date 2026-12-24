import Shared.Complexity.PolyTime.Calculus.Algebra
import SpnFromLpn.Belt.Wiring
import SpnFromLpn.Explicit.Gates

/-! # The bit permutation is computed from the round function in polynomial time -/

namespace SpnFromLpn
open Complexity Equiv

universe u
variable {α : Type u} {e : α → Tree} {k ℓ : α → ℕ} {Φ : ∀ a, KeyedCircuit (Register (k a) ⊕ Register (k a))}

@[ptime] theorem ptime_boxes (hk : PTime e k) (hΦ : PTime e Φ) : PTime e fun a => boxes (Φ a) := by
  unfold boxes
  ptime

namespace Belt

variable {z : ∀ a, Fin 8 × Register (k a)} {g : ∀ a, KeyedGate (Fin 8 × Register (k a))}

theorem ptime_swap {x y : ∀ a, Fin 8 × Register (k a)} (hx : PTime e x) (hy : PTime e y) (hz : PTime e z) :
    PTime e fun a => swap (x a) (y a) (z a) :=
  (PTime.ite (PDec.eq hz hx) hy (PTime.ite (PDec.eq hz hy) hx hz)).congr fun _ => swap_apply_def ..

theorem ptime_idleStation (hk : PTime e k) (hz : PTime e z) : PTime e fun a => idleStation (z a) := by
  suffices ∀ f, PTime e fun a => sideBySide f (z a) from this pattern
  intro f
  have deck := PTime.finProdFinEquiv_symm (m := fun _ => 3) hk hz.snd.fst
  have seat := (PTime.of_finite (e := e) f).subst (f := fun _ => f) (hz.fst.pair (deck.fst.pair hz.snd.snd))
  exact seat.fst.pair ((PTime.finProdFinEquiv (m := fun _ => 3) hk (seat.snd.fst.pair deck.snd)).pair seat.snd.snd)

theorem ptime_station (hk : PTime e k) (hg : PTime e g) (hz : PTime e z) : PTime e fun a => station (g a) (z a) := by
  have input (j : Fin 4) : PTime e fun a => idleStation (0, (g a).fst.2.1, j) := ptime_idleStation hk (by ptime)
  simp only [station, exchange, Perm.mul_apply, displaced, KeyedGate.map, boxGate]
  exact ptime_swap (input 0) (KeyedGate.ptime_fst hg) <| ptime_swap (input 1) (KeyedGate.ptime_snd hg) <|
    ptime_swap (input 2) (KeyedGate.ptime_target hg) (ptime_idleStation hk hz)

@[ptime] theorem ptime_placeAt {i : ∀ a, Fin (ℓ a)} {c : α → Fin 8} (hi : PTime e i) (hc : PTime e c) :
    PTime e fun a => placeAt (i a) (c a) :=
  .of_val (PTime.congr (by ptime) fun a => val_placeAt (i a) (c a))

@[ptime] theorem ptime_frontGate {i : ∀ a, Fin (Φ a).length} (hΦ : PTime e Φ) (hi : PTime e i) :
    PTime e fun a => frontGate (Φ a) (i a) := by
  unfold frontGate
  ptime

theorem ptime_inStations {p : ∀ a, Place (Φ a).length × Register (k a)} (hk : PTime e k) (hΦ : PTime e Φ) (hp : PTime e p) :
    PTime e fun a => inStations (fun i => station (frontGate (Φ a) i)) (p a) := by
  have moved : PTime (sub e fun a => (p a).1.val / 8 < (Φ a).length) fun a =>
      station (frontGate (Φ a.1) ⟨_, a.2⟩) (⟨(p a.1).1.val % 8, Nat.mod_lt _ (by decide)⟩, (p a.1).2) :=
    ptime_station hk.restrict (by ptime) (by ptime)
  unfold inStations
  exact PTime.dite (by ptime) ((ptime_placeAt (by ptime) moved.fst).pair moved.snd) hp.restrict

theorem ptime_layout {s : ∀ a, Fin (boxes (Φ a)) × Fin 4} (hk : PTime e k) (hΦ : PTime e Φ) (hs : PTime e s) :
    PTime e fun a => layout (Φ a) (s a) := by
  have box := PTime.finProdFinEquiv_symm (m := fun a => 8 * (Φ a).length + 1) ((PTime.const 3).mulNat hk) hs.fst
  have place : PTime e fun a => (deal (Φ a) (s a).1).1 := .of_val box.fst.finVal
  exact ptime_inStations hk hΦ (place.pair (box.snd.pair hs.snd))

end Belt

open Belt in
/-- The bit at one input of an S-box moves to the input that sits eight places further on, which a search finds. -/
@[ptime] theorem ptime_belt (hk : PTime e k) (hΦ : PTime e Φ) : PTime e fun a => belt (Φ a) := by
  have inputs : Listed e fun a => Fin (boxes (Φ a)) × Fin 4 := by ptime
  have seats : PTime e fun a s => layout (Φ a) s := .lam inputs (ptime_layout hk.weaken hΦ.weaken .var)
  have positions : Listed e fun a => Place (Φ a).length × Register (k a) := by ptime
  have next : PTime e fun a (z : Place (Φ a).length × Register (k a)) => (z.1 + (8 : ℕ), z.2) := by ptime
  change PTime e fun a s => belt (Φ a) s
  exact .lam inputs (.app _ _ (PTime.equiv_symm positions seats).weaken (.app _ _ next.weaken seats.unlam))

end SpnFromLpn
