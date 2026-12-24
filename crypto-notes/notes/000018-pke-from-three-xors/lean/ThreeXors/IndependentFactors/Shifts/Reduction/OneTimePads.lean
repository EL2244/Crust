import ThreeXors.IndependentFactors.Shifts.Hybrids.RevealedTablesFromKeys
import Foundations.Bridge.Circuit
import Foundations.Math.TwoPow
import Foundations.Notions.ObfuscationLevels
import Foundations.PolyTime.Bits.Space
import Foundations.PolyTime.Calculus.Budget
import Foundations.Prob.Shared
import Foundations.Prob.SharedCirc

/-! # The one-time pads (Section 27.4)

The one-time pad of a ciphertext is a sum of tables of values of the weak pseudorandom function `prf`, one for each
hidden bit that its junta reads (`pads_points`). If the assignment of the ciphertext agrees with the hidden bits, the
pad depends only on the selected labels (`pads_of_active`). The other pads can be replaced without harm to the identity
(`Active.idle`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 512

namespace Pke.BiasedNoise.Shift

open Finset Pke.Keys

/-- The table of the values of `f` under the key `k`, where the tables `P` hold an evaluation point at every entry. -/
def padTable {X : Type} {κ π : ℕ} (f : V κ → V π → F2) (k : V κ) (P : Fin π → Table X) : Table X :=
  fun x => f k fun i => P i x

end Pke.BiasedNoise.Shift

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical BiasedNoise.Shift

namespace Whole
variable (S : Whole)

/-- The weak pseudorandom function that the pad circuit computes. -/
def prf (k : Pke.V S.κ) (r : Pke.V S.π) : F2 := S.Γ.pad.val r k S.Γ.d S.Γ.top

/-- Indices for the keys: a position of a hidden bit, and the number of a key within its labels. -/
abbrev KeyIx : Type := S.V × Fin (S.R + 2)

variable {S}

@[to_additive]
theorem prod_places {V M : Type} {U : Finset V} {t : ℕ} [CommMonoid M] (hS : #U ≤ t) (f : V → M) :
    ∏ i, (places U t i).elim 1 f = ∏ v ∈ U, f v := by
  classical
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (BiasedNoise.Shift.length_listing.le.trans hS)
  conv_rhs => rw [← BiasedNoise.Shift.toFinset_listing (U := U), List.prod_toFinset _ nodup_listing]
  rw [Fin.prod_univ_add, ← Fin.prod_univ_fun_getElem]
  simp [places, List.getElem?_eq_getElem (Fin.is_lt _)]

/-- Lays out evaluation points, given for each ciphertext and key, on the places of the decryption circuits. -/
noncomputable def points (a : S.Tri → S.KeyIx → Fin S.π → S.Tb) : S.Points :=
  fun q i => (places q.1.1.sel.S S.t i).elim 0 fun v => a q (v, q.1.1.part)

/-- A one-time pad is the sum, over the support of the junta, of tables of the weak pseudorandom function. -/
theorem pads_points (a) (Y : S.Lab) (q : S.Tri) :
    S.pads (points a) Y q = ∑ v ∈ q.1.1.sel.S,
      padTable S.prf (fun o => Y v (q.1.1.sel.vec q.1.2 v) (q.1.1.part, o)) (a q (v, q.1.1.part)) := by
  rw [← sum_places q.2.1.isSel.1, pads, padOf]
  refine sum_congr rfl fun i _ => ?_
  cases h : places q.1.1.sel.S S.t i with
  | none => rfl
  | some v =>
    simp only [Option.elim_some, points, h, Sel.vec_of_places h]
    exact funext (BiasedNoise.Layered.val_apply _ _ _ _ _)

/-- The one-time pad of an active ciphertext depends only on the selected labels. -/
theorem pads_of_active {c : S.Vec} {q : S.Tri} (h : q.1.2 = q.1.1.sel.at c) (P) (Y : S.Lab) :
    S.pads P Y q = S.padOf P (fun _ v => Y v (c v)) q := by
  rw [pads, padOf, padOf]
  refine sum_congr rfl fun i _ => ?_
  cases e : places q.1.1.sel.S S.t i with
  | none => rfl
  | some v => simp only [Option.elim_some, h, Sel.at, e]

/-- Open data stay active when the pads of the inactive ciphertexts are replaced by dummy pads. -/
theorem Active.idle {c y} (h : S.Active c y) (u) : S.Active c (y.1, y.2.1, S.idle c y.2.2 u) :=
  ⟨h.point, fun q => ite_mem.2 ⟨fun _ => h.pad q, fun _ => (u q).2⟩, fun q e => (ite_eq_left e).trans (h.active q e)⟩

variable {T : ℕ}

/-- The size of the weak pseudorandom function is at most its depth times the size of one level. -/
theorem hasCirc_prf (hT : S.Γ.d * BiasedNoise.Layered.levelSize S.W₁ ≤ T) :
    HasCirc (fun p : Pke.V S.π × Pke.V S.κ => S.prf p.2 p.1) T :=
  ((IsProj.apply S.Γ.top).comp_circ (S.Γ.pad.hasCirc_val S.Γ.d)).mono hT

end Whole

end Pke.IndependentFactors.Shift
