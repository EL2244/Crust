import PlantedClique.Machines.Roots
import PlantedClique.TensorPca.Precision.Run

/-!
# The steps of one party take polynomial time

`RealTime` says that a machine can compute a real number to any precision, and `PApprox` that it can sample a law to any
precision. This file has a rule for the tactic `polytime` for each operation of a run. The same tactic proves most of
them, by following the definition.
-/

noncomputable section

namespace PlantedClique

open Complexity Cryptography Matrix

variable {α : Type} {e : α → Tree} {k m L S : α → ℕ} {H : ∀ a, Network (k a)} {u : ∀ a, Fin (k a)}

/-! ## Networks as inputs -/

namespace Network

theorem fields_injective {k : ℕ} : Function.Injective fun H : Network k => (⇑H.next, H.mate) := by
  rintro ⟨⟩ ⟨⟩ same
  simpa using same

/-- A machine receives a network as the tables of its two maps. -/
instance {k : ℕ} : Coded (Network k) := .comap _ fields_injective

@[ptime] theorem ptime_next (hH : PTime e H) (hu : PTime e u) : PTime e fun a => (H a).next (u a) :=
  .app (fun a => (H a).next) u (PTree.fst hH) hu

@[ptime] theorem ptime_mate (hH : PTime e H) (hu : PTime e u) : PTime e fun a => (H a).mate (u a) :=
  .app (fun a => (H a).mate) u (PTree.snd hH) hu

@[ptime] theorem ptime_edge {l : α → Fin 3} (hH : PTime e H) (hu : PTime e u) (hl : PTime e l) :
    PTime e fun a => (H a).edge (u a) (l a) :=
  .app (fun a => (H a).edge (u a)) l (by unfold edge; polytime) hl

end Network

namespace Pca.Rounded

variable {I J : α → Type} [∀ a, Coded (I a)] [∀ a, Fintype (I a)] [∀ a, Coded (J a)] [∀ a, Fintype (J a)]
  {i : ∀ a, I a} {j : ∀ a, J a} {v : ∀ a, I a → ℝ} {A : ∀ a, Matrix (I a) (J a) ℝ}

/-! ## Reading and writing digits -/

@[ptime] theorem realTime_entries {d : ∀ a, Digits (S a) (I a)} (hS : PTime e S) (hd : PTime e d) (hi : PTime e i) :
    RealTime e fun a => entries (d a) (i a) := by
  unfold entries; polytime

@[ptime] theorem papprox_rounded (hS : PTime e S) (hI : Listed e I) (hv : RealTime (ext e I) fun p => v p.1 p.2) :
    PApprox e fun a => rounded (S a) (v a) := by
  unfold rounded; polytime

@[ptime] theorem papprox_roundedMatrix (hS : PTime e S) (hI : Listed e I) (hJ : Listed e J)
    (hA : RealTime (ext e fun a => I a × J a) fun p => A p.1 p.2.1 p.2.2) :
    PApprox e fun a => roundedMatrix (S a) (A a) :=
  papprox_rounded (v := fun a (q : I a × J a) => A a q.1 q.2) hS (hI.prod hJ) hA

/-! ## Signals and the first two messages -/

@[ptime] theorem realTime_unit (hS : PTime e S) (hI : Listed e I) (hv : RealTime (ext e I) fun p => v p.1 p.2)
    (hi : PTime e i) : RealTime e fun a => Rounded.unit (S a) (v a) (i a) := by
  unfold Rounded.unit; polytime

@[ptime] theorem papprox_sphere (hS : PTime e S) (hI : Listed e I) : PApprox e fun a => Rounded.sphere (S a) (I a) := by
  unfold Rounded.sphere; polytime

@[ptime] theorem realTime_nodeTensor {x : ∀ a, (H a).Edge → Digits (S a) (Fin (m a))} {c : ∀ a, Triple (m a)}
    (hS : PTime e S) (hH : PTime e H) (hx : PTime e x) (hu : PTime e u) (hc : PTime e c) :
    RealTime e fun a => nodeTensor (H a) (fun i => entries (x a i)) (u a) (c a) := by
  unfold nodeTensor; polytime

@[ptime] theorem papprox_withNoise (hS : PTime e S) (hL : PTime e L) (hI : Listed e I) (hJ : Listed e J)
    (hA : RealTime (ext e fun a => I a × J a) fun p => A p.1 p.2.1 p.2.2) :
    PApprox e fun a => Rounded.withNoise (S a) (L a) (A a) := by
  unfold Rounded.withNoise; polytime

/-! ## A turn -/

variable [∀ a, DecidableEq (J a)]

/-- The inverse square root is a power series (`Machines/Roots`), which converges on all inputs thanks to `shrink`. -/
@[ptime] theorem realTime_polar (hI : Listed e I) (hJ : Listed e J)
    (hA : RealTime (ext (ext e I) (J ·.1)) fun p => A p.1.1 p.1.2 p.2) (hi : PTime e i) (hj : PTime e j) :
    RealTime e fun a => Rounded.polar (A a) (i a) (j a) :=
  .matrix_mul hJ (by polytime) <| .inv_sqrt_one_sub
    (fun _ => (isHermitian_one.sub (isHermitian_gram _)).smul (IsSelfAdjoint.all _)) (fun _ => opNorm_shrink_le _)
    (by polytime) (by polytime) .var hj.weaken

variable [∀ a, DecidableEq (I a)]

@[ptime] theorem realTime_spanning {o : ∀ a, J a → ℝ} {G : ∀ a, I a × J a → ℝ} (hI : Listed e I) (hJ : Listed e J)
    (hv : RealTime (ext e I) fun p => v p.1 p.2) (ho : RealTime (ext e J) fun p => o p.1 p.2)
    (hG : RealTime (ext e fun a => I a × J a) fun p => G p.1 (p.2.1, p.2.2)) (hi : PTime e i) (hj : PTime e j) :
    RealTime e fun a => spanning (v a) (o a) (mat (G a)) (i a) (j a) := by
  unfold spanning; polytime

@[ptime] theorem realTime_basis {o : ∀ a, Digits (S a) (J a)} {G : ∀ a, Digits (S a) (I a × J a)} (hS : PTime e S)
    (hI : Listed e I) (hJ : Listed e J) (hv : RealTime (ext e I) fun p => v p.1 p.2) (ho : PTime e o) (hG : PTime e G)
    (hi : PTime e i) (hj : PTime e j) : RealTime e fun a => Rounded.basis (v a) (o a) (G a) (i a) (j a) := by
  unfold Rounded.basis; polytime

@[ptime] theorem papprox_announce (hS : PTime e S) (hL : PTime e L) (hI : Listed e I) (hJ : Listed e J)
    (hv : RealTime (ext e I) fun p => v p.1 p.2) : PApprox e fun a => Rounded.announce (J a) (S a) (L a) (v a) := by
  unfold Rounded.announce; polytime

end Pca.Rounded

end PlantedClique
