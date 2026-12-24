import RingLPN.Detector.Estimate
import RingLPN.Programs.Samplers

/-! # The detector runs in polynomial time (Lemmas 5.1 and 5.6) -/

noncomputable section
namespace RingLPN
open Complexity Cryptography

variable {α : Type} {e : α → Tree} {Q : α → Type} [∀ a, Coded (Q a)] {O : ∀ a, Q a → Law F2}
  {n ℓ K k r t : α → ℕ} [∀ a, NeZero (n a)] {μ : α → ℝ} {D : ∀ a, Distinguisher (n a) (ℓ a)} {i : ∀ a, Fin (ℓ a)}
  {j : ∀ a, ZMod (n a)} {S : ∀ a, Samples (n a) (ℓ a)}

@[ptime] theorem ptime_addErrors {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Finite (ι a)] {S : ∀ a, ι a → R (n a) × R (n a)}
    {y : ∀ a, ι a → R (n a)} (hn : PTime e n) (hS : PTime e S) (hy : PTime e y) :
    PTime e fun a => addErrors (S a) (y a) := by
  have := hy.listed
  unfold addErrors; ptime

@[ptime] theorem ptime_errorAt (hn : PTime e n) (hℓ : PTime e ℓ) (hi : PTime e i) (hj : PTime e j) :
    PTime e fun a => errorAt (i a) (j a) :=
  PTime.congr (f := fun a i' => if i' = i a then mono (j a) else 0) (by ptime) fun _ => funext fun _ => Pi.single_apply ..

@[ptime] theorem ptime_move {π : ∀ a, Affine (n a)} {x : ∀ a, Errors (n a) (ℓ a)} (hn : PTime e n) (hℓ : PTime e ℓ)
    (hi : PTime e i) (hπ : PTime e π) (hx : PTime e x) : PTime e fun a => move (i a) (π a) (x a) := by unfold move; ptime

@[ptime] theorem puniform_nonzero [∀ a, Fact (n a).Prime] (hn : PTime e n) :
    PUniform e fun a => {x : ZMod (n a) // x ≠ 0} := by
  have val (a : α) (i : Fin (n a - 1)) : ((i.val + 1 : ℕ) : ZMod (n a)).val = i.val + 1 := ZMod.val_cast_of_lt (by omega)
  have computed : PTime (ext e fun a => Fin (n a - 1)) fun p => ((p.2.val + 1 : ℕ) : ZMod (n p.1)) := by ptime
  refine puniform_of_bijective (puniform_fin (k := fun a => n a - 1) (by ptime) fun a =>
    Nat.sub_pos_of_lt (Fact.out : (n a).Prime).one_lt)
    (fun a i => ⟨(i.val + 1 : ℕ), fun zero => by have := val a i; rw [zero, ZMod.val_zero] at this; omega⟩)
    computed fun a => ⟨fun i j eq => ?_, fun x => ?_⟩
  · have := congrArg (·.val.val) eq
    simp only [val] at this
    omega
  · have pos : x.val.val ≠ 0 := mt (ZMod.val_eq_zero _).1 x.2
    have lt := x.val.val_lt
    exact ⟨⟨x.val.val - 1, by omega⟩, Subtype.ext (ZMod.val_injective _ ((val a _).trans (Nat.succ_pred pos)))⟩

@[ptime] theorem oApprox_symmetrized [∀ a, Fact (n a).Prime] (hn : PTime e n) (hℓ : PTime e ℓ)
    (hD : OApprox (ext e fun a => Samples (n a) (ℓ a)) (fun p => D p.1 p.2) fun p => O p.1) (hi : PTime e i)
    (ht : PTime e t) (hS : PTime e S) : OApprox e (fun a => symmetrized (D a) (i a) (t a) (S a)) O := by
  unfold symmetrized hybrid; ptime

@[ptime] theorem oApprox_padded (hn : PTime e n) (hℓ : PTime e ℓ)
    (hD : OApprox (ext e fun a => Samples (n a) (ℓ a)) (fun p => D p.1 p.2) fun p => O p.1) (hμ : PLevel e μ n)
    (hr : PTime e r) (hS : PTime e S) : OApprox e (fun a => padded (D a) (μ a) (r a) (S a)) O := by
  unfold padded errors; ptime

@[ptime] theorem oApprox_estimateScore (hn : PTime e n) (hℓ : PTime e ℓ)
    (hD : OApprox (ext e fun a => Samples (n a) (ℓ a)) (fun p => D p.1 p.2) fun p => O p.1) (hi : PTime e i)
    (hK : PTime e K) (hμ : PLevel e μ n) (hk : PTime e k) (hr : PTime e r) (hj : PTime e j) (hS : PTime e S) :
    OApprox e (fun a => estimateScore (D a) (i a) (K a) (μ a) (k a) (r a) (j a) (S a)) O := by
  unfold estimateScore estimateFingerprint errors; ptime

end RingLPN
