import LatticeGap.Decoder.Decoder
import LatticeGap.Scheme.Efficient
import LatticeGap.Simulation.Efficient
/-! # The decoder is a polynomial-time reduction -/
noncomputable section
namespace LatticeGap
open Complexity Cryptography Matrix

variable {α : Type} {e : α → Tree} {n ℓ j : α → ℕ}

/-! ## The simulator for a whole view -/

section
variable {q : ∀ a, Modulus (n a)} {Q : ∀ a, Query (n a)} {s : ∀ a, Step (n a)}

theorem papprox_withMessage {key : ∀ a, Law (Mat (n a) (q a).val × Vec (n a) (q a).val)} {μ : α → F2} (hn : PTime e n)
    (hq : PTime e q) (hkey : PApprox e key) (hμ : PTime e μ) : PApprox e fun a => withMessage (key a) (μ a) := by
  unfold withMessage
  ptime

@[ptime] theorem papprox_stepSimulator (hn : PTime e n) (hq : PTime e q) (hs : PTime e s) (hQ : PTime e Q) :
    PApprox e fun a => stepSimulator (q a) (s a) (Q a) := by
  refine PApprox.congr (ν := fun a => if s a = none then cipherSimulator (q a) (Q a) else
    withMessage (keySimulator (q a) (Q a) ((s a).elim 0 fun p => p.2.val)) ((s a).elim 0 fun p => p.1)) ?_
    fun a => by cases s a <;> rfl
  exact .ite (by ptime) (papprox_cipherSimulator hn hq hQ)
    (papprox_withMessage hn hq (papprox_keySimulator hn hq hQ (by polytime)) (by polytime))

@[ptime] theorem papprox_embed {x : ∀ a, Exchange (n a) (q a).val} (hn : PTime e n) (hq : PTime e q) (hℓ : PTime e ℓ)
    (hj : PTime e j) (hx : PTime e x) : PApprox e fun a => embed (ℓ a) (j a) (x a) := by
  unfold embed honest writeView
  polytime

@[ptime] theorem papprox_simulator (P : PrimeChoice) (hn : PTime e n) (hℓ : PTime e ℓ) (hj : PTime e j) (hs : PTime e s)
    (hQ : PTime e Q) : PApprox e fun a => simulator P (ℓ a) (j a) (s a) (Q a) :=
  papprox_bind_modulus P (junk := fun _ => ((⟨0⟩, fun _ _ => ⟨0⟩, fun _ _ => ⟨0⟩), fun _ => (fun _ => ⟨0⟩, 0))) hn
    (by ptime) (by ptime) (by polytime)

end

/-! ## The normal form -/

section
variable {t : α → Target} {d : α → ℚ}

@[ptime] theorem btime_gram_inv {G : ∀ a, Gram (n a)} {i j : ∀ a, Fin (n a)} (hn : PTime e n) (hG : PTime e G)
    (hi : PTime e i) (hj : PTime e j) : BTime e fun a => (G a).rat⁻¹ (i a) (j a) :=
  btime_inv hn (by simp only [Gram.rat, of_apply]; polytime) hi hj

@[ptime] theorem ptime_digitsNeeded {G : ∀ a, Gram (n a)} (hn : PTime e n) (hG : PTime e G) :
    PTime e fun a => digitsNeeded (G a) :=
  (BTime.log2 (by polytime)).succ

@[ptime] theorem btime_paddedBasis {i : ∀ a, Fin (n a)} {k : ∀ a, Fin (t a).basis.dim ⊕ Fin (n a)} (hn : PTime e n)
    (ht : PTime e t) (hd : BTime e d) (hi : PTime e i) (hk : PTime e k) :
    BTime e fun a => paddedBasis (n a) (t a) (d a) (i a) (k a) := by
  simp only [paddedBasis, of_apply]
  polytime

@[ptime] theorem ptime_normalGram (hn : PTime e n) (ht : PTime e t) (hd : BTime e d) :
    PTime e fun a => normalGram (n a) (t a) (d a) :=
  show PTime e fun a (i k : Fin (n a)) =>
    Binary.mk (∑ j, paddedBasis (n a) (t a) (d a) i j * paddedBasis (n a) (t a) (d a) k j) by polytime

end

/-! ## The decoder -/

section
variable {x : α → Input}

@[ptime] theorem ptime_accuracy (hx : PTime e x) : PTime e fun a => (x a).accuracy := by polytime

@[ptime] theorem ptime_grid (hx : PTime e x) : PTime e fun a => (x a).grid := by polytime

@[ptime] theorem ptime_repetitions (hx : PTime e x) : PTime e fun a => (x a).repetitions := by polytime

@[ptime] theorem btime_ofDigits {l : ∀ a, List (Fin (n a) → F2)} {i : ∀ a, Fin (n a)} (hn : PTime e n) (hl : PTime e l)
    (hi : PTime e i) : BTime e fun a => ofDigits (l a) (i a) := by
  polytime

end

/-- The decoder can be run as a polynomial-time reduction, with an error of at most `2 ^ (-n - 1)`. -/
theorem exists_reduction_decode (P : PrimeChoice) :
    ∃ R : Reduction Input (fun x => View x.n x.ℓ) (fun x => Fin x.target.basis.dim → Binary ℤ), R.IsPolyTime ∧
      ∀ x D, Close (1 / 2 ^ (x.n + 1)) (R.run x D) (x.decode P D) := by
  refine exists_reduction (I := Input.Question) (Y := fun x => Fin x.n → F2)
    (ask := fun x digits i => x.ask P digits i.1)
    (rule := fun x => readParities x.accuracy) (finish := Input.answer) (κ := fun x => x.n + 1)
    (rounds := fun x => digitsNeeded (normalGram x.n x.target x.radius.val)) (by polytime) ?_ ?_ ?_ (by polytime)
    (by polytime)
  · unfold Input.ask
    polytime
  · unfold readParities
    polytime
  · unfold Input.answer IntBasis.point
    polytime

end LatticeGap
