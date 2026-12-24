import Shared.Probability.Distance
import Shared.Probability.Uniform

/-! # Samples

LWE and learning with rounding have the same shape. A sample is a uniform vector `a` with a *label*, which is a randomized
function of the inner product of `a` and the secret. In the uniform case the label is computed from an unrelated uniform
residue. -/

noncomputable section
namespace DecodingToLWE
open Matrix
variable {q n : ℕ} [NeZero q] {L : Type}

/-- A vector of `n` residues and a label. -/
abbrev Sample (q n : ℕ) (L : Type) := (Fin n → ZMod q) × L

/-- A uniform vector `a` with a label drawn from `label a`. -/
def labelled (label : (Fin n → ZMod q) → Law L) : Law (Sample q n L) := (unif _).bind fun a => (label a).map (a, ·)

/-- A sample for the secret `x`. -/
def realSample (label : ZMod q → Law L) (x : Fin n → ZMod q) := labelled fun a => label (a ⬝ᵥ x)

/-- A sample whose label has nothing to do with its vector. -/
def unrelatedSample (n : ℕ) (label : ZMod q → Law L) := labelled fun _ : Fin n → ZMod q => (unif (ZMod q)).bind label

/-- The label of LWE: add an error from `ψ`. -/
def plusError (ψ : Law (ZMod q)) (z : ZMod q) : Law (ZMod q) := ψ.map (z + ·)

theorem unif_bind_plusError (ψ : Law (ZMod q)) : (unif (ZMod q)).bind (plusError ψ) = unif (ZMod q) := Law.ext' fun f =>
  ((unif (ZMod q)).ex_comm ψ fun z e => f (z + e)).trans <|
    (ψ.ex_congr fun e => ex_unif_comp (law_add_right e) f).trans (ψ.ex_const _)

theorem close_realSample {ψ ψ' : Law (ZMod q)} {η : ℝ} (h : Close η ψ ψ') (x : Fin n → ZMod q) :
    Close η (realSample (plusError ψ) x) (realSample (plusError ψ') x) :=
  Close.bind (unif (Fin n → ZMod q)) fun a => (h.map (a ⬝ᵥ x + ·)).map (a, ·)

/-- Samples, arranged as a matrix and a right-hand side. -/
def asSystem {m : ℕ} (v : Fin m → Sample q n L) : Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → L) :=
  (of fun i => (v i).1, fun i => (v i).2)

/-- A system of `m` independent samples. -/
def systemOf (m : ℕ) (μ : Law (Sample q n L)) := (μ.iid (Fin m)).map asSystem

theorem unif_matrix (ι : Type) [Fintype ι] [DecidableEq ι] :
    unif (Matrix ι (Fin n) (ZMod q)) = ((unif (Fin n → ZMod q)).iid ι).map of :=
  (law_bijective of.bijective).symm.trans (congrArg (Law.map · of) (unif_fun _ _))

theorem systemOf_labelled (m : ℕ) (label : (Fin n → ZMod q) → Law L) : systemOf m (labelled label) =
    (unif (Matrix (Fin m) (Fin n) (ZMod q))).bind fun A => (Law.pi fun i => label (A i)).map (A, ·) := by
  rw [unif_matrix]
  simp only [systemOf, labelled, Law.iid, Law.pi_bind, Law.pi_map]
  rfl

end DecodingToLWE
