import QuantumOracleQueries.Background.QuantumSampling.Exact
import Shared.Cryptography.Approximate.Permutations

/-!
# Distributions that a quantum computer samples approximately

The standard gates can neither apply every algebraic gate exactly nor choose exactly uniformly among three things. But they
come within any inverse polynomial. With the rules of this file, no error term appears until `QApprox.exists_sample` is used.
-/

noncomputable section
namespace QuantumOracleQueries
open Matrix Complexity Cryptography Shared.Quantum

/-- Given `e a` and a number `D` in unary, a quantum algorithm draws from `μ a` up to statistical distance `1 / (D + 1)`. -/
def QApprox {α : Type} (e : α → Tree) {Y : α → Type} [∀ a, Coded (Y a)] (μ : ∀ a, Law (Y a)) : Prop :=
  ∃ ν : ∀ p : Σ _ : α, ℕ, Law (Y p.1), QSample (ext e fun _ => ℕ) ν ∧ ∀ p, Close (1 / (p.2 + 1)) (ν p) (μ p.1)

namespace QApprox
variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {X Y ι : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)]
  [∀ a, Coded (ι a)] {μ μ' : ∀ a, Law (X a)}

protected theorem congr (h : QApprox e μ) (eq : ∀ a, μ' a = μ a) : QApprox e μ' := funext eq ▸ h

protected theorem pull (h : QApprox e μ) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : QApprox e' fun a => μ (φ a) :=
  let ⟨ν, hν, close⟩ := h
  ⟨fun p => ν ⟨φ p.1, p.2⟩, hν.pull _ (hφ.ext_map fun _ => ℕ), fun p => close ⟨φ p.1, p.2⟩⟩

/-- An exact sampler with a given precision. -/
theorem exists_sample (h : QApprox e μ) {D : α → ℕ} (hD : PTime e D) :
    ∃ ν : ∀ a, Law (X a), QSample e ν ∧ ∀ a, Close (1 / (D a + 1)) (ν a) (μ a) :=
  let ⟨ν, hν, close⟩ := h
  ⟨fun a => ν ⟨a, D a⟩, hν.pull (fun a => ⟨a, D a⟩) (PTime.ptree_ext (ι := fun _ => ℕ) hD), fun a => close ⟨a, D a⟩⟩

/-- A polynomial factor in the error does no harm. -/
theorem of_close {ν : ∀ p : Σ _ : α, ℕ, Law (X p.1)} {c : α → ℕ} (hν : QSample (ext e fun _ => ℕ) ν) (hc : PTime e c)
    (close : ∀ p, Close (c p.1 * (1 / (p.2 + 1))) (ν p) (μ p.1)) : QApprox e μ := by
  refine ⟨fun p => ν ⟨p.1, c p.1 * (p.2 + 1)⟩, hν⟪fun p => ⟨p.1, c p.1 * (p.2 + 1)⟩⟫, fun p => (close _).mono ?_⟩
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  simp

theorem of_classical (h : PApprox e μ) : QApprox e μ :=
  let ⟨ν, hν, close⟩ := h
  ⟨ν, .of_classical hν, fun p => (close p).mono <|
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.lt_two_pow_self)⟩

protected theorem map {f : ∀ a, X a → Y a} (h : QApprox e μ) (hf : PTime (ext e X) fun p => f p.1 p.2) :
    QApprox e fun a => (μ a).map (f a) :=
  let ⟨_, hν, close⟩ := h
  ⟨_, hν.map (f := fun p : Σ _ : α, ℕ => f p.1) (by ptime), fun p => (close p).map _⟩

protected theorem prod {μ' : ∀ a, Law (Y a)} (h : QApprox e μ) (h' : QApprox e μ') : QApprox e fun a => (μ a).prod (μ' a) :=
  let ⟨_, hν, close⟩ := h
  let ⟨_, hν', close'⟩ := h'
  of_close (X := fun a => X a × Y a) (hν.prod hν') (.const 2) fun p => ((close p).prod (close' p)).mono (by simp [two_mul])

/-- Polynomially many independent samples. Their errors add up. -/
protected theorem pi [∀ a, Finite (ι a)] {μ : ∀ a, ι a → Law (X a)} (hι : Listed e ι)
    (h : QApprox (ext e ι) fun p => μ p.1 p.2) : QApprox e fun a => Law.pi (μ a) := by
  have : ∀ a, Fintype (ι a) := fun _ => .ofFinite _
  obtain ⟨ν, hν, close⟩ := (h.pull _ ((ptree_ext (e := e) (ι := fun _ => ℕ)).ext_map ι)).exists_sample
    (D := fun p => p.1.2) (by ptime)
  have all := QSample.pi (X := fun p : Σ _ : α, ℕ => X p.1) (μ := fun p i => ν ⟨p, i⟩) (hι.pull _ ptree_ext) hν
  exact of_close (X := fun a => ι a → X a) all (.fintypeCard hι) fun p => (Close.pi fun i => close ⟨p, i⟩).mono (by simp)

protected theorem iid [∀ a, Finite (ι a)] (h : QApprox e μ) (hι : Listed e ι) : QApprox e fun a => (μ a).iid (ι a) :=
  QApprox.pi (μ := fun a _ => μ a) hι (h.pull _ ptree_ext)

/-- A uniformly chosen one of polynomially many distributions: sample from all of them, and keep one sample. -/
theorem mixture {n : α → ℕ} [∀ a, NeZero (n a)] {μ : ∀ a, ℕ → Law (X a)} (hn : PTime e n)
    (h : QApprox (ext e fun _ => ℕ) fun p => μ p.1 p.2) : QApprox e fun a => (unif (Fin (n a))).bind fun j => μ a j := by
  have choice : QApprox e fun a => unif (Fin (n a)) := by
    obtain ⟨k, rfl⟩ : ∃ k : α → ℕ, n = fun a => k a + 1 := ⟨_, funext fun a => (Nat.succ_pred (NeZero.ne (n a))).symm⟩
    exact of_classical (.unif (.fin (n := k) hn.pred))
  have all : QApprox e fun a => Law.pi fun j : Fin (n a) => μ a j :=
    QApprox.pi (μ := fun a (j : Fin (n a)) => μ a j) (.fin hn) (h.pull (fun p : Σ a, Fin (n a) => ⟨p.1, p.2.val⟩) .self)
  exact ((choice.prod all).map (f := fun _ p => p.2 p.1) (by ptime)).congr fun a =>
    Law.bind_congr _ fun j => (Law.pi_map_apply (fun j : Fin (n a) => μ a j) j).symm

end QApprox
end QuantumOracleQueries
