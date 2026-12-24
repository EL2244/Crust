import Shared.Cryptography.Sampling
import Shared.Probability.Distance

/-! # Sampling to any precision

Fair coins cannot draw a uniform permutation or a uniform residue modulo 3 exactly, but they can come exponentially
close. `PApprox` is the resulting notion. It has the same rules as `PSample`, so the tactic `ptime` proves it in the same
way, and no error terms appear until `PApprox.exists_sample` is used. -/

noncomputable section
namespace Cryptography
open Complexity

universe u v
variable {α : Type u} {α' : Type v} {e : α → Tree} {e' : α' → Tree} {X Y ι κ : α → Type} [∀ a, Coded (X a)]
  [∀ a, Coded (Y a)] [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] {Z : ∀ a, X a → Type} [∀ a x, Coded (Z a x)]

/-- Given the code `e a` and `k` in unary, one can draw in polynomial time from a law within `2 ^ (-k)` of `μ a`. -/
def PApprox (e : α → Tree) {Y : α → Type} [∀ a, Coded (Y a)] (μ : ∀ a, Law (Y a)) : Prop :=
  ∃ ρ : ∀ p : Σ _ : α, ℕ, Law (Y p.1), PSample (ext e fun _ => ℕ) ρ ∧ ∀ p, Close (1 / 2 ^ p.2) (ρ p) (μ p.1)

variable {μ : ∀ a, Law (X a)} {ν ν' : ∀ a, Law (Y a)}

theorem PSample.approx (h : PSample e ν) : PApprox e ν :=
  ⟨fun p => ν p.1, h.pull _ ptree_ext, fun _ => .of_eq rfl (by positivity)⟩

namespace PApprox

theorem congr (h : PApprox e ν) (eq : ∀ a, ν' a = ν a) : PApprox e ν' := (funext eq : ν' = ν) ▸ h

theorem pull (h : PApprox e ν) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PApprox e' fun a => ν (φ a) :=
  let ⟨ρ, hρ, close⟩ := h
  ⟨fun p => ρ ⟨φ p.1, p.2⟩, hρ.pull _ (hφ.ext_map fun _ => ℕ), fun p => close ⟨φ p.1, p.2⟩⟩

/-- An exact sampler with a given precision. -/
theorem exists_sample (h : PApprox e ν) {k : α → ℕ} (hk : PTime e k) :
    ∃ ρ : ∀ a, Law (Y a), PSample e ρ ∧ ∀ a, Close (1 / 2 ^ k a) (ρ a) (ν a) :=
  let ⟨ρ, hρ, close⟩ := h
  ⟨fun a => ρ ⟨a, k a⟩, hρ.pull (fun a => ⟨a, k a⟩) (PTime.ptree_ext (ι := fun _ => ℕ) hk), fun a => close ⟨a, k a⟩⟩

/-- Exact samplers for a randomized map, which are so precise that `n a` uses of them err by at most `2 ^ (-k)`. -/
theorem exists_samples {f : ∀ a x, Law (Z a x)} (h : PApprox (ext e X) fun p => f p.1 p.2) {n : α → ℕ} (hn : PTime e n) :
    ∃ (σ : ∀ (p : Σ _ : α, ℕ) x, Law (Z p.1 x)) (ε : (Σ _ : α, ℕ) → ℝ),
      PSample (ext (ext e fun _ => ℕ) fun p => X p.1) (fun p => σ p.1 p.2) ∧
      ∀ p, n p.1 * ε p ≤ 1 / 2 ^ p.2 ∧ ∀ x, Close (ε p) (σ p x) (f p.1 x) := by
  obtain ⟨σ, hσ, close⟩ := (h.pull _ ((ptree_ext (e := e) (ι := fun _ => ℕ)).ext_map X)).exists_sample
    (k := fun p => n p.1.1 + p.1.2) (by ptime)
  refine ⟨fun p x => σ ⟨p, x⟩, fun p => 1 / 2 ^ (n p.1 + p.2), hσ, fun p => ⟨?_, fun x => close ⟨p, x⟩⟩⟩
  have le : (n p.1 : ℝ) ≤ 2 ^ n p.1 := by exact_mod_cast Nat.lt_two_pow_self.le
  calc (n p.1 : ℝ) * (1 / 2 ^ (n p.1 + p.2)) ≤ 2 ^ n p.1 * (1 / 2 ^ (n p.1 + p.2)) :=
        mul_le_mul_of_nonneg_right le (by positivity)
    _ = 1 / 2 ^ p.2 := by rw [pow_add]; field_simp

@[ptime] protected theorem pure {y : ∀ a, Y a} (h : PTime e y) : PApprox e fun a => Law.pure (y a) :=
  (PSample.pure h).approx

@[ptime] protected theorem bind {f : ∀ a, X a → Law (Y a)} (h : PApprox e μ) (hf : PApprox (ext e X) fun p => f p.1 p.2) :
    PApprox e fun a => (μ a).bind (f a) := by
  obtain ⟨ρ, hρ, close⟩ := (h.pull _ (ptree_ext (e := e) (ι := fun _ => ℕ))).exists_sample (k := fun p => p.2 + 1) (by ptime)
  obtain ⟨σ, ε, hσ, close'⟩ := exists_samples (f := f) hf (.const 2)
  refine ⟨fun p => (ρ p).bind (σ p), hρ.bind hσ, fun p => ((close p).bind_bind (close' p).2).mono ?_⟩
  have half : (1 : ℝ) / 2 ^ (p.2 + 1) = 1 / 2 ^ p.2 / 2 := by rw [pow_succ, div_div]
  have le := (close' p).1
  push_cast at le
  linarith

@[ptime] theorem map {f : ∀ a, X a → Y a} (h : PApprox e μ) (hf : PTime (ext e X) fun p => f p.1 p.2) :
    PApprox e fun a => (μ a).map (f a) := h.bind (f := fun a x => Law.pure (f a x)) (.pure hf)

@[ptime] theorem prod (h : PApprox e μ) (h' : PApprox e ν) : PApprox e fun a => (μ a).prod (ν a) :=
  h.bind (f := fun a x => (ν a).map fun y => (x, y))
    ((h'.pull _ ptree_ext).map (f := fun p y => (p.2, y)) (PTime.var.weaken.pair .var))

@[ptime] theorem pi [∀ a, Finite (X a)] {f : ∀ a x, Law (Z a x)} (hX : Listed e X)
    (h : PApprox (ext e X) fun p => f p.1 p.2) : PApprox e fun a => Law.pi (f a) := by
  obtain ⟨σ, ε, hσ, close⟩ := h.exists_samples (PTime.length (PTime.allOf hX))
  refine ⟨fun p => Law.pi (σ p), PSample.pi (hX.pull _ ptree_ext) hσ, fun p => ?_⟩
  have := Fintype.ofFinite (X p.1)
  exact (Close.pi (close p).2).mono (le_of_eq_of_le (by simp [Nat.card_eq_fintype_card]) (close p).1)

@[ptime] theorem iid [∀ a, Finite (ι a)] (h : PApprox e ν) (hι : Listed e ι) : PApprox e fun a => (ν a).iid (ι a) :=
  pi (f := fun a _ => ν a) hι (h.pull _ ptree_ext)

@[ptime] protected theorem ite {c : α → Prop} [∀ a, Decidable (c a)] (hc : PDec e c) (h : PApprox e ν) (h' : PApprox e ν') :
    PApprox e fun a => if c a then ν a else ν' a := by
  refine ((h.prod h').map (f := fun a p => if c a then p.1 else p.2) (by ptime)).congr fun a => ?_
  split_ifs
  exacts [(Law.prod_map_fst _ _).symm, (Law.prod_map_snd _ _).symm]

end PApprox

/-! ## Uniform laws -/

/-- A uniform element of `X a` can be drawn to any precision. -/
def PUniform (e : α → Tree) (X : α → Type) [∀ a, Coded (X a)] : Prop :=
  ∃ (_ : ∀ a, Finite (X a)) (_ : ∀ a, Nonempty (X a)), PApprox e fun a => unif (X a)

@[ptime] protected theorem PApprox.unif [∀ a, Finite (X a)] [∀ a, Nonempty (X a)] (h : PUniform e X) :
    PApprox e fun a => unif (X a) :=
  let ⟨_, _, h⟩ := h
  h

@[ptime] protected theorem PApprox.law [∀ a, Finite (X a)] [∀ a, Nonempty (X a)] {f : ∀ a, X a → Y a} (h : PUniform e X)
    (hf : PTime (ext e X) fun p => f p.1 p.2) : PApprox e fun a => law (f a) := (PApprox.unif h).map hf

namespace PUniform

theorem pull (h : PUniform e X) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PUniform e' fun a => X (φ a) :=
  let ⟨_, _, h⟩ := h
  ⟨inferInstance, inferInstance, h.pull φ hφ⟩

@[ptime] theorem bit : PUniform e fun _ => ZMod 2 :=
  ⟨inferInstance, inferInstance, (PSample.unif (X := fun _ => F2) (.const F2)).approx⟩

@[ptime] theorem bit' : PUniform e fun _ => F2 := bit

@[ptime] theorem prod (h : PUniform e X) (h' : PUniform e Y) : PUniform e fun a => X a × Y a :=
  let ⟨_, _, h⟩ := h
  let ⟨_, _, h'⟩ := h'
  ⟨inferInstance, inferInstance, (h.prod h').congr fun _ => unif_prod_unif.symm⟩

@[ptime] theorem arrow [∀ a, Finite (ι a)] (hι : Listed e ι) (h : PUniform e X) : PUniform e fun a => ι a → X a :=
  let ⟨_, _, h⟩ := h
  ⟨inferInstance, inferInstance, (h.iid hι).congr fun _ => unif_fun _ _⟩

@[ptime] theorem str {n : α → ℕ} (hn : PTime e n) : PUniform e fun a => Str (n a) := arrow (.fin hn) bit

@[ptime] theorem matrix [∀ a, Finite (ι a)] [∀ a, Finite (κ a)] (hι : Listed e ι) (hκ : Listed e κ) (h : PUniform e X) :
    PUniform e fun a => Matrix (ι a) (κ a) (X a) := arrow hι (arrow hκ h)

end PUniform
end Cryptography
