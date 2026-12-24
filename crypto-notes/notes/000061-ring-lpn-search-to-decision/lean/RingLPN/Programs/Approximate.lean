import RingLPN.Programs.Exact
import Shared.Cryptography.Approximate

/-!
# Sampling with an oracle, to any precision

The paper treats uniform positions and biased coins as exactly samplable. Fair coins can only come exponentially close.
`OApprox` is the resulting notion. It has the same rules as `OSample`, and these keep account of the rounding errors, so
that none appears in the analysis of a reduction.
-/

noncomputable section
namespace RingLPN
open Complexity Cryptography

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {Q X Y ι : α → Type} [∀ a, Coded (Q a)] [∀ a, Coded (X a)]
  [∀ a, Coded (Y a)] [∀ a, Coded (ι a)] {O : ∀ a, Q a → Law F2}

/-- Given the code `e a`, the oracle `O a` and `k` in unary, one can draw in polynomial time from a law within `2 ^ (-k)` of
`μ a`. -/
def OApprox (e : α → Tree) {Q Y : α → Type} [∀ a, Coded (Q a)] [∀ a, Coded (Y a)] (μ : ∀ a, Law (Y a))
    (O : ∀ a, Q a → Law F2) : Prop :=
  ∃ ρ : ∀ p : Σ _ : α, ℕ, Law (Y p.1),
    OSample (ext e fun _ => ℕ) ρ (fun p => O p.1) ∧ ∀ p, Close (1 / 2 ^ p.2) (ρ p) (μ p.1)

variable {μ : ∀ a, Law (X a)} {ν ν' : ∀ a, Law (Y a)} {k : α → ℕ}

theorem OSample.oApprox (h : OSample e ν O) : OApprox e ν O :=
  ⟨fun p => ν p.1, h.pull _ ptree_ext, fun _ => .of_eq rfl (by positivity)⟩

theorem _root_.Cryptography.PApprox.oApprox (h : PApprox e ν) : OApprox e ν O :=
  let ⟨ρ, hρ, close⟩ := h
  ⟨ρ, hρ.oSample, close⟩

namespace OApprox

theorem congr (h : OApprox e ν O) (eq : ∀ a, ν' a = ν a) : OApprox e ν' O := (funext eq : ν' = ν) ▸ h

theorem pull (h : OApprox e ν O) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    OApprox e' (fun a => ν (φ a)) fun a => O (φ a) :=
  let ⟨ρ, hρ, close⟩ := h
  ⟨fun p => ρ ⟨φ p.1, p.2⟩, hρ.pull _ (hφ.ext_map fun _ => ℕ), fun p => close ⟨φ p.1, p.2⟩⟩

/-- An exact sampler with a given precision. -/
theorem exists_sample (h : OApprox e ν O) (hk : PTime e k) :
    ∃ ρ : ∀ a, Law (Y a), OSample e ρ O ∧ ∀ a, Close (1 / 2 ^ k a) (ρ a) (ν a) :=
  let ⟨ρ, hρ, close⟩ := h
  ⟨fun a => ρ ⟨a, k a⟩, hρ.pull (fun a => ⟨a, k a⟩) (PTime.ptree_ext (ι := fun _ => ℕ) hk), fun a => close ⟨a, k a⟩⟩

/-- Exact samplers for a randomized map, which are so precise that `k a` uses of them stay within the precision asked. -/
theorem exists_samples {f : ∀ a, X a → Law (Y a)} (h : OApprox (ext e X) (fun p => f p.1 p.2) fun p => O p.1)
    (hk : PTime e k) :
    ∃ (σ : ∀ p : Σ _ : α, ℕ, X p.1 → Law (Y p.1)) (ε : (Σ _ : α, ℕ) → ℝ),
      OSample (ext (ext e fun _ => ℕ) fun p => X p.1) (fun p => σ p.1 p.2) (fun p => O p.1.1) ∧
      ∀ p, k p.1 * ε p ≤ 1 / 2 ^ p.2 ∧ ∀ x, Close (ε p) (σ p x) (f p.1 x) := by
  obtain ⟨σ, hσ, close⟩ := (h.pull _ ((ptree_ext (e := e) (ι := fun _ => ℕ)).ext_map X)).exists_sample
    (k := fun p => k p.1.1 + p.1.2) (by ptime)
  refine ⟨fun p x => σ ⟨p, x⟩, fun p => 1 / 2 ^ (k p.1 + p.2), hσ, fun p => ⟨?_, fun x => close ⟨p, x⟩⟩⟩
  calc (k p.1 : ℝ) * (1 / 2 ^ (k p.1 + p.2)) ≤ 2 ^ k p.1 * (1 / 2 ^ (k p.1 + p.2)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_two_pow_self.le) (by positivity)
    _ = 1 / 2 ^ p.2 := by rw [pow_add]; field_simp

@[ptime] protected theorem pure {y : ∀ a, Y a} (h : PTime e y) : OApprox e (fun a => Law.pure (y a)) O :=
  (PApprox.pure h).oApprox

@[ptime] protected theorem bind {f : ∀ a, X a → Law (Y a)} (h : OApprox e μ O)
    (hf : OApprox (ext e X) (fun p => f p.1 p.2) fun p => O p.1) : OApprox e (fun a => (μ a).bind (f a)) O := by
  obtain ⟨ρ, hρ, close⟩ :=
    (h.pull _ (ptree_ext (e := e) (ι := fun _ => ℕ))).exists_sample (k := fun p => p.2 + 1) (by ptime)
  obtain ⟨σ, ε, hσ, close'⟩ := exists_samples (f := f) hf (.const 2)
  refine ⟨fun p => (ρ p).bind (σ p), hρ.bind hσ, fun p => ((close p).bind_bind (close' p).2).mono ?_⟩
  have half : (1 : ℝ) / 2 ^ (p.2 + 1) = 1 / 2 ^ p.2 / 2 := by rw [pow_succ, div_div]
  have twice : 2 * ε p ≤ 1 / 2 ^ p.2 := by exact_mod_cast (close' p).1
  linarith

@[ptime] theorem map {f : ∀ a, X a → Y a} (h : OApprox e μ O) (hf : PTime (ext e X) fun p => f p.1 p.2) :
    OApprox e (fun a => (μ a).map (f a)) O := h.bind (f := fun a x => Law.pure (f a x)) (.pure hf)

@[ptime] theorem prod (h : OApprox e μ O) (h' : OApprox e ν O) : OApprox e (fun a => (μ a).prod (ν a)) O := by
  unfold Law.prod; ptime

@[ptime] theorem pi [∀ a, Finite (ι a)] {f : ∀ a, ι a → Law (Y a)} (hι : Listed e ι)
    (h : OApprox (ext e ι) (fun p => f p.1 p.2) fun p => O p.1) : OApprox e (fun a => Law.pi (f a)) O := by
  obtain ⟨σ, ε, hσ, close⟩ := h.exists_samples (PTime.length (PTime.allOf hι))
  refine ⟨fun p => Law.pi (σ p), OSample.pi (hι.pull _ ptree_ext) hσ, fun p => ?_⟩
  have := Fintype.ofFinite (ι p.1)
  exact (Close.pi (close p).2).mono (le_of_eq_of_le (by simp [Nat.card_eq_fintype_card]) (close p).1)

@[ptime] theorem iid [∀ a, Finite (ι a)] (h : OApprox e ν O) (hι : Listed e ι) :
    OApprox e (fun a => (ν a).iid (ι a)) O := pi (f := fun a _ => ν a) hι (h.pull _ ptree_ext)

protected theorem play {step : α → List F2 → Law F2} (hk : PTime e k)
    (h : OApprox (ext e fun _ => List F2) (fun p => step p.1 p.2) fun p => O p.1) :
    OApprox e (fun a => play (step a) (k a)) O :=
  let ⟨σ, _, hσ, close⟩ := exists_samples (O := O) (f := step) h hk
  ⟨fun p => play (σ p) (k p.1), OSample.play hk.weaken hσ, fun p => (close_play (close p).2 _).mono (close p).1⟩

@[ptime] protected theorem ite {c : α → Prop} [∀ a, Decidable (c a)] (hc : PDec e c) (h : OApprox e ν O)
    (h' : OApprox e ν' O) : OApprox e (fun a => if c a then ν a else ν' a) O := by
  refine ((h.prod h').map (f := fun a p => if c a then p.1 else p.2) (by ptime)).congr fun a => ?_
  split_ifs
  exacts [(Law.prod_map_fst _ _).symm, (Law.prod_map_snd _ _).symm]

@[ptime] protected theorem unif [∀ a, Finite (X a)] [∀ a, Nonempty (X a)] (h : PUniform e X) :
    OApprox e (fun a => unif (X a)) O := (PApprox.unif h).oApprox

@[ptime] protected theorem law [∀ a, Finite (X a)] [∀ a, Nonempty (X a)] {f : ∀ a, X a → Y a} (h : PUniform e X)
    (hf : PTime (ext e X) fun p => f p.1 p.2) : OApprox e (fun a => law (f a)) O := (PApprox.law h hf).oApprox

protected theorem answer {D : ∀ a, X a → Law F2} (h : OApprox (ext e X) (fun p => D p.1 p.2) fun p => O p.1) :
    OApprox (ext e fun a => Option (X a)) (fun p => answer (D p.1) p.2) fun p => O p.1 := by
  obtain ⟨σ, ε, hσ, close⟩ := exists_samples (O := O) (f := D) h (.const 1)
  refine ⟨fun p => answer (σ ⟨p.1.1, p.2⟩) p.1.2, (OSample.answer (O := fun p : Σ _ : α, ℕ => O p.1) hσ).pull
    (fun p : Σ _ : Σ a, Option (X a), ℕ => ⟨⟨p.1.1, p.2⟩, p.1.2⟩) (ptree_ext_swap (γ := fun _ => ℕ)), ?_⟩
  rintro ⟨⟨a, _ | x⟩, k⟩
  exacts [.of_eq rfl (by positivity), ((close ⟨a, k⟩).2 x).mono (by simpa using (close ⟨a, k⟩).1)]

end OApprox
end RingLPN
