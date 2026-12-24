import NoAdvice.Method.Advantage
import Foundations.Prob.Hiding

/-! # Indistinguishability for algorithms

`Secure e μ ν` says that the advantage of algorithms is negligible. This file has the paper's *Rules*. Since polynomial
losses are free, nothing has to be counted. The side conditions say that something is computed (`PTime`) or drawn
(`Coins`), and by default the tactic `ptime` proves them. -/

open scoped Classical

noncomputable section
namespace NoAdvice
open Pke Unif Filter

variable {α α' : Type} [HasInput α] [HasInput α'] {e : α → Unif.Tree} {e' : α' → Unif.Tree} {β γ Ξ Ω Ω' : α → Type}
  [∀ a, Coded (β a)] [∀ a, Coded (γ a)] [∀ a, Coded (Ξ a)] {μ ν π : ∀ a, Law (β a)}

/-- No algorithm finds a parameter a and a test that tells `μ a` from `ν a`. -/
def Secure (e : α → Unif.Tree) (μ ν : ∀ a, Law (β a)) : Prop := Advantage e (fun _ => 0) μ ν

theorem Advantage.secure {ε : α → ℝ} (h : Advantage e ε μ ν) (small : Negligible e ε) : Secure e μ ν :=
  h.mono_negligible (small.mono fun _ => (sub_zero _).le)

namespace Secure

theorem of_close {δ : α → ℝ} (h : ∀ a, Close (δ a) (μ a) (ν a)) (small : Negligible e δ) : Secure e μ ν :=
  (Advantage.of_close h).secure small

theorem of_eq (h : ∀ a, μ a = ν a) : Secure e μ ν := Advantage.of_close fun a => h a ▸ Close.refl _

theorem refl (μ : ∀ a, Law (β a)) : Secure e μ μ := .of_eq fun _ => rfl

theorem symm (h : Secure e μ ν) : Secure e ν μ := Advantage.symm h

theorem trans (h : Secure e μ ν) (h' : Secure e ν π) : Secure e μ π :=
  (Advantage.trans h h').mono fun _ => (add_zero _).le

instance : Trans (Secure e (β := β)) (Secure e) (Secure e) := ⟨trans⟩

theorem congr {μ' ν' : ∀ a, Law (β a)} (h : Secure e μ ν) (left : ∀ a, μ' a = μ a) (right : ∀ a, ν' a = ν a) :
    Secure e μ' ν' := Advantage.congr h left right

/-! ## Changing the parameter -/

/-- The parameter may be computed from another one. This is how a hypothesis is specialized. -/
theorem pull (h : Secure e μ ν) (φ : α' → α) (hφ : PTree e' fun a => e (φ a) := by ptree)
    (same : ∀ a, input (φ a) = input a := by intro; rfl) : Secure e' (fun a => μ (φ a)) fun a => ν (φ a) :=
  Advantage.pull h φ hφ same

/-- The computation may also use the input, and time polynomial in its length. -/
theorem computed (h : Secure e μ ν) (φ : α' → α) (hφ : PTree (withInput e') fun a => e (φ a))
    (same : ∀ a, input (φ a) = input a := by intro; rfl) : Secure e' (fun a => μ (φ a)) fun a => ν (φ a) :=
  Advantage.computed h φ hφ same

theorem weaken (h : Secure e μ ν) : Secure (ext e Ξ) (fun p => μ p.1) fun p => ν p.1 := h.pull Sigma.fst ptree_ext

theorem restrict {c : α → Prop} (h : Secure e μ ν) : Secure (sub e c) (fun p => μ p.1) fun p => ν p.1 :=
  h.pull Subtype.val ptree_sub

theorem of_eventually {c : α → Prop} (often : ∀ᶠ a in findable e, c a)
    (h : Secure (sub e c) (fun p => μ p.1) fun p => ν p.1) : Secure e μ ν :=
  Advantage.of_eventually (often.mono fun _ => .inl) h

/-- Only the parameters at which the two sides differ need a proof. -/
theorem of_sub (c : α → Prop) (h : Secure (sub e c) (fun p => μ p.1) fun p => ν p.1) (rest : ∀ a, ¬c a → μ a = ν a) :
    Secure e μ ν :=
  Advantage.of_eventually (.of_forall fun a => (Classical.em _).imp id fun no => rest a no ▸ Close.refl _) h

/-- A case distinction, which need not be decidable. -/
theorem by_cases (c : α → Prop) (yes : Secure (sub e c) (fun p => μ p.1) fun p => ν p.1)
    (no : Secure (sub e fun a => ¬c a) (fun p => μ p.1) fun p => ν p.1) : Secure e μ ν := by
  classical
  exact Secure.trans (ν := fun a => if c a then ν a else μ a)
    (.of_sub c (yes.congr (fun _ => rfl) fun p => ite_eq_left p.2) fun _ h => (ite_eq_right h).symm)
    (.of_sub _ (no.congr (fun p => ite_eq_right p.2) fun _ => rfl) fun _ h => ite_eq_left (Classical.not_not.1 h))

/-- A variable from a disjoint union is treated in two cases. -/
theorem sum {ι κ : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] {β : (Σ a, ι a ⊕ κ a) → Type}
    [∀ p, Coded (β p)] {μ ν : ∀ p, Law (β p)}
    (left : Secure (ext e ι) (fun p => μ ⟨p.1, .inl p.2⟩) fun p => ν ⟨p.1, .inl p.2⟩)
    (right : Secure (ext e κ) (fun p => μ ⟨p.1, .inr p.2⟩) fun p => ν ⟨p.1, .inr p.2⟩) :
    Secure (ext e fun a => ι a ⊕ κ a) μ ν := by
  -- A test sees only the code of the challenge, whose type does not depend on the case.
  change Secure (ext e ι) (fun p => (μ ⟨p.1, .inl p.2⟩).map enc) fun p => (ν ⟨p.1, .inl p.2⟩).map enc at left
  change Secure (ext e κ) (fun p => (μ ⟨p.1, .inr p.2⟩).map enc) fun p => (ν ⟨p.1, .inr p.2⟩).map enc at right
  change Secure (ext e fun a => ι a ⊕ κ a) (fun p => (μ p).map enc) fun p => (ν p).map enc
  refine .by_cases (fun p => p.2.isLeft)
    ((left.pull (fun p : {p : Σ a, ι a ⊕ κ a // p.2.isLeft} => ⟨p.1.1, p.1.2.getLeft p.2⟩)
      ((PTree.self.fst.node PTree.self.snd.snd).congr ?_)).congr ?_ ?_)
    ((right.pull (fun p : {p : Σ a, ι a ⊕ κ a // ¬p.2.isLeft} => ⟨p.1.1, p.1.2.getRight (by simpa using p.2)⟩)
      ((PTree.self.fst.node PTree.self.snd.snd).congr ?_)).congr ?_ ?_) <;>
  rintro ⟨⟨a, i | k⟩, h⟩ <;> first | rfl | simp at h

variable [∀ a, Finite (Ξ a)]

/-- One of polynomially many values may be chosen in any way at all. -/
theorem choose {β : (Σ a, Ξ a) → Type} [∀ p, Coded (β p)] {μ ν : ∀ p, Law (β p)} (h : Secure (ext e Ξ) μ ν)
    (hΞ : Listed e Ξ) (i : ∀ a, Ξ a) : Secure e (fun a => μ ⟨a, i a⟩) fun a => ν ⟨a, i a⟩ := fun D =>
  Negligible.choose (Ξ := fun p : Σ _ : α, Unif.Tree => Ξ p.1)
    ((h D).swap (κ := fun _ => Unif.Tree)) (hΞ.pull _ ptree_ext) fun p => i p.1

/-! ## Reductions -/

omit [∀ a, Finite (Ξ a)] in
theorem test (h : Secure e μ ν) (T : ∀ a, β a → Prop) (hT : PDec (ext e β) fun p => T p.1 p.2 := by ptime) :
    Negligible e fun a => |(μ a).pr (T a) - (ν a).pr (T a)| :=
  (Advantage.test h T hT).mono fun _ => (sub_zero _).ge

theorem map (h : Secure e μ ν) (f : ∀ a, β a → γ a) (hf : PTime (ext e β) fun p => f p.1 p.2 := by ptime) :
    Secure e (fun a => (μ a).map (f a)) fun a => (ν a).map (f a) := Advantage.map h f hf

/-- The rule (Hybrids). -/
theorem chain (H : ∀ a, ℕ → Law (β a)) {n : α → ℕ} (hn : PTime e n)
    (h : Secure (ext e fun a => Fin (n a)) (fun p => H p.1 p.2) fun p => H p.1 (p.2 + 1)) :
    Secure e (fun a => H a 0) fun a => H a (n a) :=
  (Advantage.chain (ε := fun _ => 0) hn h).mono fun _ => (mul_zero _).le

variable [∀ a, Nonempty (Ξ a)]

/-- What the proof for circuits fixes is drawn, and becomes a part of the parameter. -/
theorem bind {μ ν : ∀ a, Ξ a → Law (β a)} (h : Secure (ext e Ξ) (fun p => μ p.1 p.2) fun p => ν p.1 p.2)
    (hΞ : Coins e Ξ := by ptime) : Secure e (fun a => (unif (Ξ a)).bind (μ a)) fun a => (unif (Ξ a)).bind (ν a) :=
  Advantage.bind hΞ (fun _ => le_rfl) h

/-- Post-processing with fresh coins. -/
theorem random_map (h : Secure e μ ν) (f : ∀ a, β a → Ξ a → γ a) (hΞ : Coins e Ξ := by ptime)
    (hf : PTime (ext (ext e Ξ) fun p => β p.1) fun q => f q.1.1 q.2 q.1.2 := by ptime) :
    Secure e (fun a => (μ a).bind fun x => law (f a x)) fun a => (ν a).bind fun x => law (f a x) :=
  (bind (μ := fun a ξ => (μ a).map (f a · ξ)) (ν := fun a ξ => (ν a).map (f a · ξ))
    (h.weaken.map (fun p x => f p.1 x p.2) hf) hΞ).congr
    (fun a => ((unif _).bind_comm (μ a) fun ξ x => .pure (f a x ξ)).symm)
    fun a => ((unif _).bind_comm (ν a) fun ξ x => .pure (f a x ξ)).symm

variable [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)] [∀ a, Finite (Ω' a)] [∀ a, Nonempty (Ω' a)]

/-- The first part of the coins is drawn. -/
theorem law_prod {X : ∀ a, Ξ a × Ω a → β a} {Y : ∀ a, Ξ a × Ω' a → β a}
    (h : Secure (ext e Ξ) (fun p => law fun ω => X p.1 (p.2, ω)) fun p => law fun ω => Y p.1 (p.2, ω))
    (hΞ : Coins e Ξ := by ptime) : Secure e (fun a => law (X a)) fun a => law (Y a) :=
  (bind (μ := fun a ξ => law fun ω => X a (ξ, ω)) (ν := fun a ξ => law fun ω => Y a (ξ, ω)) h hΞ).congr
    (fun _ => Pke.law_prod _) fun _ => Pke.law_prod _

/-- The second part of the coins is drawn. -/
theorem law_prod' {X : ∀ a, Ω a × Ξ a → β a} {Y : ∀ a, Ω' a × Ξ a → β a}
    (h : Secure (ext e Ξ) (fun p => law fun ω => X p.1 (ω, p.2)) fun p => law fun ω => Y p.1 (ω, p.2))
    (hΞ : Coins e Ξ := by ptime) : Secure e (fun a => law (X a)) fun a => law (Y a) :=
  (bind (μ := fun a ξ => law fun ω => X a (ω, ξ)) (ν := fun a ξ => law fun ω => Y a (ω, ξ)) h hΞ).congr
    (fun _ => Pke.law_prod' _) fun _ => Pke.law_prod' _

/-- The rule (Hybrid step): draw ξ, and apply the map `Φ a ξ` to the challenge. -/
theorem step {X : ∀ a, Ω a → β a} {Y : ∀ a, Ω' a → β a} (h : Secure e (fun a => law (X a)) fun a => law (Y a))
    (Φ : ∀ a, Ξ a → β a → γ a) (hΞ : Coins e Ξ := by ptime)
    (hΦ : PTime (ext (ext e Ξ) fun p => β p.1) fun q => Φ q.1.1 q.1.2 q.2 := by ptime) :
    Secure e (fun a => law fun p : Ξ a × Ω a => Φ a p.1 (X a p.2))
      fun a => law fun p : Ξ a × Ω' a => Φ a p.1 (Y a p.2) :=
  law_prod (h.weaken.map (fun p => Φ p.1 p.2) hΦ) hΞ

end Secure

/-! ## Pseudorandom strings and unpredictable bits -/

variable [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)] [∀ a, Finite (Ξ a)] [∀ a, Nonempty (Ξ a)]

/-- To algorithms, the value of `G a` at a uniform key looks uniform. -/
abbrev LooksUniform [∀ a, Finite (β a)] [∀ a, Nonempty (β a)] (e : α → Unif.Tree) (G : ∀ a, Ω a → β a) : Prop :=
  Secure e (fun a => law (G a)) fun a => unif (β a)

/-- Algorithms cannot guess the bit b from the string X: beside X, they cannot tell b from its negation. -/
def Unpredictable (e : α → Unif.Tree) (X : ∀ a, Ω a → β a) (b : ∀ a, Ω a → F2) : Prop :=
  Secure e (fun a => law fun ω => (X a ω, b a ω)) fun a => law fun ω => (X a ω, b a ω + 1)

/-- The rule (Prediction). From the string X and a bit c, a reduction R draws a sample that looks like `D (b + c)`. If b
is unpredictable, then `D 0` and `D 1` look alike. -/
theorem Unpredictable.secure {X : ∀ a, Ω a → β a} {b : ∀ a, Ω a → F2} (h : Unpredictable e X b)
    (R : ∀ a, Ξ a → β a → F2 → γ a) {D : ∀ a, F2 → Law (γ a)}
    (imitates : ∀ t, Secure e (fun a => law fun p : Ξ a × Ω a => R a p.1 (X a p.2) (b a p.2 + t)) fun a => D a t)
    (hΞ : Coins e Ξ := by ptime)
    (hR : PTime (ext (ext e Ξ) fun p => β p.1 × F2) fun q => R q.1.1 q.1.2 q.2.1 q.2.2 := by ptime) :
    Secure e (fun a => D a 0) fun a => D a 1 := by
  have first := imitates 0
  simp only [add_zero] at first
  exact (first.symm.trans (Secure.step h (fun a ξ x => R a ξ x.1 x.2) hΞ hR)).trans (imitates 1)

end NoAdvice
