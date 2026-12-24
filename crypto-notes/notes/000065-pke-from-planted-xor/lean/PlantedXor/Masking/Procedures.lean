import PlantedXor.Hybrids.Many

/-!
# Masking procedures (Section 11.2)

A masking procedure is the cipher of Part I. At each moment there is some public data and some secret data. A procedure
computes new data of both kinds, and what it makes public reveals nothing about the secrets.

The paper publishes a transcript that looks uniform, and calls a quantity public if it is computed from the transcript.
Only one consequence of this is used, namely that public quantities can be simulated, so we take that as the definition.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter

variable {D : ℕ} {α : Type} [Setting D α] {P S P' S' P₁ S₁ P₁' S₁' J : α → Type} [∀ a, Coded (P a)] [∀ a, Coded (S a)]
  [∀ a, Coded (P' a)] [∀ a, Coded (S' a)] [∀ a, Coded (P₁ a)] [∀ a, Coded (S₁ a)] [∀ a, Coded (P₁' a)]
  [∀ a, Coded (S₁' a)] [∀ a, Coded (J a)]

/-- An efficient procedure turns public data `p` and a secret `s` into public data `p'` and a secret `s'`. They always
satisfy `R a p s p' s'`, and `p'` can be simulated from `p` alone (Lemma 11.1). -/
def Masking (R : ∀ a, P a → S a → P' a → S' a → Prop) : Prop :=
  ∃ (run : ∀ a, P a → S a → Law (P' a × S' a)) (simulate : ∀ a, P a → Law (P' a)), Sampled₂ run ∧ Sampled simulate ∧
    (∀ᶠ a in large α, ∀ p s, ∀ y ∈ (run a p s).support, R a p s y.1 y.2) ∧
    Hybrid (fun a (x : P a × S a) => (run a x.1 x.2).map Prod.fst) fun a x => simulate a x.1

namespace Masking
variable {R R' : ∀ a, P a → S a → P' a → S' a → Prop} {R₁ : ∀ a, P₁ a → S₁ a → P₁' a → S₁' a → Prop}

theorem mono (h : Masking R) (imp : ∀ᶠ a in large α, ∀ p s p' s', R a p s p' s' → R' a p s p' s') : Masking R' :=
  let ⟨run, simulate, hrun, hsim, correct, hides⟩ := h
  ⟨run, simulate, hrun, hsim, (correct.and imp).mono fun _ h p s y hy => h.2 _ _ _ _ (h.1 p s y hy), hides⟩

/-- Public data may be computed from public data, and secrets from anything. -/
theorem compute (f : ∀ a, P a → P' a) (g : ∀ a, P a → S a → S' a)
    (correct : ∀ᶠ a in large α, ∀ p s, R a p s (f a p) (g a p s)) (hf : Fast f := by fast) (hg : Fast₂ g := by fast) :
    Masking R := by
  refine ⟨fun a p s => .pure (f a p, g a p s), fun a p => .pure (f a p), by fast, PApprox.pure hf,
    correct.mono fun a h p s y hy => ?_, .of_eq fun _ _ => rfl⟩
  obtain rfl : y = (f a p, g a p s) := by simpa using hy
  exact h p s

/-- **Continuing a procedure.** Run the procedure for `R₁` on computed inputs, and go on with its results in hand. -/
theorem andThen (first : Masking R₁) (f : ∀ a, P a → P₁ a) (g : ∀ a, P a → S a → S₁ a)
    (next : Masking fun a (p : P a × P₁' a) (s : S a × S₁' a) p' s' =>
      R₁ a (f a p.1) (g a p.1 s.1) p.2 s.2 → R a p.1 s.1 p' s')
    (hf : Fast f := by fast) (hg : Fast₂ g := by fast) : Masking R := by
  obtain ⟨run₁, simulate₁, hrun₁, hsim₁, correct₁, hides₁⟩ := first
  obtain ⟨run₂, simulate₂, hrun₂, hsim₂, correct₂, hides₂⟩ := next
  refine ⟨fun a p s => (run₁ a (f a p) (g a p s)).bind fun y => run₂ a (p, y.1) (s, y.2),
    fun a p => (simulate₁ a (f a p)).bind fun p₁ => simulate₂ a (p, p₁), by fast, by fast, ?_, ?_⟩
  · filter_upwards [correct₁, correct₂] with a h₁ h₂ p s z hz
    obtain ⟨y, hy, hz⟩ := Law.mem_support_bind.1 hz
    exact h₂ _ _ z hz (h₁ _ _ y hy)
  -- The later procedure is simulated first. After that, the secrets of the earlier one are not used.
  · have later := hides₂.average (fun a (x : P a × S a) =>
      (run₁ a (f a x.1) (g a x.1 x.2)).map fun y => ((x.1, y.1), (x.2, y.2))) (by fast)
    have earlier := (hides₁.comap fun a (x : P a × S a) => (f a x.1, g a x.1 x.2)).process
      (fun a x p₁ => simulate₂ a (x.1, p₁)) (by fast)
    exact later.trans earlier

/-- One call of a procedure, with computation before it and after it. -/
theorem call (h : Masking R₁) (f : ∀ a, P a → P₁ a) (g : ∀ a, P a → S a → S₁ a) (f' : ∀ a, P a → P₁' a → P' a)
    (g' : ∀ a, P a → P₁' a → S a → S₁' a → S' a)
    (correct : ∀ᶠ a in large α, ∀ p s p₁ s₁, R₁ a (f a p) (g a p s) p₁ s₁ → R a p s (f' a p p₁) (g' a p p₁ s s₁))
    (hf : Fast f := by fast) (hg : Fast₂ g := by fast) (hf' : Fast₂ f' := by fast) (hg' : Fast₄ g' := by fast) :
    Masking R :=
  h.andThen f g (compute (fun a p => f' a p.1 p.2) (fun a p s => g' a p.1 p.2 s.1 s.2)
    (correct.mono fun _ h _ _ => h _ _ _ _) hf' hg') hf hg

/-- Two procedures on the same data. -/
protected theorem and {Q : ∀ a, P a → S a → P₁' a → S₁' a → Prop} (h : Masking R) (h' : Masking Q) :
    Masking fun a p s (p' : P' a × P₁' a) (s' : S' a × S₁' a) => R a p s p'.1 s'.1 ∧ Q a p s p'.2 s'.2 :=
  h.andThen (fun _ p => p) (fun _ _ s => s) (h'.call (fun _ p => p.1) (fun _ _ s => s.1) (fun _ p p₂ => (p.2, p₂))
    (fun _ _ _ s s₂ => (s.2, s₂)) (.of_forall fun _ _ _ _ _ hQ hR => ⟨hR, hQ⟩))

/-- Polynomially many secrets can be masked side by side. -/
theorem pi [∀ a, Finite (J a)] (h : Masking R) (hJ : Listed code J) :
    Masking fun a p (s : J a → S a) (p' : J a → P' a) (s' : J a → S' a) => ∀ j, R a p (s j) (p' j) (s' j) := by
  obtain ⟨run, simulate, hrun, hsim, correct, hides⟩ := h
  refine ⟨fun a p s => (Law.pi fun j => run a p (s j)).map fun y => (fun j => (y j).1, fun j => (y j).2),
    fun a p => Law.pi fun _ => simulate a p, by fast, by fast, correct.mono fun a h p s z hz j => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Law.mem_support_map.1 hz
    exact h p (s j) (y j) (Law.mem_support_pi.1 hy j)
  · exact (Hybrid.pi (K := fun a (x : P a × (J a → S a)) j => (run a x.1 (x.2 j)).map fun y => y.1)
      (K' := fun a x _ => simulate a x.1) hJ
      (hides.comap fun a (x : (P a × (J a → S a)) × J a) => (x.1.1, x.1.2 x.2))).congr
      (fun a x => (Law.pi_map (fun j => run a x.1 (x.2 j)) fun _ y => y.1).symm) fun _ _ => rfl

end Masking
end PlantedXor
