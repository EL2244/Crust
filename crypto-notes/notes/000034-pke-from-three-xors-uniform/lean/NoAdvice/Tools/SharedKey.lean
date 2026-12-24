import NoAdvice.Method.Hybrids
import ThreeXors.Background.Library

/-! # Many samples under one public key

This is the hybrid argument of Lemma 7.5(e), in the form in which it glues copies of the rows. -/

open scoped Classical

noncomputable section
namespace NoAdvice
open Pke Unif Function

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {β γ ι K Ω Ω' : α → Type} [∀ a, Coded (β a)] [∀ a, Coded (γ a)]
  [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] [∀ a, Coded (K a)] [∀ a, Finite (K a)] [∀ a, Nonempty (K a)]
  [∀ a, Coded (Ω a)] [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)] [∀ a, Coded (Ω' a)] [∀ a, Finite (Ω' a)]
  [∀ a, Nonempty (Ω' a)]

/-- If one sample of f looks like g even beside the key, then many samples under the same key look like independent
samples of g. The reduction makes the other samples from the key that it is given. -/
theorem secure_many_samples (key : ∀ a, K a → β a) (f : ∀ a, β a → Ω a → γ a) (g : ∀ a, Ω' a → γ a)
    (h : Secure e (fun a => law fun p : K a × Ω a => (key a p.1, f a (key a p.1) p.2))
      fun a => law fun p : K a × Ω' a => (key a p.1, g a p.2))
    (hι : Listed e ι) (hK : Coins e K := by ptime) (hΩ : Coins e Ω := by ptime) (hΩ' : Coins e Ω' := by ptime)
    (hf : PTime (ext (ext e β) fun p => Ω p.1) fun q => f q.1.1 q.1.2 q.2 := by ptime)
    (hg : PTime (ext e Ω') fun p => g p.1 p.2 := by ptime) :
    Secure e (fun a => law fun (p : K a × (ι a → Ω a)) i => f a (key a p.1) (p.2 i))
      fun a => law fun (u : ι a → Ω' a) i => g a (u i) := by
  classical
  -- In the hybrid U, the samples in U come from f and the others from g.
  let T (a) (U : Finset (ι a)) (x : β a) (ω : ι a → Ω a) (u : ι a → Ω' a) (i) :=
    if i ∈ U then f a x (ω i) else g a (u i)
  refine (Secure.chain_insert (fun _ _ => 0)
    (fun a U => law fun p : (K a × (ι a → Ω a)) × (ι a → Ω' a) => T a U (key a p.1.1) p.1.2 p.2) ?_ hι).congr
    (fun a => by
      simpa [T] using (law_fst (Ξ := ι a → Ω' a) fun (p : K a × (ι a → Ω a)) i => f a (key a p.1) (p.2 i)).symm)
    fun a => by simpa [T] using (law_snd (Ξ := K a × (ι a → Ω a)) fun (u : ι a → Ω' a) i => g a (u i)).symm
  refine Secure.restrict (e := ext e fun a => ι a × Finset (ι a))
    (μ := fun q => law fun p : (K q.1 × (ι q.1 → Ω q.1)) × (ι q.1 → Ω' q.1) =>
      T q.1 (insert q.2.1 q.2.2) (key q.1 p.1.1) p.1.2 p.2)
    (ν := fun q => law fun p : (K q.1 × (ι q.1 → Ω q.1)) × (ι q.1 → Ω' q.1) => T q.1 q.2.2 (key q.1 p.1.1) p.1.2 p.2)
    (.of_sub (fun q => q.2.1 ∉ q.2.2) ?_ fun q mem => by rw [Finset.insert_eq_of_mem (not_not.1 mem)])
  refine (Secure.step (e := sub (ext e fun a => ι a × Finset (ι a)) fun q => q.2.1 ∉ q.2.2) h.weaken.restrict
    fun q (p : (K q.1.1 × (ι q.1.1 → Ω q.1.1)) × (ι q.1.1 → Ω' q.1.1)) y =>
      update (fun i => if i ∈ q.1.2.2 then f q.1.1 y.1 (p.1.2 i) else g q.1.1 (p.2 i)) q.1.2.1 y.2).congr ?_ ?_
  · rintro ⟨⟨a, i, U⟩, -⟩
    have part : IsPart (fun p : (K a × (ι a → Ω a)) × (ι a → Ω' a) => (p.1.1, p.1.2 i))
      fun p c => ((c.1, update p.1.2 i c.2), p.2) := ⟨by simp, by simp, by simp⟩
    refine (part.law_eq _).trans <|
      Eq.trans (Law.bind_congr _ fun p => law_congr fun c => funext fun j => ?_) (law_prod _).symm
    by_cases same : j = i <;> simp [T, same]
  · rintro ⟨⟨a, i, U⟩, new⟩
    have part : IsPart (fun p : (K a × (ι a → Ω a)) × (ι a → Ω' a) => (p.1.1, p.2 i))
      fun p c => ((c.1, p.1.2), update p.2 i c.2) := ⟨by simp, by simp, by simp⟩
    refine (part.law_eq _).trans <|
      Eq.trans (Law.bind_congr _ fun p => law_congr fun c => funext fun j => ?_) (law_prod _).symm
    by_cases same : j = i <;> simp [T, same, show i ∉ U from new]

end NoAdvice
