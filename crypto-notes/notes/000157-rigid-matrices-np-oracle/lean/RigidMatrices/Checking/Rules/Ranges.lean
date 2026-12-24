import RigidMatrices.Checking.Rules.Guessable

/-! # What a loop can run through -/

noncomputable section

namespace RigidMatrices

open Pairing Data

variable {Γ : Type} [Context Γ] {m : Slack} {T n n' : Γ → ℕ} {D ι κ : Γ → Type} [∀ γ, Data (D γ)] [∀ γ, Data (ι γ)]
  [∀ γ, Data (κ γ)]

@[checkable] theorem Reads.sum_elim {f : ∀ γ, ι γ → D γ} {g : ∀ γ, κ γ → D γ} {s : ∀ γ, ι γ ⊕ κ γ}
    (hs : Reads m (fun _ => 0) s) (hf : Reads m (fun x : Σ γ, ι γ => T x.1) fun x => f x.1 x.2)
    (hg : Reads m (fun x : Σ γ, κ γ => T x.1) fun x => g x.1 x.2) : Reads m T fun γ => Sum.elim (f γ) (g γ) (s γ) := by
  have first (γ : Γ) : left (key (s γ)) = 0 → ∃ i, s γ = .inl i := by
    rcases s γ with i | j
    exacts [fun _ => ⟨i, rfl⟩, fun h => absurd ((left_pair 1 _).symm.trans h) (by decide)]
  have second (γ : Γ) : ¬ left (key (s γ)) = 0 → ∃ j, s γ = .inr j := by
    rcases s γ with i | j
    exacts [fun h => absurd (left_pair 0 _) h, fun _ => ⟨j, rfl⟩]
  choose i hi using first
  choose j hj using second
  have readi : Reads m (fun _ => 0) fun x : {γ // left (key (s γ)) = 0} => i x.1 x.2 :=
    have h : Reads m (fun _ => 0) fun x : {γ // left (key (s γ)) = 0} => s x.1 := by checkable
    .wordwise (fun a _ => right a) (fun h _ => h.right) h h fun x _ => by rw [hi x.1 x.2]; exact (right_pair _ _).symm
  have readj : Reads m (fun _ => 0) fun x : {γ // ¬ left (key (s γ)) = 0} => j x.1 x.2 :=
    have h : Reads m (fun _ => 0) fun x : {γ // ¬ left (key (s γ)) = 0} => s x.1 := by checkable
    .wordwise (fun a _ => right a) (fun h _ => h.right) h h fun x _ => by rw [hj x.1 x.2]; exact (right_pair _ _).symm
  refine Reads.congr (f := fun γ => if h : left (key (s γ)) = 0 then f γ (i γ h) else g γ (j γ h))
    (by checkable) fun γ => ?_
  split_ifs with h
  exacts [congrArg _ (hi γ h), congrArg _ (hj γ h)]

namespace Enumerated

@[checkable] theorem fin (hn : Reads m (fun _ => 0) n) : Enumerated m n fun γ => Fin (n γ) :=
  ⟨hn, fun _ i => i, fun _ => Function.bijective_id, by checkable⟩

theorem const {α : Type} [Data α] [Word α] [Finite α] : Enumerated m (fun _ : Γ => Nat.card α) fun _ => α :=
  ⟨.const, fun _ => (Finite.equivFin α).symm, fun _ => Equiv.bijective _, by checkable⟩

@[checkable] theorem prod (hι : Enumerated m n ι) (hκ : Enumerated m n' κ) :
    Enumerated m (fun γ => n γ * n' γ) fun γ => ι γ × κ γ := by
  obtain ⟨⟨hn, f, onto, hf⟩, hn', g, onto', hg⟩ := And.intro hι hκ
  exact ⟨hn.mul hn', fun γ i => (f γ i.divNat, g γ i.modNat),
    fun γ => ((onto γ).prodMap (onto' γ)).comp finProdFinEquiv.symm.bijective, by checkable [Fin.divNat, Fin.modNat]⟩

@[checkable] theorem sum (hι : Enumerated m n ι) (hκ : Enumerated m n' κ) :
    Enumerated m (fun γ => n γ + n' γ) fun γ => ι γ ⊕ κ γ := by
  obtain ⟨⟨hn, f, onto, hf⟩, hn', g, onto', hg⟩ := And.intro hι hκ
  refine ⟨hn.add hn',
    fun γ i => if h : i.1 < n γ then .inl (f γ ⟨i, h⟩) else .inr (g γ ⟨i - n γ, by have := i.2; omega⟩),
    fun γ => ⟨fun i j same => ?_, ?_⟩, by checkable⟩
  · beta_reduce at same
    split_ifs at same <;>
      simp only [Sum.inl.injEq, Sum.inr.injEq, (onto γ).1.eq_iff, (onto' γ).1.eq_iff, Fin.mk.injEq] at same <;> omega
  · rintro (x | x)
    · obtain ⟨i, rfl⟩ := (onto γ).2 x
      exact ⟨i.castAdd _, by simp⟩
    · obtain ⟨i, rfl⟩ := (onto' γ).2 x
      exact ⟨i.natAdd _, by simp⟩

end Enumerated

/-! ## Fixed finite ranges, where each case may have a verifier of its own -/

theorem Checks.forall_finite {α : Type} [Finite α] {P : Γ → α → Prop} (h : ∀ i, Checks m T fun γ => P γ i) :
    Checks m T fun γ => ∀ i, P γ i := by
  have : Alphabet α := ⟨‹_›⟩
  exact forall_few (ι := fun _ => α) .const .const
    (Checks.cases (fun i (x : Σ _ : Γ, α) => P x.1 i) (·.2) (by checkable) (by checkable))

theorem Reads.of_forall {α : Type} [Data α] [Word α] [Finite α] {f : ∀ γ, α → D γ} (h : ∀ i, Reads m T fun γ => f γ i) :
    Reads m T f :=
  lam (ι := fun _ => α) .const (Reads.cases (fun i (x : Σ _ : Γ, α) => f x.1 i) (·.2) (by checkable) (by checkable))

/-! ## Bounded quantifiers -/

attribute [checkable] Nat.forall_lt_iff_fin

namespace Rewrite

variable {n : ℕ} {p : ℕ → Prop}

@[checkable] theorem forall_le : (∀ i ≤ n, p i) ↔ ∀ i < n + 1, p i := by simp only [Nat.lt_succ_iff]

@[checkable] theorem exists_lt : (∃ i < n, p i) ↔ ∃ i : Fin n, p i :=
  ⟨fun ⟨i, lt, h⟩ => ⟨⟨i, lt⟩, h⟩, fun ⟨i, h⟩ => ⟨i, i.2, h⟩⟩

@[checkable] theorem exists_le : (∃ i ≤ n, p i) ↔ ∃ i < n + 1, p i := by simp only [Nat.lt_succ_iff]

@[checkable] theorem not_forall_nat {q : ℕ → Prop} : (¬ ∀ i, q i → p i) ↔ ∃ i, q i ∧ ¬ p i := by simp

end Rewrite

end RigidMatrices
