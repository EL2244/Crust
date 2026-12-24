import RamSpace.Background.Data

/-! # Disjoint unions and fixed points in small space

These are the further rules that an interpreter needs. -/

namespace RamSpace

section

variable {β γ : Type} {δ : β → Type} [Numbered β] [Numbered γ] [∀ b, Numbered (δ b)]

instance : Numbered (β ⊕ γ) where
  num := Sum.elim (fun b => 2 * num b) fun c => 2 * num c + 1
  num_injective := by
    rintro (a | a) (b | b) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    exacts [congrArg _ (num_injective (by omega)), by omega, by omega, congrArg _ (num_injective (by omega))]

theorem size_inl_le (b : β) : size (.inl b : β ⊕ γ) ≤ size b + 1 :=
  Nat.size_le.2 (show 2 * num b < _ by have := Nat.lt_size_self (num b); rw [pow_succ, size]; omega)

theorem size_inr_le (c : γ) : size (.inr c : β ⊕ γ) ≤ size c + 1 :=
  Nat.size_le.2 (show 2 * num c + 1 < _ by have := Nat.lt_size_self (num c); rw [pow_succ, size]; omega)

instance : Numbered (Σ b, δ b) where
  num p := pairNumber (num p.1) (num p.2)
  num_injective := by
    rintro ⟨b, x⟩ ⟨b', y⟩ h
    obtain rfl : b = b' := num_injective (pairNumber_inj h).1
    exact congrArg _ (num_injective (pairNumber_inj h).2)

theorem size_sigma_le (b : β) (x : δ b) : size (⟨b, x⟩ : Σ b, δ b) ≤ 2 * size b + 1 + size x := natSize_pairNumber_le ..

/-- Iterating `step` leads to a fixed point that satisfies `post`, and no value on the way has more than `s` bits. -/
inductive Settles (step : β → β) (s : ℕ) (post : β → Prop) : β → Prop
  | here {x} : size x ≤ s → step x = x → post x → Settles step s post x
  | later {x} : size x ≤ s → Settles step s post (step x) → Settles step s post x

theorem Settles.exists_first {step : β → β} {s : ℕ} {post : β → Prop} {x : β} (h : Settles step s post x) :
    ∃ n, post (step^[n] x) ∧ ∀ i ≤ n, size (step^[i] x) ≤ s ∧ (step (step^[i] x) = step^[i] x ↔ i = n) := by
  induction h with
  | here small fixed h => exact ⟨0, h, by simp [small, fixed]⟩
  | @later x small _ ih =>
    by_cases fixed : step x = x
    · rwa [fixed] at ih
    obtain ⟨n, h, rest⟩ := ih
    refine ⟨n + 1, h, ?_⟩
    rintro (_ | i) le
    · simp [small, fixed]
    · exact (rest i (by omega)).imp_right (·.trans Nat.succ_inj.symm)

end

namespace Context

variable {α : Type} {β γ δ : α → Type} [∀ a, Numbered (β a)] [∀ a, Numbered (γ a)] [∀ a, Numbered (δ a)] {Γ : Context α}

/-- The same variable is added to both contexts. -/
theorem Extends.lift {α' : Type} {Δ : Context α'} {φ : α' → α} (e : Δ.Extends Γ φ) (β : α → Type) [∀ a, Numbered (β a)] :
    (Δ.ext fun a => β (φ a)).Extends (Γ.ext β) fun p => ⟨φ p.1, p.2⟩ := e.weaken.ext .var

theorem Computes.of_settles {step : ∀ a, β a → β a} {s : α → ℕ} {post : ∀ a, β a → Prop} {x : ∀ a, β a}
    (h : ∀ a, Settles (step a) (s a) (post a) (x a)) (hs : Γ.Fits s) (hx : Γ.Computes x)
    (hstep : (Γ.ext β).Computes fun p => step p.1 p.2) : ∃ y : ∀ a, β a, Γ.Computes y ∧ ∀ a, post a (y a) := by
  choose n last way using fun a => (h a).exists_first
  exact ⟨_, .until (fun a i => (step a)^[i] (x a)) step (fun a y => step a y = y)
    (fun _ _ _ => Function.iterate_succ_apply' ..) (fun a i le => (way a i le).2) hs (fun a i le => (way a i le).1) hx
    (hstep.eq .var) hstep, last⟩

@[space_rule] theorem Computes.sumInl {f : ∀ a, β a} (h : Γ.Computes f) : Γ.Computes fun a => (.inl (f a) : β a ⊕ γ a) :=
  (Computes.const 2).mul h.num

@[space_rule] theorem Computes.sumInr {f : ∀ a, γ a} (h : Γ.Computes f) : Γ.Computes fun a => (.inr (f a) : β a ⊕ γ a) :=
  ((Computes.const 2).mul h.num).succ

@[space_rule] theorem Computes.sumCases {x : ∀ a, β a ⊕ γ a} {f : ∀ a, β a → δ a} {g : ∀ a, γ a → δ a} (hx : Γ.Computes x)
    (hf : (Γ.ext β).Computes fun p => f p.1 p.2) (hg : (Γ.ext γ).Computes fun p => g p.1 p.2) :
    Γ.Computes fun a => (x a).elim (f a) (g a) := by
  have left (a : {a // num (x a) % 2 = 0}) : ∃ b, x a = .inl b ∧ num b = num (x a) / 2 := by
    have := a.2
    generalize x a = y at *
    cases y <;> simp [num] at this ⊢
  have right (a : {a // ¬ num (x a) % 2 = 0}) : ∃ c, x a = .inr c ∧ num c = num (x a) / 2 := by
    have := a.2
    generalize x a = y at *
    cases y <;> simp [num, Nat.mul_add_div] at this ⊢
  choose b hb numb using left
  choose c hc numc using right
  have half := hx.num.div (.const 2)
  exact ((hx.num.mod (.const 2)).eq (.const 0)).cases
    ((hf.pull ((Extends.refl.comap _).ext ((half.comap _).of_num numb))).congr fun a => by rw [hb]; rfl)
    ((hg.pull ((Extends.refl.comap _).ext ((half.comap _).of_num numc))).congr fun a => by rw [hc]; rfl)

@[space_rule] theorem Computes.optionCases {x : ∀ a, Option (β a)} {d : ∀ a, δ a} {f : ∀ a, β a → δ a} (hx : Γ.Computes x)
    (hd : Γ.Computes d) (hf : (Γ.ext β).Computes fun p => f p.1 p.2) : Γ.Computes fun a => (x a).elim (d a) (f a) :=
  have sum : Γ.Computes fun a => (x a).elim (Sum.inr ()) Sum.inl :=
    .of_num (f := fun a => if num (x a) = 0 then 1 else 2 * (num (x a) - 1)) (by space) fun a => by cases x a <;> rfl
  (sum.sumCases (g := fun a _ => d a) hf hd.weaken).congr fun a => by cases x a <;> rfl

variable {ε : ∀ a, β a → Type} [∀ a b, Numbered (ε a b)]

@[space_rule] theorem Computes.sigmaMk {f : ∀ a, β a} {g : ∀ a, ε a (f a)} (hf : Γ.Computes f) (hg : Γ.Computes g) :
    Γ.Computes fun a => (⟨f a, g a⟩ : Σ b, ε a b) := hf.num.pairNumber hg.num

theorem Computes.sigmaParts {f : ∀ a, Σ b, ε a b} (h : Γ.Computes f) :
    (Γ.Computes fun a => (f a).1) ∧ Γ.Computes fun a => (f a).2 :=
  of_pairNumber (m := fun a => num (f a).1) (n := fun a => num (f a).2) h

end Context

end RamSpace
