import EKEM.Straight.Basic

/-! # Tables, conditions and selection -/

noncomputable section
namespace EKEM
open Complexity Finset

variable {α β γ ι : Type} [Bits α] [Bits β] [Bits γ] {s t u m : ℕ}

open Classical in
/-- A condition is stored as one bit. -/
instance : Bits Prop := ⟨Unit, fun _ p => if p then 1 else 0⟩

open Classical in
theorem bit_prop (j : Idx Prop) (p : Prop) : bit j p = if p then 1 else 0 := rfl

@[simp] theorem len_prop : len Prop = 1 := Nat.card_unique (α := Unit)

instance : Faithful Prop := ⟨fun p q h => by
  have := congrFun h ()
  by_cases hp : p <;> by_cases hq : q <;> simp_all [bits, bit_prop]⟩

/-- A set is stored as its indicator vector. -/
instance : Bits (Finset (Fin m)) := .comap fun S i => i ∈ S

@[fun_prop] theorem isProj_mem {S : α → Finset (Fin m)} (h : IsProj S) (i : Fin m) : IsProj fun x => i ∈ S x :=
  fun j => h ⟨i, j⟩

namespace Straight

theorem of_bits {f : α → β} (h : ∀ j, Straight (fun x => bit j (f x)) t) : Straight f (len β * t) := by
  obtain ⟨s, hs, S, hS, out⟩ := pi (f := fun x j => bit j (f x)) h
  exact ⟨s, card_idx (α := β) ▸ hs, S, hS, fun j => out ⟨j, ()⟩⟩

theorem finset {S : α → Finset (Fin m)} (h : Straight (fun x i => i ∈ S x) t) : Straight S t := h

/-! ## Tables -/

/-- Many lookups in a table that is part of the input. -/
theorem gather [Faithful α] [Finite α] [Nonempty α] [Fintype ι] (short : len α ≤ 1024) :
    Straight (fun (p : (α → β) × (ι → α)) i => p.1 (p.2 i)) (2 ^ len α * len β + Fintype.card ι * (len α + len β)) := by
  let a : Fin (len α) ≃ Idx α := (Fintype.equivFinOfCardEq card_idx).symm
  let b : Fin (len β) ≃ Idx β := (Fintype.equivFinOfCardEq card_idx).symm
  let k := (Fintype.equivFin ι).symm
  let code (x : α) (j : Fin (len α)) := bit (a j) x
  have inj : code.Injective := fun x y h => Faithful.inj (a.surjective.injective_comp_right h)
  refine ⟨_, (Nat.zero_add _).le, _, Stores.start.lookups (fun u j p => bit (b j) (p.1 (code.invFun u)))
    (fun i j p => code (p.2 (k i)) j) short (fun u j => ?_) (fun i j => ?_), fun j =>
      .inr ⟨(k.symm j.1, b.symm j.2), ?_⟩⟩
  · exact bit_mem_inputs (α := (α → β) × (ι → α)) (Sum.inl ⟨_, _⟩)
  · exact bit_mem_inputs (α := (α → β) × (ι → α)) (Sum.inr ⟨_, _⟩)
  · funext p
    change bit (b (b.symm j.2)) (p.1 (code.invFun (code (p.2 (k (k.symm j.1)))))) = bit j.2 (p.1 (p.2 j.1))
    rw [Function.leftInverse_invFun inj, b.apply_symm_apply, k.apply_symm_apply]

/-- Apply a function on a small type to many values. -/
theorem map [Faithful β] [Finite β] [Nonempty β] [Fintype ι] {f : α → ι → β} (hf : Straight f t) (g : β → γ)
    (short : len β ≤ 1024 := by simp) :
    Straight (fun x i => g (f x i)) (t + (2 ^ len β * len γ + Fintype.card ι * (len β + len γ))) :=
  ((gather short).comp ((const g).pair hf)).mono (by omega)

/-- Apply any function to one value of a small type. -/
theorem small [Faithful β] [Finite β] [Nonempty β] {f : α → β} (hf : Straight f t) (g : β → γ)
    (short : len β ≤ 1024 := by simp) : Straight (fun x => g (f x)) (t + (2 ^ len β * len γ + (len β + len γ))) :=
  (((hf.then_free fun b (_ : Unit) => b).map g short).then_free fun v => v ()).mono (by simp)

/-! ## Conditions -/

variable {p q : α → Prop}

theorem not (hp : Straight p s) : Straight (fun x => ¬ p x) (s + 4) := (hp.small Not).mono (by simp)

theorem and (hp : Straight p s) (hq : Straight q t) : Straight (fun x => p x ∧ q x) (s + t + 7) :=
  ((hp.pair hq).small fun r => r.1 ∧ r.2).mono (by simp)

/-- For each `i`, whether the condition holds before `i`. -/
theorem all_before {p : α → Fin m → Prop} (hp : Straight p s) :
    Straight (fun x (i : Fin (m + 1)) => ∀ j : Fin m, j.val < i → p x j) (s + 7 * m) := by
  refine ((scan (t := 7) (fun i (v : Fin m → Prop) => ∀ j : Fin m, j.val < i → v j)
    (fun i r => r.2 ∧ ∀ h : i < m, r.1 ⟨i, h⟩) m ((const True).congr (by simp)) (fun i hi => ?_) ?_).comp hp).mono
    (by omega)
  · exact ((free fun r : (Fin m → Prop) × Prop => r.2).and (free fun r => r.1 ⟨i, hi⟩)).congr (by simp [hi])
  · refine fun i hi v => propext ⟨fun h j hj => ?_, fun h => ⟨fun j hj => h j (by omega), fun _ => h _ (by simp)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    exacts [h.1 j hj, h.2 hi]

theorem all {p : α → Fin m → Prop} (hp : Straight p s) : Straight (fun x => ∀ j, p x j) (s + 7 * m) :=
  (hp.all_before.then_free fun v => v (Fin.last m)).congr (by simp)

theorem eq [Faithful β] {f g : α → β} (hf : Straight f s) (hg : Straight g t) :
    Straight (fun x => f x = g x) (s + t + 14 * len β) := by
  let b : Fin (len β) ≃ Idx β := (Fintype.equivFinOfCardEq card_idx).symm
  have same (j) := (free fun r : β × β => (bit (b j) r.1, bit (b j) r.2)).small fun r => r.1 = r.2
  refine (((vector same).all.comp (hf.pair hg)).congr fun x => propext ⟨fun h => ?_, fun h => by simp [h]⟩).mono
    (by simp; omega)
  exact Faithful.inj (b.surjective.injective_comp_right (funext h))

/-! ## Selection -/

/-- Select the one of `m` values whose condition holds, or zeros if there is none. -/
theorem select {p : α → Fin m → Prop} {v : α → Fin m → β} (hp : Straight p s) (hv : Straight v t) {f : α → β}
    (unique : ∀ x i j, p x i → p x j → i = j) (some : ∀ x i, p x i → f x = v x i)
    (none : ∀ x, (∀ i, ¬ p x i) → ∀ j, bit j (f x) = 0) : Straight f (s + t + len β * (m + 1)) := by
  classical
  have sum (j : Idx β) :
      Straight (fun r : (Fin m → Prop) × (Fin m → β) => ∑ i, bit (α := Prop) () (r.1 i) * bit j (r.2 i)) (m + 1) :=
    ⟨_, (Nat.zero_add _).le, _, Stores.start.products _ _
      (fun i => bit_mem_inputs (α := (Fin m → Prop) × (Fin m → β)) (Sum.inl ⟨i, ()⟩))
      (fun i => bit_mem_inputs (α := (Fin m → Prop) × (Fin m → β)) (Sum.inr ⟨i, j⟩)), fun _ => .inl rfl⟩
  have : Straight (fun x j => bit j (f x)) _ := ((pi sum).comp (hp.pair hv)).congr fun x => funext fun j => by
    by_cases h : ∃ i, p x i
    · obtain ⟨i, hi⟩ := h
      rw [sum_eq_single i (fun i' _ ne => by simp [bit_prop, show ¬ p x i' from fun h => ne (unique x _ _ h hi)])
        (by simp), some x i hi]
      simp [bit_prop, hi]
    · simp [none x (not_exists.1 h), bit_prop, not_exists.1 h]
  obtain ⟨r, hr, S, hS, out⟩ := this
  exact ⟨r, card_idx (α := β) ▸ hr, S, hS, fun j => out ⟨j, ()⟩⟩

theorem ite [DecidablePred p] {f g : α → β} (hp : Straight p s) (hf : Straight f t) (hg : Straight g u) :
    Straight (fun x => if p x then f x else g x) (s + t + u + (3 * len β + 7)) := by
  refine ((hp.small fun (p : Prop) (i : Fin 2) => (p ↔ i = 0)).select
    ((hf.pair hg).then_free fun r (i : Fin 2) => if i = 0 then r.1 else r.2) ?_ ?_ ?_).mono (by simp; omega)
  · intro x i j hi hj
    have := hi.symm.trans hj
    omega
  · intro x i hi
    simp [hi]
  · intro x h
    have h₀ := h 0
    have h₁ := h 1
    simp_all

end Straight

end EKEM
