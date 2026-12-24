import ThresholdCircuits.Reductions.System

/-!
# Calculating with loads

Moving the ends of wires and measuring their length both respect sums. A few more rules for reductions follow at once
from those of a system.
-/

namespace ThresholdCircuits

variable {V V' V'' ι : Type} (π : V → V') (ρ : V → V → ℝ) (y y' : Load V)

@[simp] theorem push_zero : push π 0 = 0 := rfl
@[simp] theorem push_singleton (e : V × V) : push π {e} = {(π e.1, π e.2)} := Multiset.map_singleton ..
@[simp] theorem push_cons (e : V × V) : push π (e ::ₘ y) = (π e.1, π e.2) ::ₘ push π y := Multiset.map_cons ..
@[simp] theorem push_add : push π (y + y') = push π y + push π y' := Multiset.map_add ..
@[simp] theorem push_nsmul (n : ℕ) : push π (n • y) = n • push π y := Multiset.map_nsmul ..
@[simp] theorem push_id : push id y = y := Multiset.map_id y
@[simp] theorem push_id' : push (fun v => v) y = y := Multiset.map_id y
@[simp] theorem push_push (π' : V' → V'') : push π' (push π y) = push (fun v => π' (π v)) y := Multiset.map_map ..
@[simp] theorem card_push : (push π y).card = y.card := Multiset.card_map ..

@[simp] theorem push_sum (s : Finset ι) (y : ι → Load V) : push π (∑ i ∈ s, y i) = ∑ i ∈ s, push π (y i) :=
  map_sum (Multiset.mapAddMonoidHom _) y s

@[simp] theorem len_zero : len ρ 0 = 0 := rfl
@[simp] theorem len_singleton (e : V × V) : len ρ {e} = ρ e.1 e.2 := by simp [len]
@[simp] theorem len_cons (e : V × V) : len ρ (e ::ₘ y) = ρ e.1 e.2 + len ρ y := by simp [len]
@[simp] theorem len_add : len ρ (y + y') = len ρ y + len ρ y' := by simp [len]

@[simp] theorem len_nsmul (n : ℕ) : len ρ (n • y) = n * len ρ y := by
  rw [len, Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul, len]

@[simp] theorem len_sum (s : Finset ι) (y : ι → Load V) : len ρ (∑ i ∈ s, y i) = ∑ i ∈ s, len ρ (y i) :=
  map_sum (⟨⟨len ρ, rfl⟩, len_add ρ⟩ : Load V →+ ℝ) y s

@[simp] theorem len_push (ρ : V' → V' → ℝ) : len ρ (push π y) = len (fun u v => ρ (π u) (π v)) y :=
  congrArg Multiset.sum (Multiset.map_map ..)

@[simp] theorem len_const (c : ℝ) : len (fun _ _ => c) y = y.card * c := by simp [len]

theorem len_const_mul (c : ℝ) : len (fun u v => c * ρ u v) y = c * len ρ y := Multiset.sum_map_mul_left

theorem len_fun_add (ρ' : V → V → ℝ) : len (fun u v => ρ u v + ρ' u v) y = len ρ y + len ρ' y := Multiset.sum_map_add

variable {π ρ y y'}

theorem mem_push {e : V' × V'} : e ∈ push π y ↔ ∃ e' ∈ y, (π e'.1, π e'.2) = e := Multiset.mem_map

theorem push_mono (h : y ≤ y') : push π y ≤ push π y' := Multiset.map_le_map h

theorem push_congr {π' : V → V'} (h : ∀ e ∈ y, π e.1 = π' e.1 ∧ π e.2 = π' e.2) : push π y = push π' y :=
  Multiset.map_congr rfl fun e he => by rw [(h e he).1, (h e he).2]

theorem len_le_len {ρ' : V → V → ℝ} (h : ∀ e ∈ y, ρ e.1 e.2 ≤ ρ' e.1 e.2) : len ρ y ≤ len ρ' y :=
  Multiset.sum_map_le_sum_map _ _ h

theorem len_nonneg (h : ∀ u v, 0 ≤ ρ u v) (y : Load V) : 0 ≤ len ρ y := by
  simpa using len_le_len (ρ := fun _ _ => 0) (ρ' := ρ) (y := y) fun _ _ => h _ _

theorem len_mono (h : ∀ u v, 0 ≤ ρ u v) (le : y ≤ y') : len ρ y ≤ len ρ y' := by
  obtain ⟨z, rfl⟩ := Multiset.le_iff_exists_add.1 le
  simpa using len_nonneg h z

namespace System

variable (S : System) {σ τ : Load V} {B B' C : Set (Load V)}

theorem of_mem (h : σ ∈ B) : S.Reduces σ B := S.pad le_rfl h

theorem mono (h : S.Reduces σ B) (sub : B ⊆ B') : S.Reduces σ B' := S.trans h fun _ hβ => S.of_mem (sub hβ)

/-- Two reductions side by side. -/
theorem both (h : S.Reduces σ B) (h' : S.Reduces τ B') (next : ∀ β ∈ B, ∀ β' ∈ B', S.Reduces (β + β') C) :
    S.Reduces (σ + τ) C := by
  refine S.trans (S.add τ h) ?_
  rintro _ ⟨β, hβ, rfl⟩
  show S.Reduces (β + τ) C
  rw [add_comm]
  refine S.trans (S.add β h') ?_
  rintro _ ⟨β', hβ', rfl⟩
  exact (add_comm β β' ▸ next β hβ β' hβ' :)

/-- Wires have no direction. -/
theorem flip (u v : V) : S.Reduces {(u, v)} {{(v, u)}} := by
  refine S.trans (S.subdivide u v v) ?_
  rintro _ rfl
  refine S.both (σ := {(v, u)}) (S.of_mem (Set.mem_singleton _)) (S.loop v) ?_
  rintro _ rfl _ rfl
  exact S.of_mem (add_zero _)

end System

end ThresholdCircuits
