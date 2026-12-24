import MappingClasses.Groups.Punctures

/-!
# Homomorphisms from the deck group

The surface retracts to the dual graph of its triangulation. A *cocycle* writes an element of any group on every
oriented edge, with inverse elements on opposite edges. If we multiply what we read along a closed path, we get a
homomorphism from the deck group, the *holonomy* of the cocycle. There is no relation to check, and this is the form in
which we use that the deck group is free.
-/

noncomputable section

namespace MappingClasses

open Equiv

namespace Triangulation

variable (T : Triangulation) {G H : Type*} [Group G] [Group H]

/-- `c e` is read on leaving the triangle on the left of `e` through that edge, and its inverse on the way back. -/
def IsCocycle (c : Fin T.size → G) : Prop := ∀ e, c (T.rev e) = (c e)⁻¹

/-- `D x y` is the product of what is read on the way from the base triangle to the triangle on the left of `x → y`. -/
structure Develops (c : Fin T.size → G) (D : Cusp → Cusp → G) : Prop where
  base : D ⊤ 0 = 1
  rev : ∀ {x y e}, T.Over x y e → D y x = D x y * c e
  next : ∀ {x y z}, FareyTriangle x y z → D y z = D x y

/-- The developing map of a cocycle. -/
def develop (c : Fin T.size → G) : Cusp → Cusp → G := Classical.epsilon (T.Develops c)

/-- The product of what is read along the closed path `γ`. -/
def holonomy (c : Fin T.size → G) (γ : Perm Cusp) : G := T.develop c (γ ⊤) (γ 0)

/-- What is read on passing `n` edges clockwise about a puncture, of which `e` is the first. -/
def readAround (c : Fin T.size → G) (e : Fin T.size) (n : ℕ) : G :=
  ((List.range n).map fun i => c (((T.next * T.rev) ^ i) e)).prod

variable {T} {c : Fin T.size → G} {x y z : Cusp} {e : Fin T.size} {γ δ : Perm Cusp}

theorem readAround_succ (n : ℕ) : T.readAround c e (n + 1) = T.readAround c e n * c (((T.next * T.rev) ^ n) e) :=
  List.prod_range_succ _ n

namespace IsCocycle

/-- The developing map exists, because the tessellation is simply connected. -/
theorem develops (hc : T.IsCocycle c) : T.Develops c (T.develop c) := by
  obtain ⟨D, base, rev, next⟩ := farey_base.exists_rec (1 : G) (fun x y g => g * c (T.under x y)) (fun _ _ g => g)
    (fun x y g h => by simp [under_rev h, hc _]) fun _ _ _ _ _ => rfl
  exact Classical.epsilon_spec (p := T.Develops c) ⟨D, base, fun h => h.under_eq ▸ rev _ _ h.farey, next _ _ _⟩

/-- A function that changes as the developing map does is a multiple of it. -/
theorem eq_mul_develop (hc : T.IsCocycle c) {D : Cusp → Cusp → G} (rev : ∀ x y e, T.Over x y e → D y x = D x y * c e)
    (next : ∀ x y z, FareyTriangle x y z → D y z = D x y) (h : Farey x y) : D x y = D ⊤ 0 * T.develop c x y := by
  refine farey_base.induction (P := fun x y => D x y = D ⊤ 0 * T.develop c x y) ?_ (fun x y h ih => ?_)
    (fun x y z t ih => ?_) h
  · rw [hc.develops.base, mul_one]
  · rw [rev _ _ _ (T.over_under h), hc.develops.rev (T.over_under h), ih, mul_assoc]
  · rw [next _ _ _ t, hc.develops.next t, ih]

theorem develop_apply (hc : T.IsCocycle c) (hγ : γ ∈ T.deck) (h : Farey x y) :
    T.develop c (γ x) (γ y) = T.holonomy c γ * T.develop c x y :=
  hc.eq_mul_develop (D := fun x y => T.develop c (γ x) (γ y)) (fun _ _ _ h => hc.develops.rev (h.map hγ))
    (fun _ _ _ t => hc.develops.next (t.map (deck_le_modular hγ))) h

theorem holonomy_one (hc : T.IsCocycle c) : T.holonomy c 1 = 1 := hc.develops.base

/-- The holonomy is a homomorphism. -/
theorem holonomy_mul (hc : T.IsCocycle c) (hγ : γ ∈ T.deck) (hδ : δ ∈ T.deck) :
    T.holonomy c (γ * δ) = T.holonomy c γ * T.holonomy c δ :=
  hc.develop_apply hγ (farey_base.map (deck_le_modular hδ))

/-- The holonomy, as a homomorphism. -/
def hom (hc : T.IsCocycle c) : T.deck →* G where
  toFun γ := T.holonomy c γ.1
  map_one' := hc.holonomy_one
  map_mul' γ δ := hc.holonomy_mul γ.2 δ.2

@[simp] theorem hom_apply (hc : T.IsCocycle c) (γ : T.deck) : hc.hom γ = T.holonomy c γ.1 := rfl

theorem holonomy_inv (hc : T.IsCocycle c) (hγ : γ ∈ T.deck) : T.holonomy c γ⁻¹ = (T.holonomy c γ)⁻¹ :=
  map_inv hc.hom ⟨γ, hγ⟩

theorem holonomy_zpow (hc : T.IsCocycle c) (hγ : γ ∈ T.deck) (k : ℤ) : T.holonomy c (γ ^ k) = T.holonomy c γ ^ k :=
  map_zpow hc.hom ⟨γ, hγ⟩ k

theorem map (hc : T.IsCocycle c) (f : G →* H) : T.IsCocycle fun e => f (c e) := fun e => by simp [hc e]

theorem holonomy_map (hc : T.IsCocycle c) (f : G →* H) (hγ : γ ∈ T.deck) :
    T.holonomy (fun e => f (c e)) γ = f (T.holonomy c γ) := by
  have := (hc.map f).eq_mul_develop (D := fun x y => f (T.develop c x y))
    (fun _ _ _ h => by rw [hc.develops.rev h, map_mul]) (fun _ _ _ t => by rw [hc.develops.next t])
    (farey_base.map (deck_le_modular hγ))
  rw [hc.develops.base, map_one, one_mul] at this
  exact this.symm

theorem develop_mem (hc : T.IsCocycle c) {K : Subgroup G} (mem : ∀ e, c e ∈ K) (h : Farey x y) :
    T.develop c x y ∈ K :=
  farey_base.induction (P := fun x y => T.develop c x y ∈ K) (hc.develops.base ▸ K.one_mem)
    (fun _ _ h ih => hc.develops.rev (T.over_under h) ▸ K.mul_mem ih (mem _))
    (fun _ _ _ t ih => hc.develops.next t ▸ ih) h

theorem holonomy_mem (hc : T.IsCocycle c) {K : Subgroup G} (mem : ∀ e, c e ∈ K) (hγ : γ ∈ T.deck) :
    T.holonomy c γ ∈ K :=
  hc.develop_mem mem (farey_base.map (deck_le_modular hγ))

/-- The holonomy of a peripheral loop is read off the `n` edges at its puncture. -/
theorem holonomy_loop (hc : T.IsCocycle c) (h : T.Over x y e) {n : ℕ} (hn : MulAction.period (T.next * T.rev) e = n) :
    T.holonomy c (T.loop x) = T.develop c x y * (T.readAround c e n)⁻¹ * (T.develop c x y)⁻¹ := by
  obtain ⟨v, zero, last, fan⟩ := h.exists_clockwise hn
  have read (i : ℕ) : T.develop c x (v i) = T.develop c x y * T.readAround c e i := by
    induction i with
    | zero => simp [zero, readAround]
    | succ i ih => rw [hc.develops.next (fan i).2, hc.develops.rev (fan i).1, ih, readAround_succ, mul_assoc]
  have := hc.develop_apply (T.loop_mem x) (fan n).1.farey
  rw [T.loop_apply_self, last, read] at this
  rw [eq_mul_inv_of_mul_eq this.symm, mul_inv_rev, mul_assoc]

/-- In a commutative group, the order of the edges does not matter. -/
theorem toAdd_holonomy_loop {M : Type*} [AddCommGroup M] {c : Fin T.size → Multiplicative M} (hc : T.IsCocycle c)
    (x : Cusp) : (T.holonomy c (T.loop x)).toAdd = -∑ e ∈ T.edgesAt x, (c e).toAdd := by
  obtain ⟨y, hy⟩ := exists_farey x
  have lies := T.over_under hy
  rw [hc.holonomy_loop lies rfl, lies.sum_edgesAt rfl, mul_inv_cancel_comm, toAdd_inv, ← toAdd_prod]
  rfl

end IsCocycle

end Triangulation

end MappingClasses
