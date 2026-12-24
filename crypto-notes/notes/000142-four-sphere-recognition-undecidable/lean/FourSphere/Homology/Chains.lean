import FourSphere.Definitions.Complexes

/-!
# Simplicial chains and cochains

A `k`-chain is any function on finite sets, of which only the values on the faces with `k + 1` vertices matter. To show
that a cycle is a boundary, it suffices to show that cocycles with values in any module are coboundaries.
-/
namespace FourSphere.Homology

open Finset

variable {A N : Type} [CommRing A] [AddCommGroup N] {K : SimplicialComplex} {σ τ : Finset ℕ} {k : ℕ}

/-- The faces with `n` vertices. -/
def level (K : SimplicialComplex) (n : ℕ) : Finset (Finset ℕ) := K.faces.filter (·.card = n)

theorem mem_level : σ ∈ level K k ↔ σ ∈ K.faces ∧ σ.card = k := mem_filter

theorem erase_mem_level (h : σ ∈ level K (k + 1)) {v : ℕ} (hv : v ∈ σ) : σ.erase v ∈ level K k := by
  rw [mem_level] at h ⊢
  exact ⟨K.down_closed σ h.1 _ (erase_subset ..), by rw [card_erase_of_mem hv, h.2]; rfl⟩

/-- The sign with which the face opposite `v` occurs in the boundary of `σ`. -/
def sign (σ : Finset ℕ) (v : ℕ) : ℤ := (-1) ^ (σ.filter (· < v)).card

def coboundary (f : Finset ℕ → N) (σ : Finset ℕ) : N := ∑ v ∈ σ, sign σ v • f (σ.erase v)

/-- The coefficient of `τ` in the boundary of `σ`. -/
def incidence (σ τ : Finset ℕ) : ℤ := coboundary (fun ρ => if ρ = τ then 1 else 0) σ

theorem coboundary_insert (f : Finset ℕ → N) {a : ℕ} (least : ∀ v ∈ σ, a < v) :
    coboundary f (insert a σ) = f σ - coboundary (fun τ => f (insert a τ)) σ := by
  have new : a ∉ σ := fun h => lt_irrefl a (least a h)
  rw [coboundary, sum_insert new, erase_insert new, coboundary, sub_eq_add_neg, ← sum_neg_distrib]
  refine congrArg₂ _ ?_ (sum_congr rfl fun v hv => ?_)
  · rw [sign, (filter_eq_empty_iff (p := (· < a))).2 (by grind)]
    simp
  · rw [sign, filter_insert, ite_eq_left (least v hv), card_insert_of_notMem fun h => new (mem_filter.1 h).1,
      erase_insert_of_ne (least v hv).ne, pow_succ, mul_neg_one, neg_smul, sign]

theorem coboundary_coboundary (f : Finset ℕ → N) (σ : Finset ℕ) : coboundary (coboundary f) σ = 0 := by
  induction σ using Finset.induction_on_min generalizing f with
  | empty => rfl
  | insert a σ least ih =>
    rw [coboundary_insert _ least, ← ih fun τ => f (insert a τ), coboundary, coboundary, coboundary, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [coboundary_insert _ fun u hu => least u (mem_of_mem_erase hu), smul_sub, sub_sub_cancel]

theorem incidence_erase {v : ℕ} (hv : v ∈ σ) : incidence σ (σ.erase v) = sign σ v := by
  rw [incidence, coboundary, sum_eq_single_of_mem v hv fun u hu ne => by simp [erase_inj σ hu, ne]]
  simp

theorem incidence_eq_zero (h : ¬τ ⊆ σ) : incidence σ τ = 0 :=
  sum_eq_zero fun v _ => by simp [show σ.erase v ≠ τ from fun e => h (e ▸ erase_subset ..)]

theorem exists_eq_erase (sub : τ ⊆ σ) (card : τ.card + 1 = σ.card) : ∃ v ∈ σ, τ = σ.erase v := by
  obtain ⟨v, new, rfl⟩ := exists_eq_insert_iff.2 ⟨sub, card⟩
  exact ⟨v, mem_insert_self .., (erase_insert new).symm⟩

theorem incidence_eq_or (sub : τ ⊆ σ) (card : τ.card + 1 = σ.card) : incidence σ τ = 1 ∨ incidence σ τ = -1 := by
  obtain ⟨v, hv, rfl⟩ := exists_eq_erase sub card
  rw [incidence_erase hv]
  exact neg_one_pow_eq_or ..

theorem coboundary_eq_sum (f : Finset ℕ → N) (h : σ ∈ level K (k + 1)) :
    coboundary f σ = ∑ τ ∈ level K k, incidence σ τ • f τ := by
  simp only [incidence, coboundary, sum_smul]
  rw [sum_comm]
  exact sum_congr rfl fun v hv => by simp [erase_mem_level h hv]

/-- The boundary of a `k`-chain with coefficients in a ring. The boundary of a vertex is the empty face. -/
def boundary (K : SimplicialComplex) (k : ℕ) : (Finset ℕ → A) →ₗ[A] Finset ℕ → A where
  toFun c τ := ∑ σ ∈ level K (k + 1), incidence σ τ * c σ
  map_add' _ _ := by ext; simp [mul_add, sum_add_distrib]
  map_smul' _ _ := by ext; simp [mul_sum, mul_left_comm]

theorem boundary_apply (c : Finset ℕ → A) : boundary K k c τ = ∑ σ ∈ level K (k + 1), incidence σ τ * c σ := rfl

theorem boundary_congr {c c' : Finset ℕ → A} (h : ∀ σ ∈ level K (k + 1), c σ = c' σ) :
    boundary K k c = boundary K k c' :=
  funext fun _ => sum_congr rfl fun σ hσ => by rw [h σ hσ]

theorem boundary_cast (c : Finset ℕ → ℤ) : boundary K k (fun σ => (c σ : A)) τ = (boundary K k c τ : ℤ) := by
  simp [boundary_apply]

theorem boundary_eq_zero (c : Finset ℕ → A) (h : τ ∉ level K k) : boundary K k c τ = 0 :=
  sum_eq_zero fun σ hσ => by rw [incidence, coboundary_eq_sum _ hσ]; simp [h]

theorem boundary_boundary (c : Finset ℕ → A) : boundary K k (boundary K (k + 1) c) = 0 := by
  ext ρ
  simp only [boundary_apply, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun σ hσ => ?_
  have : coboundary (incidence · ρ) σ = 0 := coboundary_coboundary _ σ
  rw [coboundary_eq_sum _ hσ] at this
  have := congrArg (fun n : ℤ => (n : A) * c σ) this
  simp only [smul_eq_mul, Int.cast_sum, Int.cast_mul, sum_mul, Int.cast_zero, zero_mul] at this
  exact (sum_congr rfl fun _ _ => by ring).trans this

/-- The `k`-chain `z` is a boundary. -/
def IsBoundary (K : SimplicialComplex) (k : ℕ) (z : Finset ℕ → A) : Prop :=
  ∃ c, ∀ τ ∈ level K (k + 1), boundary K (k + 1) c τ = z τ

/-- The reduced homology of `K` with coefficients in `A` vanishes in dimension `k`. -/
def Acyclic (K : SimplicialComplex) (A : Type) [CommRing A] (k : ℕ) : Prop :=
  ∀ z : Finset ℕ → A, boundary K k z = 0 → IsBoundary K k z

theorem acyclic_of_level_eq_empty (h : level K (k + 1) = ∅) : Acyclic K A k := fun _ _ => ⟨0, by simp [h]⟩

/-- If the cocycles that live on `S` are coboundaries, then every cycle is a boundary on `S`. The cocycle to use is the
one that sends each simplex to its own class modulo boundaries. -/
theorem exists_boundary_of_cocycles (S : Set (Finset ℕ))
    (h : ∀ (N : Type) [AddCommGroup N] (f : Finset ℕ → N), (∀ τ ∉ S, f τ = 0) →
      (∀ σ ∈ level K (k + 2), coboundary f σ = 0) → ∃ g, ∀ τ ∈ level K (k + 1), f τ = coboundary g τ)
    {z : Finset ℕ → A} (cycle : boundary K k z = 0) :
    ∃ c, ∀ τ ∈ level K (k + 1), τ ∈ S → boundary K (k + 1) c τ = z τ := by
  let B : Submodule A (Finset ℕ → A) :=
    { carrier := {z | ∃ c, ∀ τ ∈ level K (k + 1), τ ∈ S → boundary K (k + 1) c τ = z τ}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨c, hc⟩ ⟨d, hd⟩ => ⟨c + d, by simp +contextual [hc, hd]⟩
      smul_mem' := fun a _ ⟨c, hc⟩ => ⟨a • c, by simp +contextual [hc]⟩ }
  let f (τ) := B.mkQ fun ρ => if τ = ρ then 1 else 0
  have vanishes {w} : B.mkQ w = 0 ↔ w ∈ B := Submodule.Quotient.mk_eq_zero B
  have expand (w) : B.mkQ w = ∑ τ ∈ level K (k + 1), w τ • f τ := by
    simp only [f, ← map_smul, ← map_sum]
    rw [← sub_eq_zero, ← map_sub, vanishes]
    exact ⟨0, by simp +contextual⟩
  obtain ⟨g, hg⟩ := h _ f (fun τ out => vanishes.2 ⟨0, fun ρ _ mem => by simp [show τ ≠ ρ from fun e => out (e ▸ mem)]⟩)
    fun σ hσ => by
      simp only [coboundary_eq_sum f hσ, ← Int.cast_smul_eq_zsmul A]
      exact (expand _).symm.trans (vanishes.2 ⟨fun ρ => if ρ = σ then 1 else 0, by simp [boundary_apply, hσ]⟩)
  refine vanishes.1 ?_
  rw [expand, sum_congr rfl fun τ hτ => by rw [hg τ hτ, coboundary_eq_sum g hτ, smul_sum], sum_comm]
  refine sum_eq_zero fun ρ _ => ?_
  simp only [← Int.cast_smul_eq_zsmul A, smul_smul, ← sum_smul, mul_comm (z _)]
  rw [← boundary_apply, cycle, Pi.zero_apply, zero_smul]

theorem acyclic_of_cocycles (h : ∀ (N : Type) [AddCommGroup N] (f : Finset ℕ → N),
    (∀ σ ∈ level K (k + 2), coboundary f σ = 0) → ∃ g, ∀ τ ∈ level K (k + 1), f τ = coboundary g τ) : Acyclic K A k :=
  fun _ cycle => (exists_boundary_of_cocycles .univ (fun N _ f _ => h N f) cycle).imp fun _ eq τ hτ => eq τ hτ trivial

end FourSphere.Homology
