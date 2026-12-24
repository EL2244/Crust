import GraphIsomorphism.Strings.Basic
import Shared.Complexity.PermGroups.Homomorphisms

/-! Coset intersection is an instance of string isomorphism: a pair of permutations is equal if it preserves the
diagonal. -/

noncomputable section

namespace GraphIsomorphism.Intersection

open Complexity Equiv PermGroups Pointwise

section
variable {V : Type} {G H : Subgroup (Perm V)} {C D : Set (Perm V)}

theorem sumCongr_eq (a b c a' b' c' : Perm V) :
    sumCongr (a * b⁻¹ * c) (a' * b'⁻¹ * c') = (sumCongr a a' * (sumCongr b b')⁻¹ * sumCongr c c' : Perm (V ⊕ V)) := by
  ext (_ | _) <;> rfl

/-- The direct product, which acts on two copies of the points. -/
def product (G H : Subgroup (Perm V)) : Subgroup (Perm (V ⊕ V)) := (G.prod H).map (Perm.sumCongrHom V V)

theorem coe_product : (product G H : Set (Perm (V ⊕ V))) =
    {σ | ∃ g ∈ (G : Set (Perm V)), σ ∈ (fun h => sumCongr g h) '' (H : Set (Perm V))} := by
  ext
  simp [product, Subgroup.mem_prod, and_assoc]

theorem card_product : Nat.card (product G H) = Nat.card G * Nat.card H := by
  rw [product, Subgroup.card_map_of_injective Perm.sumCongrHom_injective, Nat.card_congr (G.prodEquiv H).toEquiv,
    Nat.card_prod]

/-- The first component of an element of the product. -/
def first (σ : Perm (V ⊕ V)) : Perm V := Classical.epsilon fun g : Perm V => ∀ v, σ (.inl v) = .inl (g v)

theorem first_sumCongr (g h : Perm V) : first (sumCongr g h) = g :=
  Equiv.ext fun v => (Sum.inl.inj (Classical.epsilon_spec
    (p := fun k : Perm V => ∀ v, sumCongr g h (.inl v) = .inl (k v)) ⟨g, fun _ => rfl⟩ v)).symm

variable [Coded V] [Fintype V] [DecidableEq V]

/-- The instance that intersects `C` and `D`. -/
def problem (C D : Set (Perm V)) : Instance (V ⊕ V) ((V ⊕ V) × (V ⊕ V)) Bool :=
  ⟨product (groupOf C) (groupOf D), Finset.univ, fun p => ∃ v w, p = (.inl v, .inr w) ∧ v = w,
    fun p => ∃ v w, p = (.inl v, .inr w) ∧ pick C v = pick D w⟩

theorem inter_eq (hC : IsCoset C) (hD : IsCoset D) (neC : C.Nonempty) (neD : D.Nonempty) :
    C ∩ D = pick C • first '' (problem C D).solution := by
  have iff (g h : Perm V) : (∀ p ∈ (problem C D).window, (problem C D).y ((sumCongr g h : Perm (V ⊕ V)) • p) =
      (problem C D).x p) ↔ pick C * g = pick D * h := by
    refine ⟨fun iso => Equiv.ext fun v => ?_, fun eq => ?_⟩
    · simpa [problem, Perm.smul_def] using iso (.inl v, .inr v) (Finset.mem_univ _)
    · have eq (v) : pick C (g v) = pick D (h v) := DFunLike.congr_fun eq v
      rintro ⟨v | v, w | w⟩ - <;> simp [problem, Perm.smul_def, eq, eq_comm, and_assoc]
  ext g
  rw [Set.mem_inter_iff, hC.mem_iff (pick_mem neC), hD.mem_iff (pick_mem neD), mem_smul_iff]
  refine ⟨fun h => ⟨sumCongr _ _, ⟨⟨(_, _), h, rfl⟩, (iff ..).2 (by simp)⟩, first_sumCongr ..⟩, ?_⟩
  rintro ⟨_, ⟨⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩, iso⟩, eq⟩
  obtain rfl := (first_sumCongr s t).symm.trans eq
  exact ⟨hs, by rwa [← mul_inv_cancel_left (pick C) g, (iff ..).1 iso, inv_mul_cancel_left]⟩

end

variable {α : Type} {O : α → Oracle} {e : α → Tree} {V : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)]
  [∀ a, DecidableEq (V a)] {C D : ∀ a, Set (Perm (V a))}

theorem ptime_problem (hC : PTime e C) (hD : PTime e D) : PTime e fun a => problem (C a) (D a) := by
  have hV := hC.points
  have : PTime e fun a => product (groupOf (C a)) (groupOf (D a)) := by
    refine .of_coeSubgroup (.congr ?_ fun _ => coe_product)
    refine .of_fibers (fun a g => (fun h => sumCongr g h) '' (groupOf (D a) : Set (Perm (V a)))) (hV.sum hV)
      hC.groupOf.coeSubgroup
      (.imageCoset (by polytime) (by polytime) (by polytime) (fun _ => isCoset_coe _)
        fun p _ _ _ _ _ _ => by rw [← sumCongr_eq, inv_mul_cancel_right])
      (fun _ => isCoset_coe _) (fun _ _ _ => ⟨_, 1, one_mem _, rfl⟩) ?_
    rintro a _ - _ - _ - _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    exact ⟨_, isCoset_coe _ hx hy hz, sumCongr_eq ..⟩
  polytime

theorem computes {c : α → ℕ} (hC : PTime e C) (hD : PTime e D) (cosets : ∀ a, IsCoset (C a) ∧ IsCoset (D a))
    (h : Computes O e c fun a => (problem (C a) (D a)).solution) : Computes O e c fun a => C a ∩ D a := by
  refine h.finish fun e' he hM => ?_
  replace hC : PTime e' C := hC.pull id he
  replace hD : PTime e' D := hD.pull id he
  have hV := hC.points
  have : PTime e' fun a => first '' (problem (C a) (D a)).solution := by
    refine .imageCoset hV hM ?_ (fun _ => isCoset_isos invariant_univ) ?_
    · change PTime _ fun (p : With fun a σ => σ ∈ (problem (C a) (D a)).solution) (v : V p.1.1) => first p.1.2 v
      refine .congr (f := fun p v => (p.1.2 (.inl v)).getLeft?.getD v) (by polytime) fun ⟨⟨a, σ⟩, h⟩ => ?_
      obtain ⟨⟨g, k⟩, -, rfl⟩ := (show σ ∈ product (groupOf (C a)) (groupOf (D a)) from h.1)
      exact congrArg DFunLike.coe (first_sumCongr g k)
    · rintro a _ ⟨⟨_, -, rfl⟩, -⟩ _ ⟨⟨_, -, rfl⟩, -⟩ _ ⟨⟨_, -, rfl⟩, -⟩
      simp only [Perm.sumCongrHom_apply, ← sumCongr_eq, first_sumCongr]
  refine .congr (f := fun a => open Classical in
    if (C a).Nonempty ∧ (D a).Nonempty then pick (C a) • first '' (problem (C a) (D a)).solution else ∅) (by polytime)
    fun a => ?_
  split
  next ne => exact inter_eq (cosets a).1 (cosets a).2 ne.1 ne.2
  next no => exact Set.eq_empty_of_forall_notMem fun g h => no ⟨⟨g, h.1⟩, g, h.2⟩

end GraphIsomorphism.Intersection
