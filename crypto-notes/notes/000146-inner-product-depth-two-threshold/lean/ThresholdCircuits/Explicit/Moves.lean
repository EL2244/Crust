import ThresholdCircuits.Explicit.Defs

/-!
# The elementary explicit reductions

Padding, removing a loop and subdividing a wire are exact, and need only one term. Moving the points is the paper's
lemma on push-forwards: nodes that land on the same point merge, which multiplies their cost by a constant.
-/

noncomputable section

namespace ThresholdCircuits

open Filter Finset Shared Counters

variable {V V' W : Type} [Fintype W] {S : Finset V} {σ β : Load V}

/-- Parallel wires are a tensor power. -/
theorem wireTensor_prod {I : Type} [Fintype I] (x : W × I ⊕ W × I → Bool) :
    wireTensor (W × I) x = ∏ i, wireTensor W fun e => x (e.map (·, i) (·, i)) := by
  simp only [wireTensor, Fintype.prod_boole]
  exact if_congr ⟨fun h i w => h (w, i), fun h p => h p.2 p.1⟩ rfl rfl

namespace Achieves

/-- One network for the wires can be repeated `N` times. -/
theorem of_net (ends : W → V × V) {c : Cost} (e : loadOf ends = σ) (net : Net S (endLoc ends) β c (wireTensor W)) :
    Achieves σ {(β, 0)} := by
  refine ⟨S, {(β, 0)}, by simp, fun γ hγ => ⟨.free 0,
    ⟨c.height, fun N => N * c.size + 1, fun N => N * c.degree + 1, by fun_prop, by fun_prop⟩, ?_⟩⟩
  filter_upwards [wide_one_le]
  rintro ⟨K, N⟩ hK
  have power := (Net.prod (univ : Finset (Fin N)) fun i _ => net.rename (loc' := endLoc fun p : W × Fin N => ends p.1)
    (Sum.map (·, i) (·, i)) (by rintro (w | w) <;> rfl)).congr wireTensor_prod
  refine .of_wires (fun p : W × Fin N => ends p.1) (by simp [loadOf_fst, e]) ?_
  refine (ExpandsInto.refl (fun x => ?_) (IsTerm.exact hγ (mem_singleton_self _)
    (power.mono subset_rfl (by simp) ?_))).mono le_rfl (Nat.le_add_left ..) fun _ _ => id
  · unfold wireTensor; split_ifs <;> simp
  · refine ⟨?_, by simp, by simp⟩
    simp only [Cost.times, Budget.cost, card_univ, Fintype.card_fin, mul_comm N]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hK)

/-- Wires can be added. -/
theorem pad (h : σ ≤ β) : Achieves σ {(β, 0)} := by
  obtain ⟨W, _, ends, rfl⟩ := exists_loadOf σ
  obtain ⟨S, -, hS⟩ := exists_within ∅ (loadOf ends)
  have bare := Net.wires (loc := endLoc ends) .inl .inr (hS.endLoc_mem <| .inl ·) (hS.endLoc_mem <| .inr ·)
  exact of_net ends rfl (bare.mono subset_rfl h le_rfl)

/-- A wire from a point to itself is a single node. -/
theorem loop (u : V) : Achieves {(u, u)} {(0, 0)} := by
  refine of_net (W := Unit) (fun _ => (u, u)) (by simp [loadOf]) ((Net.single (mem_singleton_self u)
    (.eq (.inl ()) (.inr ())) fun x x' h => ?_).congr fun x => if_congr Unique.forall_iff rfl rfl)
  simp only [h (.inl ()) rfl, h (.inr ()) rfl]

/-- A wire can be led through a third point. -/
theorem subdivide (u v w : V) : Achieves {(u, v)} {({(w, u), (w, v)}, 0)} := by
  classical
  have := (Net.wires (S := {u, v, w}) (loc := Sum.elim (endLoc fun _ : Unit => (u, v)) fun _ : Unit => w)
    (fun _ => .inr ()) .inl (by simp) (by rintro (_ | _) <;> simp [endLoc])).sum (by simp)
  refine of_net (W := Unit) (fun _ => (u, v)) (by simp [loadOf])
    ((this.mono subset_rfl (le_of_eq (by simp [loadOf, Fintype.sum_sum_type, endLoc])) le_rfl).congr fun x => ?_)
  rw [Fintype.sum_eq_single fun _ => x (.inl ())]
  · exact if_congr (by simp [Unique.forall_iff]) rfl rfl
  · exact fun z hz => ite_eq_right fun h => hz (funext fun _ => h (.inl ()))

/-- The points can be moved, and the inner ones after the outcome is known. -/
protected theorem push {B : Set (Load V × ℕ)} {B' : Set (Load V' × ℕ)} (π : V → V') (h : Achieves σ B)
    (hB : ∀ o ∈ B, ∃ π' : V → V', (∀ e ∈ σ, π' e.1 = π e.1 ∧ π' e.2 = π e.2) ∧ (push π' o.1, o.2) ∈ B') :
    Achieves (push π σ) B' := by
  classical
  obtain ⟨S, B₀, sub, h⟩ := h
  choose π' agree mem using fun o : B₀ => hB o (sub o o.2)
  refine ⟨univ.biUnion fun o => S.image (π' o), univ.image fun o => (push (π' o) o.1.1, o.1.2), fun o ho => ?_,
    fun γ hγ => ?_⟩
  · obtain ⟨o, -, rfl⟩ := mem_image.1 ho
    exact mem o
  obtain ⟨R, b, h⟩ := h γ hγ
  have := b.size_le; have := b.degree_le
  refine ⟨R, ⟨#S * b.height, fun N => b.size N + (#S * b.size N + 1), fun N => #S * b.degree N + 1, by fun_prop,
    by fun_prop⟩, ?_⟩
  filter_upwards [h] with p h
  obtain ⟨W, _, ends, e⟩ := exists_loadOf (p.2 • σ)
  refine .of_wires (fun w => (π (ends w).1, π (ends w).2)) (by rw [← push_loadOf, e, push_nsmul])
    ((h W ends e).mono le_rfl le_self_add ?_)
  rintro κ G ⟨hκ, o, ho, net, ex⟩
  refine ⟨hκ.mono le_self_add, _, mem_image_of_mem _ (mem_univ ⟨o, ho⟩), ?_, ex⟩
  have same : (endLoc fun w => (π (ends w).1, π (ends w).2)) = fun i => π' ⟨o, ho⟩ (endLoc ends i) := by
    have (w : W) := agree ⟨o, ho⟩ (ends w) (Multiset.mem_of_mem_nsmul (e ▸ mem_loadOf.2 ⟨w, rfl⟩))
    exact funext (Sum.rec (fun w => (this w).1.symm) fun w => (this w).2.symm)
  rw [same]
  have moved := net.push (S' := univ.biUnion fun o => S.image (π' o)) (π' ⟨o, ho⟩) fun v hv =>
    mem_biUnion.2 ⟨_, mem_univ _, mem_image_of_mem _ hv⟩
  exact moved.mono subset_rfl (push_nsmul ..).le ⟨(mul_assoc ..).ge, le_add_self, le_rfl⟩

end Achieves

end ThresholdCircuits
