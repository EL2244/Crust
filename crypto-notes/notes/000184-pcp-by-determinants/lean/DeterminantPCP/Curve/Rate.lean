import DeterminantPCP.Curve.Words

/-!
# The code has rate at least `1 / (ℓ - 1)`

This is the step for which Section 6.1 uses the Riemann–Roch theorem and the genus of the tower. Here it comes from a normal
basis. The points that fix the coordinate `x` form a 2-group `G` of index at most `ℓ (ℓ - 1)`. For each of the `ℓ` scalars
`a`, some form of weight 2 has the trace `1 / (x + a)` under `G`, however high the level is. These traces are independent, so
in characteristic 2 all the `ℓ |G|` conjugates of those forms are independent (Lemma A.5).
-/

noncomputable section

namespace DeterminantPCP.Curve

open PowerSeries Finset MulAction

variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] {ℓ n : ℕ} [Admissible ℓ] {x v : k⟦X⟧}

namespace IsCoordinate

variable (hx : IsCoordinate ℓ x)
include hx

omit [IsAlgClosed k] in
theorem add {a : k} (ha : a ^ ℓ = a) : IsCoordinate ℓ (x + C a) where
  mem := add_mem_fiber hx.mem (by simpa only [smul_eq_C_mul, mul_one] using smul_mem_torsion ha one_mem_torsion)
  nonconstant c h := hx.nonconstant (c - a) (by rw [map_sub, ← h, add_sub_cancel_right])

theorem fixes_level_one (σ : stabilizer (Point k ℓ (n + 1)) x) (hv : v ∈ torsion k ℓ 1) : σ.val • v = v := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hx.spans hv
  have one : 1 ∈ torsion k ℓ (n + 1) := torsion_mono n.succ_pos one_mem_torsion
  have mem : x ∈ torsion k ℓ (n + 1) := torsion_mono n.succ_pos hx.mem
  rw [Point.map_add _ (smul_mem_torsion ha one) (smul_mem_torsion hb mem), Point.map_smul _ ha one, Point.map_smul _ hb mem,
    Point.map_one, mem_stabilizer_iff.1 σ.2]

/-- The stabilizer of `x` is a 2-group, because squaring an element makes it fix one more level. -/
theorem isPGroup : IsPGroup 2 (stabilizer (Point k ℓ (n + 1)) x) := by
  have fixes (σ : stabilizer (Point k ℓ (n + 1)) x) (i) (le : i ≤ n + 1) :
      ∀ v ∈ torsion k ℓ i, (σ ^ 2 ^ i).val • v = v := by
    induction i with
    | zero => exact fun v hv => by rw [show v = 0 from mem_fiber.1 hv, Point.map_zero]
    | succ i ih =>
      intro v hv
      have below := ih (by omega) _ (mem_fiber_succ.1 hv)
      rw [pow_succ, pow_mul, pow_two]
      generalize σ ^ 2 ^ i = τ at below ⊢
      obtain ⟨d, hd, moved⟩ : ∃ d ∈ torsion k ℓ 1, τ.val • v = v + d := ⟨τ.val • v - v,
        by rw [mem_fiber, Function.iterate_one, map_sub, ← Point.map_φ _ (torsion_mono le hv), below, sub_self], by ring⟩
      rw [Subgroup.coe_mul, mul_smul, moved, Point.map_add _ (torsion_mono le hv) (torsion_mono n.succ_pos hd), moved,
        hx.fixes_level_one τ hd, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  exact fun σ => ⟨n + 1, Subtype.ext <| Subtype.ext <| Equiv.ext fun v =>
    Subtype.ext ((Point.smul_eq _ v.2).symm.trans (fixes σ _ le_rfl v v.2))⟩

/-- The orbit of `x` consists of torsion points of level 1 that are not constant. -/
theorem index_le : (stabilizer (Point k ℓ (n + 1)) x).index ≤ ℓ * (ℓ - 1) := by
  classical
  obtain ⟨s, size, scalar⟩ := exists_scalars k ℓ
  have constants : s.image (C (R := k)) ⊆ torsion k ℓ 1 := forall_mem_image.2 fun a ha => by
    simpa only [smul_eq_C_mul, mul_one] using smul_mem_torsion (scalar a ha) one_mem_torsion
  have count : #(torsion k ℓ 1 \ s.image (C (R := k))) = ℓ * (ℓ - 1) := by
    rw [card_sdiff_of_subset constants, card_fiber, card_image_of_injective _ C_injective, size, pow_one, pow_two,
      Nat.mul_sub_one]
  rw [index_stabilizer, ← count, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (finite_toSet _)
  rintro _ ⟨σ, rfl⟩
  refine mem_sdiff.2 ⟨Point.smul_mem_fiber σ (torsion_mono n.succ_pos hx.mem) hx.mem (Point.map_zero σ), fun h => ?_⟩
  obtain ⟨a, ha, same⟩ := mem_image.1 h
  have fixed : σ • (C a : k⟦X⟧) = C a := by
    simpa only [smul_eq_C_mul, mul_one, Point.map_one] using
      σ.map_smul (scalar a ha) (torsion_mono n.succ_pos one_mem_torsion)
  exact hx.nonconstant a (MulAction.injective σ (fixed.trans same).symm)

/-- At level 1, only the identity fixes `x`. -/
theorem stabilizer_level_one : stabilizer (Point k ℓ 1) x = ⊥ :=
  (Subgroup.eq_bot_iff_forall _).2 fun σ fixed =>
    Point.eq_one_of_fixes (n := 0) σ hx (mem_fiber.2 rfl) (mem_fiber.2 rfl) (Point.map_one σ) fixed

/-- **A form of weight 2 has the trace `1 / y`.** The products `1 / (v w)`, over the preimages `v` of 1 and `w` of `y`,
add up to `1 / y`. The group acts freely on these pairs, so we take one pair from each orbit. -/
theorem exists_trace_eq [Fintype (stabilizer (Point k ℓ (n + 1)) x)] {y : k⟦X⟧} (hy : IsCoordinate ℓ y) :
    ∃ f, IsForm (ℓ - 1) 2 f ∧
      ∑ σ : stabilizer (Point k ℓ (n + 1)) x, f (reciprocal k ℓ (n + 1) ∘ σ.val.val) = Ring.inverse y := by
  let pairs := fiber ℓ n (1 : k⟦X⟧) ×ˢ fiber ℓ n y
  have fst {p} (hp : p ∈ pairs) : p.1 ∈ torsion k ℓ (n + 1) := mem_fiber_trans (mem_product.1 hp).1 one_mem_torsion
  have snd {p} (hp : p ∈ pairs) : p.2 ∈ torsion k ℓ (n + 1) := mem_fiber_trans (mem_product.1 hp).2 hy.mem
  obtain ⟨R, hR, total⟩ := exists_representatives (G := stabilizer (Point k ℓ (n + 1)) x) pairs
    (fun σ p hp => mem_product.2 ⟨Point.smul_mem_fiber σ.val (fst hp) (mem_product.1 hp).1 (Point.map_one _),
      Point.smul_mem_fiber σ.val (snd hp) (mem_product.1 hp).2 (hx.fixes_level_one σ hy.mem)⟩)
    (fun σ p hp fixed => Subtype.ext <| Point.eq_one_of_fixes σ.val hy (mem_product.1 hp).1 (mem_product.1 hp).2
      (congrArg Prod.fst fixed) (congrArg Prod.snd fixed))
    fun p => Ring.inverse p.1 * Ring.inverse p.2
  choose f hf first using fun p : R => exists_form_inverse (fst (hR p.2))
  choose g hg second using fun p : R => exists_form_inverse (snd (hR p.2))
  refine ⟨_, IsForm.sum univ fun p => (hf p).mul (hg p), ?_⟩
  rw [sum_product' (f := fun v w => Ring.inverse v * Ring.inverse w), ← sum_mul_sum, sum_inverse_fiber ℓ n isUnit_one,
    sum_inverse_fiber ℓ n hy.isUnit, Ring.inverse_one, one_mul] at total
  refine Eq.trans (sum_congr rfl fun σ _ => ?_) total
  rw [← sum_coe_sort R]
  exact sum_congr rfl fun p _ => congrArg₂ (· * ·) (first p σ.val) (second p σ.val)

/-- Partial fractions are independent. -/
theorem independent {s : Finset k} (scalar : ∀ a ∈ s, a ^ ℓ = a) :
    LinearIndependent k fun a : s => Ring.inverse (x + C a.val) := by
  let embed := IsScalarTower.toAlgHom k k⟦X⟧ (FractionRing k⟦X⟧)
  have transcendental : Transcendental k (embed x) :=
    (transcendental_algebraMap_iff (IsFractionRing.injective k⟦X⟧ _)).2 hx.transcendental
  have inverse (a : s) : embed (Ring.inverse (x + C a.val)) = (embed x - algebraMap k _ a.val)⁻¹ :=
    eq_inv_of_mul_eq_one_left <| by
      rw [← embed.commutes, ← map_sub, ← map_mul, CharTwo.sub_eq_add, ← C_eq_algebraMap,
        Ring.inverse_mul_cancel _ (hx.add (scalar a a.2)).isUnit, map_one]
  refine .of_comp embed.toLinearMap ?_
  simpa only [Function.comp_def, AlgHom.toLinearMap_apply, inverse] using
    transcendental.linearIndependent_sub_inv.comp (fun a : s => a.val) Subtype.val_injective

end IsCoordinate

variable (k ℓ) in
theorem card_point_one_le : Fintype.card (Point k ℓ 1) ≤ ℓ * (ℓ - 1) := by
  obtain ⟨x, hx⟩ := exists_coordinate k ℓ
  rw [← Nat.card_eq_fintype_card, ← Subgroup.index_bot, ← hx.stabilizer_level_one]
  exact hx.index_le

variable (k ℓ n) in
/-- **The rate of the code is at least `1 / (ℓ - 1)`.** -/
theorem card_point_le : Fintype.card (Point k ℓ (n + 1)) ≤ (ℓ - 1) * Module.finrank k (code k ℓ (n + 1)) := by
  obtain ⟨⟨x, hx⟩, s, size, scalar⟩ := exists_coordinate k ℓ, exists_scalars k ℓ
  let G := stabilizer (Point k ℓ (n + 1)) x
  let : Fintype G := Fintype.ofFinite G
  choose f hf trace using fun a : s => hx.exists_trace_eq (n := n) (hx.add (scalar a a.2))
  have independent : LinearIndependent k fun p : s × G => f p.1 (reciprocal k ℓ (n + 1) ∘ p.2.val.val) :=
    linearIndependent_of_traces hx.isPGroup _
      (fun c τ => τ.val.2 _ ⟨2, IsForm.sum univ fun p : s × G => ((hf p.1).rename p.2.val.val).smul (c p)⟩)
      (funext trace ▸ hx.independent scalar)
  have dimension := card_le_finrank_code (ℓ := ℓ) (n := n + 1) independent fun p => ⟨_, (hf p.1).rename p.2.val.val, rfl⟩
  rw [Fintype.card_prod, Fintype.card_coe, size] at dimension
  calc Fintype.card (Point k ℓ (n + 1)) = Fintype.card G * G.index := by
        simp only [← Nat.card_eq_fintype_card, G.card_mul_index]
    _ ≤ Fintype.card G * (ℓ * (ℓ - 1)) := Nat.mul_le_mul_left _ hx.index_le
    _ = (ℓ - 1) * (ℓ * Fintype.card G) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ dimension

end DeterminantPCP.Curve
