import TowerProofs.LazySampling
/-! The ideal cipher (a permutation is the case of one key), both directions, answers shown in bundles. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype
namespace TowerProofs
variable {Key Blk In : Type} [Fintype Key] [Fintype Blk] {J : ℕ}
abbrev Ci (Key Blk : Type) := Key → Equiv.Perm Blk
noncomputable def conP (P : Finset ((Key × Blk) × Blk)) : Finset (Ci Key Blk) := {ω | ∀ t ∈ P, ω t.1.1 t.1.2 = t.2}
theorem mem_conP {P} {ω : Ci Key Blk} : ω ∈ conP P ↔ ∀ t ∈ P, ω t.1.1 t.1.2 = t.2 := by simp [conP]
theorem ci_fwd (P : Finset ((Key × Blk) × Blk)) (k x y) (hx : ∀ t ∈ P, t.1 ≠ (k, x)) :
    #(conP (insert ((k, x), y) P)) * (Fintype.card Blk - #P) ≤ #(conP P) := by
  refine le_trans (Nat.mul_le_mul_left (m := #(univ \ P.image (·.2))) _ ?_) ?_
  · rw [card_univ_diff]; exact Nat.sub_le_sub_left card_image_le _
  rw [← card_product]
  refine card_le_card_of_injOn (fun p => Function.update p.1 k (Equiv.swap y p.2 * p.1 k)) ?_ ?_
  · rintro ⟨ω, y'⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_conP, forall_mem_insert, mem_sdiff, mem_univ, true_and, mem_image, not_exists, not_and] at h ⊢
    intro t m
    by_cases e : t.1.1 = k
    · rw [e, Function.update_self, Equiv.Perm.mul_apply, ← e, h.1.2 t m]
      refine Equiv.swap_apply_of_ne_of_ne (fun c => hx t m (Prod.ext e ?_)) (h.2 t m)
      exact (ω k).injective (by rw [h.1.1, ← c, ← h.1.2 t m, e])
    · rw [Function.update_of_ne e]; exact h.1.2 t m
  · rintro ⟨ω, a⟩ h ⟨ω', a'⟩ h' e
    simp only [coe_product, Set.mem_prod, mem_coe, mem_conP, forall_mem_insert] at h h'
    have e1 := congrFun e k
    simp only [Function.update_self] at e1
    have : a = a' := by simpa [h.1.1, h'.1.1] using congrArg (· x) e1
    subst this
    refine Prod.ext (funext fun j => ?_) rfl
    by_cases c : j = k
    · exact c ▸ mul_left_cancel e1
    · simpa [Function.update_of_ne c] using congrFun e j
theorem ci_inv (P : Finset ((Key × Blk) × Blk)) (k x y) (hy : ∀ t ∈ P, (t.1.1, t.2) ≠ (k, y)) :
    #(conP (insert ((k, x), y) P)) * (Fintype.card Blk - #P) ≤ #(conP P) := by
  let f : (Key × Blk) × Blk → (Key × Blk) × Blk := fun t => ((t.1.1, t.2), t.1.2)
  have c : ∀ P, #(conP (P.image f)) = #(conP P) := fun P =>
    card_bijective (fun ω k => (ω k)⁻¹) (Function.Involutive.bijective fun ω => by simp) fun ω => by
      simp only [mem_conP, forall_mem_image, f, Equiv.Perm.inv_eq_iff_eq]
      exact ⟨fun h t m => (h m).symm ▸ by simp [← h m], fun h t m => (h t m).symm⟩
  have := ci_fwd (P.image f) k y x (by simpa only [forall_mem_image] using fun t m => hy t m)
  rw [c, show insert ((k, y), x) (P.image f) = (insert ((k, x), y) P).image f by rw [image_insert], c] at this
  exact le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left card_image_le _)) this
/-- Each oracle input z is a bundle of J points of the cipher. Real = the keys that can be asked backwards
(other keys pad short bundles); every point under such a key lies in a bundle. -/
structure Bun (Key Blk In : Type) (J : ℕ) where
  pt : In → Fin J → Key × Blk
  inj : ∀ {z j z' j'}, pt z j = pt z' j' → z = z' ∧ j = j'
  Real : Key → Prop
  own : Key × Blk → In × Fin J
  own_pt : ∀ k x, Real k → pt (own (k, x)).1 (own (k, x)).2 = (k, x)
namespace Bun
variable (b : Bun Key Blk In J)
def cell (ω : Ci Key Blk) (z : In) : Fin J → Blk := fun j => ω (b.pt z j).1 (b.pt z j).2
def src (ω : Ci Key Blk) : In ⊕ ({k // b.Real k} × Blk) → In
  | .inl z => z
  | .inr q => (b.own (q.1, (ω q.1)⁻¹ q.2)).1
@[reducible] noncomputable def ideal : Ideal (In ⊕ ({k // b.Real k} × Blk)) (In × (Fin J → Blk)) where
  Ω := Ci Key Blk
  fin := inferInstance
  ans ω q := (b.src ω q, b.cell ω (b.src ω q))
  Gr ω e := b.cell ω e.1 = e.2
  gr_ans _ _ := rfl
  ans_gr ω ω' q h := by
    have : b.src ω q = b.src ω' q := by
      rcases q with z | ⟨⟨k, r⟩, y⟩
      · rfl
      · have := congrFun h (b.own (k, (ω' k)⁻¹ y)).2
        simp only [cell, src, b.own_pt _ _ r] at this ⊢
        rw [show (ω k)⁻¹ y = (ω' k)⁻¹ y from Equiv.Perm.inv_eq_iff_eq.mpr (by simpa using this.symm)]
    rw [this]; exact Prod.ext rfl h
noncomputable def pts (D : Finset (In × (Fin J → Blk))) : Finset ((Key × Blk) × Blk) := (D ×ˢ univ).image fun p => (b.pt p.1.1 p.2, p.1.2 p.2)
theorem pts_card (D) : #(b.pts D) ≤ #D * J := card_image_le.trans (by simp)
theorem con_eq (D) : b.ideal.con D = conP (b.pts D) := by
  ext ω
  rw [Ideal.mem_con, mem_conP]
  simp only [pts, forall_mem_image, mem_product, mem_univ, and_true]
  exact ⟨fun h p m => congrFun (h _ m) _, fun h e m => funext fun j => h (x := (e, j)) m⟩
theorem fwd_point (D z c) (hz : ∀ e ∈ D, e.1 ≠ z) : #(b.ideal.con (insert (z, c) D)) * (Fintype.card Blk - (#D + 1) * J) ^ J ≤ #(b.ideal.con D) := by
  have key : ∀ S : Finset (Fin J), #(conP (S.image (fun j => (b.pt z j, c j)) ∪ b.pts D)) * (Fintype.card Blk - (#D + 1) * J) ^ #S ≤ #(conP (b.pts D)) := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | insert j S n ih =>
      rw [card_insert_of_notMem n, pow_succ', ← mul_assoc, image_insert, insert_union]
      refine le_trans (Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left ?_ _)) (ci_fwd _ (b.pt z j).1 (b.pt z j).2 _ ?_))) ih
      · have h1 := b.pts_card D
        have h2 : #S ≤ J := by simpa using card_le_univ S
        have h3 := card_union_le (S.image fun j => (b.pt z j, c j)) (b.pts D)
        have h4 := card_image_le (s := S) (f := fun j => (b.pt z j, c j))
        nlinarith
      · intro t m e
        rcases mem_union.mp m with m | m <;> obtain ⟨p, m', rfl⟩ := mem_image.mp m
        exacts [n ((b.inj e).2 ▸ m'), hz _ (mem_product.mp m').1 (b.inj e).1]
  have := key univ
  rw [card_univ, Fintype.card_fin] at this
  rw [con_eq, con_eq]
  convert this using 4
  ext t; simp only [pts, mem_image, mem_product, mem_univ, and_true, mem_insert, mem_union, true_and]
  exact ⟨fun ⟨p, m, e⟩ => m.elim (fun m => .inl ⟨p.2, by rw [← e, m]⟩) fun m => .inr ⟨p, m, e⟩,
    fun h => h.elim (fun ⟨j, e⟩ => ⟨((z, c), j), .inl rfl, e⟩) fun ⟨p, m, e⟩ => ⟨p, .inr m, e⟩⟩
/-- The step bound for a cipher. Forward: the density of bad cells; backward: the density of points whose bundle could be bad;
both times ρ, the loss of sampling without replacement. -/
theorem step {R : Finset (In × (Fin J → Blk)) → Prop} {u v ρ : ℝ} {M : ℕ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hM : M * J < Fintype.card Blk)
    (hρ : (Fintype.card Blk : ℝ) ^ J ≤ ρ * ((Fintype.card Blk - M * J : ℕ) : ℝ) ^ J) (hρ1 : (Fintype.card Blk : ℝ) ≤ ρ * ((Fintype.card Blk - M * J : ℕ) : ℝ))
    (hf : ∀ D z, ¬ R D → (#{c | R (insert (z, c) D)} : ℝ) ≤ (u + v * #D) * Fintype.card (Fin J → Blk))
    (hi : ∀ D k y, b.Real k → ¬ R D → (#{x | (∀ e ∈ D, e.1 ≠ (b.own (k, x)).1) ∧ ∃ c, c (b.own (k, x)).2 = y ∧ R (insert ((b.own (k, x)).1, c) D)} : ℝ) ≤ (u + v * #D) * Fintype.card Blk) :
    b.ideal.Step R M (ρ * u) (ρ * v) := by
  intro D q hD n
  have old : ∀ ω ∈ b.ideal.con D, R (insert (b.ideal.ans ω q) D) → ∀ e ∈ D, e.1 ≠ b.src ω q := fun ω m r e me c => by
    have : b.ideal.ans ω q = e := Prod.ext c.symm (show b.cell ω (b.src ω q) = e.2 from c ▸ (Ideal.mem_con _).mp m e me)
    rw [this, insert_eq_of_mem me] at r; exact n r
  have N0 : (0 : ℝ) < ((Fintype.card Blk - M * J : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hM
  have β0 : 0 ≤ u + v * #D := by positivity
  have gen : ∀ {T : Type} (f : Ci Key Blk → T) (S : Finset T) (L N : ℝ), 0 < L → N ≤ ρ * L → (#S : ℝ) ≤ (u + v * #D) * N →
      (∀ ω ∈ b.ideal.con D, R (insert (b.ideal.ans ω q) D) → f ω ∈ S) →
      (∀ s ∈ S, (#{ω ∈ {ω ∈ b.ideal.con D | R (insert (b.ideal.ans ω q) D)} | f ω = s} : ℝ) * L ≤ #(b.ideal.con D)) →
      (#{ω ∈ b.ideal.con D | R (insert (b.ideal.ans ω q) D)} : ℝ) ≤ (ρ * u + ρ * v * #D) * #(b.ideal.con D) := by
    intro T f S L N l0 hN hS mp pt
    refine le_of_mul_le_mul_right ?_ l0
    rw [card_eq_sum_card_fiberwise (f := f) (t := S) fun ω m => mp ω (mem_filter.mp m).1 (mem_filter.mp m).2, Nat.cast_sum, sum_mul]
    refine (sum_le_card_nsmul _ _ _ pt).trans ?_
    rw [nsmul_eq_mul, mul_right_comm]
    refine mul_le_mul_of_nonneg_right (hS.trans ?_) (by positivity)
    have := mul_le_mul_of_nonneg_left hN β0
    nlinarith
  rcases q with z | ⟨⟨k, r⟩, y⟩
  · refine gen (fun ω => b.cell ω z) {c | R (insert (z, c) D)} _ _ (pow_pos N0 J) hρ (by simpa using hf D z n) (fun ω _ r => mem_filter.mpr ⟨mem_univ _, r⟩) fun c _ => ?_
    by_cases f : ∀ e ∈ D, e.1 ≠ z
    · have := b.fwd_point D z c f
      rw [← Nat.cast_pow, ← Nat.cast_mul]
      refine Nat.cast_le.mpr (le_trans (Nat.mul_le_mul (card_le_card fun ω m => ?_) (Nat.pow_le_pow_left (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hD) _) _)) this)
      simp only [mem_filter] at m
      exact (Ideal.mem_con _).mpr ((forall_mem_insert _ _ _).mpr ⟨m.2, (Ideal.mem_con _).mp m.1.1⟩)
    · rw [filter_false_of_mem fun ω m _ => f (old ω (mem_filter.mp m).1 (mem_filter.mp m).2)]; simp
  · refine gen (fun ω => (ω k)⁻¹ y) _ _ _ N0 hρ1 (hi D k y r n) (fun ω m h => ?_) fun x hx => ?_
    · exact mem_filter.mpr ⟨mem_univ _, old ω m h, _, by simp [cell, src, b.own_pt _ _ r], h⟩
    · by_cases f : ∀ t ∈ b.pts D, (t.1.1, t.2) ≠ (k, y)
      · have := ci_inv (b.pts D) k x y f
        rw [← Nat.cast_mul, con_eq]
        refine Nat.cast_le.mpr (le_trans (Nat.mul_le_mul (card_le_card fun ω m => ?_) (Nat.sub_le_sub_left ((b.pts_card D).trans (Nat.mul_le_mul_right _ hD.le)) _)) this)
        simp only [mem_filter] at m
        exact mem_conP.mpr ((forall_mem_insert _ _ _).mpr ⟨by simp [← m.2], mem_conP.mp m.1.1⟩)
      · rw [filter_false_of_mem]; · simp
        intro ω m e
        push Not at f
        obtain ⟨t, mt, et⟩ := f
        have c := mem_conP.mp (b.con_eq D ▸ (mem_filter.mp m).1) t mt
        obtain ⟨p, mp, rfl⟩ := mem_image.mp mt
        simp only [Prod.mk.injEq] at et c
        refine (mem_filter.mp hx).2.1 _ (mem_product.mp mp).1 (b.inj (j := p.2) ((Prod.ext et.1 ?_).trans (b.own_pt k x r).symm)).1
        rw [← e, ← et.2, ← c, et.1]; simp
end Bun
end TowerProofs
