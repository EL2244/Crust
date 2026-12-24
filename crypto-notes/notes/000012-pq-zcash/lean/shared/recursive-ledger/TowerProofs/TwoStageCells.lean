import TowerProofs.IdealCipher
import TowerProofs.IopCompilation
/-! Two-stage cells: a call is shown together with the bundle that its answer selects (squeezes on the new state). -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace TowerProofs
theorem mf {α : Type} {p : α → Prop} {i : DecidablePred p} {s : Finset α} {a} : a ∈ @filter α p i s ↔ a ∈ s ∧ p a := mem_filter
theorem fiber_bound {Ω T : Type} (A : Finset Ω) (f : Ω → T) (S : Finset T) (g : T → ℝ) (mp : ∀ ω ∈ A, f ω ∈ S) (pt : ∀ s ∈ S, (#{ω ∈ A | f ω = s} : ℝ) ≤ g s) :
    (#A : ℝ) ≤ ∑ s ∈ S, g s := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := S) mp, Nat.cast_sum]; exact sum_le_sum pt
/-- A primitive seen point by point: a fresh forward answer has point mass at most ρ/|Out|. -/
structure Pw (In Out : Type) [Fintype Out] (ρ : ℝ) (M : ℕ) where
  Ω : Type
  fin : Fintype Ω
  fw : Ω → In → Out
  fwd : ∀ (D : Finset (In × Out)) z y, #D < M → (∀ e ∈ D, e.1 ≠ z) →
    (#{ω | ∀ e ∈ insert (z, y) D, fw ω e.1 = e.2} : ℝ) * Fintype.card Out ≤ ρ * #{ω | ∀ e ∈ D, fw ω e.1 = e.2}
attribute [instance] Pw.fin
namespace Pw
variable {In0 In Out Qy : Type} [Fintype Out] [Nonempty Out] {ρ : ℝ} {M : ℕ} (P : Pw In0 Out ρ M)
noncomputable def con (D : Finset (In0 × Out)) : Finset P.Ω := {ω | ∀ e ∈ D, P.fw ω e.1 = e.2}
theorem mem_con {D ω} : ω ∈ P.con D ↔ ∀ e ∈ D, P.fw ω e.1 = e.2 := by simp [con]
theorem set (D z) (S : Finset Out) (hD : #D < M) (f : ∀ e ∈ D, e.1 ≠ z) : (#{ω ∈ P.con D | P.fw ω z ∈ S} : ℝ) ≤ #S * (ρ / Fintype.card Out * #(P.con D)) := by
  have N0 : (0 : ℝ) < Fintype.card Out := by exact_mod_cast Fintype.card_pos
  rw [← nsmul_eq_mul, ← sum_const]
  refine fiber_bound _ (P.fw · z) S _ (fun ω m => (mf.mp m).2) fun y _ => ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ N0]
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun ω m => ?_)) N0.le) (P.fwd D z y hD f)
  simp only [mem_filter, mem_con, mem_univ, true_and, forall_mem_insert] at m ⊢
  exact ⟨m.2, m.1.1⟩
/-- answers seen through a bijection that may depend on the input (feed-forward) -/
@[reducible] noncomputable def map (f : In0 → Out ≃ Out) : Pw In0 Out ρ M where
  Ω := P.Ω
  fin := P.fin
  fw ω z := f z (P.fw ω z)
  fwd D z y hD n := by
    have := P.fwd (D.image fun e => (e.1, (f e.1).symm e.2)) z ((f z).symm y) (card_image_le.trans_lt hD) (by simpa only [forall_mem_image] using n)
    simp only [forall_mem_insert, forall_mem_image, Equiv.eq_symm_apply] at this ⊢
    convert this
theorem map_con (f : In0 → Out ≃ Out) (D) : (P.map f).con D = P.con (D.image fun e => (e.1, (f e.1).symm e.2)) := by
  ext; simp only [mem_con, forall_mem_image, Equiv.eq_symm_apply]
/-- emb = the real inputs; sq z y = the input selected by the answer y; src = the input that a query shows -/
structure Two (In Qy : Type) where
  emb : In → In0
  inj : Function.Injective emb
  sq : In → Out → In0
  src : P.Ω → Qy → In
  src_eq : ∀ ω ω' q, P.fw ω (emb (src ω' q)) = P.fw ω' (emb (src ω' q)) → src ω q = src ω' q
namespace Two
variable {P} (t : P.Two In Qy)
def fw (ω : P.Ω) (z : In) : Out × Out := (P.fw ω (t.emb z), P.fw ω (t.sq z (P.fw ω (t.emb z))))
@[reducible] noncomputable def ideal : Ideal Qy (In × Out × Out) where
  Ω := P.Ω
  fin := P.fin
  ans ω q := (t.src ω q, t.fw ω (t.src ω q))
  Gr ω e := t.fw ω e.1 = e.2
  gr_ans _ _ := rfl
  ans_gr ω ω' q h := by rw [t.src_eq ω ω' q (congrArg Prod.fst h)]; exact Prod.ext rfl h
noncomputable def flat (D : Finset (In × Out × Out)) : Finset (In0 × Out) := D.image (fun e => (t.emb e.1, e.2.1)) ∪ D.image fun e => (t.sq e.1 e.2.1, e.2.2)
theorem flat_card (D) : #(t.flat D) ≤ 2 * #D := (card_union_le _ _).trans (by rw [two_mul]; exact add_le_add card_image_le card_image_le)
theorem con_eq (D) : t.ideal.con D = P.con (t.flat D) := by
  ext ω
  rw [Ideal.mem_con, mem_con]
  simp only [flat, forall_mem_union, forall_mem_image]
  exact ⟨fun h => ⟨fun e m => congrArg Prod.fst (h e m), fun e m => by rw [← h e m]; rfl⟩, fun h e m => Prod.ext (h.1 m) (by rw [fw, h.1 m]; exact h.2 m)⟩
/-- the selected input was shown before -/
def Late (D : Finset (In × Out × Out)) (z : In) (y : Out) : Prop := t.sq z y = t.emb z ∨ ∃ e ∈ D, t.sq z y = t.emb e.1 ∨ t.sq z y = t.sq e.1 e.2.1
theorem step2 {R : Finset (In × Out × Out) → Prop} {u v : ℝ} {m : ℕ} (hm : 2 * m ≤ M) (ρ1 : 1 ≤ ρ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (qry : ∀ q, (∃ z, ∀ ω, t.src ω q = z) ∨ ∀ D, #D < m → ¬ R D → (#{ω ∈ P.con (t.flat D) | (∀ e ∈ D, e.1 ≠ t.src ω q) ∧ (∀ e ∈ t.flat D, e.1 ≠ t.emb (t.src ω q)) ∧
      R (insert (t.ideal.ans ω q) D)} : ℝ) ≤ ρ * (u + v * #D) * #(P.con (t.flat D)))
    (hf : ∀ D z, ¬ R D → (∀ e ∈ D, e.1 ≠ z) → (#{c | R (insert (z, c) D) ∨ t.Late D z c.1} : ℝ) ≤ (u + v * #D) * Fintype.card (Out × Out))
    (inert : ∀ D z c, (∃ z' y, t.sq z' y = t.emb z) → (∀ e ∈ D, e.1 ≠ z) → R (insert (z, c) D) → R D) :
    t.ideal.Step R m (ρ ^ 2 * u) (ρ ^ 2 * v) := by
  intro D q hD n
  have N0 : (0 : ℝ) < Fintype.card Out := by exact_mod_cast Fintype.card_pos
  have fc := t.flat_card D
  have β0 : 0 ≤ u + v * #D := by positivity
  have new : ∀ ω ∈ t.ideal.con D, R (insert (t.ideal.ans ω q) D) → (∀ e ∈ D, e.1 ≠ t.src ω q) ∧ (∀ e ∈ t.flat D, e.1 ≠ t.emb (t.src ω q)) ∧ R (insert (t.ideal.ans ω q) D) := fun ω c r => by
    have f : ∀ e ∈ D, e.1 ≠ t.src ω q := fun e me k => by
      have : t.ideal.ans ω q = e := Prod.ext k.symm (show t.fw ω (t.src ω q) = e.2 from k ▸ (Ideal.mem_con _).mp c e me)
      rw [this, insert_eq_of_mem me] at r; exact n r
    refine ⟨f, fun e me k => ?_, r⟩
    rcases mem_union.mp me with me | me <;> obtain ⟨e', m', rfl⟩ := mem_image.mp me
    exacts [f e' m' (t.inj k), n (inert D _ _ ⟨_, _, k⟩ f r)]
  rw [show ρ ^ 2 * u + ρ ^ 2 * v * #D = ρ ^ 2 * (u + v * #D) by ring]
  rcases qry q with ⟨z, hz⟩ | h
  · by_cases ex : ∃ ω ∈ t.ideal.con D, R (insert (t.ideal.ans ω q) D)
    swap
    · rw [filter_false_of_mem fun ω c r => ex ⟨ω, c, r⟩, card_empty, Nat.cast_zero]; positivity
    obtain ⟨ω0, c0, r0⟩ := ex
    obtain ⟨f1, f2, -⟩ := new ω0 c0 r0
    rw [hz] at f1 f2
    have key := fiber_bound {ω ∈ t.ideal.con D | R (insert (t.ideal.ans ω q) D)} (P.fw · (t.emb z)) univ
      (fun y => (#{c | R (insert (z, y, c) D) ∨ t.Late D z y} : ℝ) * (ρ / Fintype.card Out * (ρ / Fintype.card Out * #(P.con (t.flat D))))) (fun _ _ => mem_univ _) fun y _ => by
      have h1 : (#(P.con (insert (t.emb z, y) (t.flat D))) : ℝ) ≤ ρ / Fintype.card Out * #(P.con (t.flat D)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ N0]; exact P.fwd _ _ y (by omega) f2
      have sub : ∀ ω ∈ ({ω ∈ {ω ∈ t.ideal.con D | R (insert (t.ideal.ans ω q) D)} | P.fw ω (t.emb z) = y} : Finset P.Ω),
          ω ∈ P.con (insert (t.emb z, y) (t.flat D)) ∧ R (insert (z, y, P.fw ω (t.sq z y)) D) := fun ω m => by
        simp only [mem_filter, con_eq] at m
        refine ⟨P.mem_con.mpr ((forall_mem_insert _ _ _).mpr ⟨m.2, P.mem_con.mp m.1.1⟩), ?_⟩
        have := m.1.2; simp only [hz, fw, m.2] at this; exact this
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity))
      by_cases l : t.Late D z y
      · refine (Nat.cast_le.mpr (card_le_card fun ω m => (sub ω m).1)).trans ?_
        rw [filter_true_of_mem fun _ _ => Or.inr l, card_univ, ← mul_assoc, mul_div_cancel₀ _ N0.ne']
        exact le_mul_of_one_le_left (by positivity) ρ1
      · refine le_trans (Nat.cast_le.mpr (card_le_card fun ω m => mf.mpr ⟨(sub ω m).1, mf.mpr ⟨mem_univ _, .inl (sub ω m).2⟩⟩))
          (P.set _ (t.sq z y) _ (by have := card_insert_le (t.emb z, y) (t.flat D); omega) fun e me k => l ?_)
        rcases mem_insert.mp me with rfl | me
        · exact .inl k.symm
        · rcases mem_union.mp me with me | me <;> obtain ⟨e', m', rfl⟩ := mem_image.mp me
          exacts [.inr ⟨e', m', .inl k.symm⟩, .inr ⟨e', m', .inr k.symm⟩]
    refine key.trans ?_
    have tot := hf D z n f1
    rw [card_filter, Fintype.sum_prod_type, Fintype.card_prod] at tot
    simp only [← card_filter] at tot
    rw [← sum_mul, ← Nat.cast_sum, con_eq]
    refine (mul_le_mul_of_nonneg_right (le_trans (le_of_eq (by congr)) tot) (by positivity)).trans (le_of_eq ?_)
    push_cast; field_simp
  · refine le_trans (Nat.cast_le.mpr (card_le_card fun ω c => ?_)) ((h D hD n).trans ?_)
    · have := mf.mp c
      exact mf.mpr ⟨t.con_eq D ▸ this.1, new ω this.1 this.2⟩
    · rw [con_eq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith) β0) (by positivity)
theorem step {R : Finset (In × Out × Out) → Prop} {u v ν : ℝ} {m : ℕ} (hm : 2 * m ≤ M) (ρ1 : 1 ≤ ρ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hν : ν ≤ u) (wf : In → Prop)
    (qry : ∀ q, (∃ z, ∀ ω, t.src ω q = z) ∨ ∀ D, #D < M →
      (#{ω ∈ P.con D | (∀ e ∈ D, e.1 ≠ t.emb (t.src ω q)) ∧ wf (t.src ω q)} : ℝ) ≤ ρ * ν * #(P.con D))
    (hf : ∀ D z, ¬ R D → (∀ e ∈ D, e.1 ≠ z) → (#{c | R (insert (z, c) D) ∨ t.Late D z c.1} : ℝ) ≤ (u + v * #D) * Fintype.card (Out × Out))
    (inert : ∀ D z c, (¬ wf z ∨ ∃ z' y, t.sq z' y = t.emb z) → (∀ e ∈ D, e.1 ≠ z) → R (insert (z, c) D) → R D) :
    t.ideal.Step R m (ρ ^ 2 * u) (ρ ^ 2 * v) := by
  refine t.step2 hm ρ1 hu hv (fun q => (qry q).imp_right fun h D hD n => ?_) hf fun D z c k => inert D z c (.inr k)
  have fc := t.flat_card D
  refine le_trans (Nat.cast_le.mpr (card_le_card fun ω c => ?_)) ((h (t.flat D) (by omega)).trans ?_)
  · have := mf.mp c
    exact mf.mpr ⟨this.1, this.2.2.1, by_contra fun w => n (inert D _ _ (.inl w) this.2.1 this.2.2.2)⟩
  · have : 0 ≤ v * #D := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (by positivity)
end Two
end Pw

variable {Key Blk In : Type} [Fintype Key] [Fintype Blk] {J M : ℕ} {ρ : ℝ}
theorem rho_pow (hM : M * J < Fintype.card Blk) (hJ : 0 < J) (hρ : (Fintype.card Blk : ℝ) ≤ ρ * (Fintype.card Blk - M * J * J : ℝ)) (ρ0 : 0 ≤ ρ) :
    (Fintype.card Blk : ℝ) ^ J ≤ ρ * ((Fintype.card Blk - M * J : ℕ) : ℝ) ^ J ∧ (Fintype.card Blk : ℝ) ≤ ρ * ((Fintype.card Blk - M * J : ℕ) : ℝ) := by
  have N0 : (0 : ℝ) < Fintype.card Blk := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hM
  have c : ((Fintype.card Blk - M * J : ℕ) : ℝ) = Fintype.card Blk - M * J := by rw [Nat.cast_sub hM.le]; push_cast; rfl
  have hM' : (M * J : ℝ) < Fintype.card Blk := by exact_mod_cast hM
  have J1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have MJ : (0 : ℝ) ≤ M * J := by positivity
  rw [c]
  refine ⟨?_, hρ.trans (mul_le_mul_of_nonneg_left (by nlinarith) ρ0)⟩
  generalize (Fintype.card Blk : ℝ) = N at *
  have be := one_add_mul_le_pow (a := -(M * J / N)) (by have := (div_lt_one N0).mpr hM'; linarith) J
  have e : N - M * J = N * (1 + -(M * J / N)) := by field_simp; ring
  have h1 : 1 ≤ ρ * (1 + J * -(M * J / N)) := by
    refine le_of_mul_le_mul_left ?_ N0
    have : N * (ρ * (1 + J * -(M * J / N))) = ρ * (N - M * J * J) := by field_simp; ring
    rw [this, mul_one]; exact hρ
  rw [e, mul_pow, mul_left_comm]
  exact le_mul_of_one_le_right (by positivity) (h1.trans (mul_le_mul_of_nonneg_left be ρ0))
namespace Bun
variable (b : Bun Key Blk In J)
theorem con_eq' (D : Finset (In × (Fin J → Blk))) : ({ω | ∀ e ∈ D, b.cell ω e.1 = e.2} : Finset (Ci Key Blk)) = b.ideal.con D := by
  ext ω; rw [Ideal.mem_con]; simp
/-- the ideal cipher, point by point -/
@[reducible] noncomputable def pw (ρ0 : 0 ≤ ρ) (h : (Fintype.card Blk : ℝ) ^ J ≤ ρ * ((Fintype.card Blk - M * J : ℕ) : ℝ) ^ J) : Pw In (Fin J → Blk) ρ M where
  Ω := Ci Key Blk
  fin := inferInstance
  fw := b.cell
  fwd D z c hD f := by
    have := (Nat.cast_le (α := ℝ)).mpr (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hD) _) _)) (b.fwd_point D z c f))
    rw [← con_eq', ← con_eq', Nat.cast_mul, Nat.cast_pow] at this
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    rw [mul_left_comm]
    convert mul_le_mul_of_nonneg_left this ρ0
/-- a backward call meets a fresh bundle of the set W with probability at most ρ times its density -/
theorem inv_set {ν : ℝ} (hM : M * J < Fintype.card Blk) (h : (Fintype.card Blk : ℝ) ≤ ρ * ((Fintype.card Blk - M * J : ℕ) : ℝ)) (ν0 : 0 ≤ ν) (W : Blk → Prop) {k} (r : b.Real k) (y)
    (dens : (#{x | W x} : ℝ) ≤ ν * Fintype.card Blk) (D : Finset (In × (Fin J → Blk))) (hD : #D < M) :
    (#{ω ∈ b.ideal.con D | (∀ e ∈ D, e.1 ≠ (b.own (k, (ω k)⁻¹ y)).1) ∧ W ((ω k)⁻¹ y)} : ℝ) ≤ ρ * ν * #(b.ideal.con D) := by
  have N0 : (0 : ℝ) < ((Fintype.card Blk - M * J : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hM
  refine (fiber_bound _ (fun ω => (ω k)⁻¹ y) {x | W x} (fun _ => #(b.ideal.con D) / ((Fintype.card Blk - M * J : ℕ) : ℝ))
    (fun ω m => mf.mpr ⟨mem_univ _, (mf.mp m).2.2⟩) fun x _ => ?_).trans ?_
  · rw [le_div_iff₀ N0]
    by_cases f : ∀ t ∈ b.pts D, (t.1.1, t.2) ≠ (k, y)
    · rw [← Nat.cast_mul, con_eq]
      refine Nat.cast_le.mpr (le_trans (Nat.mul_le_mul (card_le_card fun ω m => ?_) (Nat.sub_le_sub_left ((b.pts_card D).trans (Nat.mul_le_mul_right _ hD.le)) _)) (ci_inv (b.pts D) k x y f))
      simp only [mem_filter] at m
      exact mem_conP.mpr ((forall_mem_insert _ _ _).mpr ⟨by simp [← m.2], mem_conP.mp m.1.1⟩)
    · rw [filter_false_of_mem]; · simp
      intro ω m e
      push Not at f
      obtain ⟨t, mt, et⟩ := f
      have c := mem_conP.mp (b.con_eq D ▸ (mf.mp m).1) t mt
      obtain ⟨p, mp, rfl⟩ := mem_image.mp mt
      simp only [Prod.mk.injEq] at et c
      refine (mf.mp m).2.1 _ (mem_product.mp mp).1 (b.inj (j := p.2) ((Prod.ext et.1 ?_).trans (b.own_pt k _ r).symm)).1
      rw [← et.2, ← c, et.1]; simp
  · rw [sum_const, nsmul_eq_mul, mul_div_assoc', div_le_iff₀ N0, mul_right_comm]
    refine mul_le_mul_of_nonneg_right (dens.trans ?_) (by positivity)
    have := mul_le_mul_of_nonneg_left h ν0
    nlinarith
end Bun
end TowerProofs
