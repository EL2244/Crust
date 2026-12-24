import Join.ApprovalIopDefs
import LayoutProtocol.UniformProbability
/-! Hiding and completeness for all coins. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger.ApprovalProof
namespace Hide
variable {B : Type} [Field B]
theorem nd {p : B[X]} {n d : ℕ} (h : p.degree < n) (hn : n ≤ d + 1) : p.natDegree ≤ d := by
  by_cases h0 : p = 0
  · simp [h0]
  · have := (natDegree_lt_iff_degree_lt h0).2 h; omega
theorem row {I : Type} [Fintype I] {x : I → B} (hx : Function.Injective x) (T : Finset B) (hT : ∀ ω, x ω ∉ T) {d : ℕ}
    (hd : d + 1 = Fintype.card I + #T) (w : I → B) (c : T → B) :
    ∃! g : B[X], g.natDegree ≤ d ∧ (∀ ω, g.eval (x ω) = w ω) ∧ ∀ a : T, g.eval a.1 = c a := by
  have inj : Function.Injective (Sum.elim x Subtype.val : I ⊕ T → B) :=
    hx.sumElim Subtype.val_injective fun ω a e => hT ω (e ▸ a.2)
  have cd : Fintype.card (I ⊕ T) = d + 1 := by simp [hd]
  refine existsUnique_of_exists_of_unique ⟨Lagrange.interpolate univ (Sum.elim x Subtype.val : I ⊕ T → B) (Sum.elim w c),
    nd (Lagrange.degree_interpolate_lt _ inj.injOn) cd.le,
    fun ω => Lagrange.eval_interpolate_at_node _ inj.injOn (mem_univ (Sum.inl ω : I ⊕ T)),
    fun a => Lagrange.eval_interpolate_at_node _ inj.injOn (mem_univ (Sum.inr a : I ⊕ T))⟩ fun g g' h h' => ?_
  refine eq_of_natDegree_lt_card_of_eval_eq g g' inj (fun i => ?_) (by have := h.1; have := h'.1; omega)
  rcases i with ω | a
  exacts [(h.2.1 ω).trans (h'.2.1 ω).symm, (h.2.2 a).trans (h'.2.2 a).symm]
/-- The mask and the values of its second row at T fix both rows, and take all values. -/
theorem mask {M : B[X]} (M0 : M ≠ 0) (T : Finset B) {d : ℕ} (hd : d + 1 = M.natDegree + #T) (m : B[X])
    (hm : m.natDegree ≤ d + M.natDegree) (c : T → B) : ∃! z : B[X] × B[X], z.1.natDegree ≤ d ∧ z.2.natDegree ≤ d ∧
      z.1 + M * z.2 = m ∧ ∀ a : T, z.2.eval a.1 = c a := by
  let e := Lagrange.interpolate (univ : Finset T) Subtype.val fun a => c a - (m / M).eval a.1
  have e1 : e.degree < (#T : ℕ) :=
    Fintype.card_coe T ▸ Lagrange.degree_interpolate_lt (s := (univ : Finset T)) _ Subtype.val_injective.injOn
  have e2 : ∀ a : T, e.eval a.1 = c a - (m / M).eval a.1 := fun a =>
    Lagrange.eval_interpolate_at_node _ Subtype.val_injective.injOn (mem_univ a)
  have r : (m % M).natDegree ≤ d := nd (degree_eq_natDegree M0 ▸ degree_mod_lt m M0) (by omega)
  have sp := EuclideanDomain.mod_add_div m M
  have q : (m / M).natDegree ≤ d := by
    by_cases q0 : m / M = 0
    · simp [q0]
    have := natDegree_sub_le m (m % M)
    rw [← eq_sub_of_add_eq' sp, natDegree_mul M0 q0] at this
    omega
  refine existsUnique_of_exists_of_unique ⟨(m % M - M * e, m / M + e), (natDegree_sub_le _ _).trans (max_le r
    (nd (ClaimLayer.deg_mul_lt le_rfl e1 le_rfl) (by omega))), natDegree_add_le_of_degree_le q (nd e1 (by omega)),
    by linear_combination sp, fun a => by simp [e2]⟩ fun z z' h h' => ?_
  have s : M * (z.2 - z'.2) = z'.1 - z.1 := by linear_combination h.2.2.1 - h'.2.2.1
  have z2 : z.2 - z'.2 = 0 := by_contra fun z0 => z0 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ T
    (fun a ha => by simp [h.2.2.2 ⟨a, ha⟩, h'.2.2.2 ⟨a, ha⟩]) (by
      have := natDegree_sub_le z'.1 z.1
      rw [← s, natDegree_mul M0 z0] at this
      have := h.1; have := h'.1; omega))
  rw [z2, mul_zero] at s
  exact Prod.ext (sub_eq_zero.1 s.symm).symm (sub_eq_zero.1 z2)
end Hide

section outer
variable {B L H D U I P C G : Type} [Field B] [Field L] [Algebra B L] [Fintype B] [Fintype L] [Fintype H]
  [Fintype D] [Fintype U] [Fintype I] [Fintype P] [Fintype C] [Fintype G]
  (n : Inner B L D I P C) (κ : Module.Basis U B L) {x : I → B} {M : B[X]} (Γ : G → (Rw D U → B) →ₗ[B] (H → B)) {d : ℕ}
namespace Hide
theorem data_deg (hx : Function.Injective x) {φ : D → B[X]} (h : Low d φ) (r y δ u) :
    (∑ i, wt n κ x r y δ i u * φ i).natDegree ≤ d + Fintype.card I :=
  natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans (by
    have : (wt n κ x r y δ i u).natDegree ≤ Fintype.card I :=
      natDegree_le_iff_degree_le.2 (Lagrange.degree_interpolate_lt (s := univ) _ hx.injOn).le
    have := h i; omega)
theorem data_sum (hx : Function.Injective x) (φ : D → B[X]) (r y δ u) (h : n.True r y fun i ω => (φ i).eval (x ω)) :
    ∑ ω, (∑ i, wt n κ x r y δ i u * φ i).eval (x ω) = κ.repr (∑ p, δ p * y p) u := by
  have e : ∑ p, δ p * y p = ∑ ω, ∑ i, (φ i).eval (x ω) • ∑ p, δ p * n.a r y p i ω := by
    rw [sum_congr rfl fun p _ => congrArg (δ p * ·) (h p)]
    simp only [mul_sum, smul_sum, mul_smul_comm]
    rw [sum_comm, sum_comm (s := (univ : Finset I))]
    exact sum_congr rfl fun i _ => sum_comm
  rw [e, map_sum, Finsupp.finsetSum_apply]
  refine sum_congr rfl fun ω _ => ?_
  rw [eval_finsetSum, map_sum, Finsupp.finsetSum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul, wt, Lagrange.eval_interpolate_at_node _ hx.injOn (mem_univ ω), map_smul, Finsupp.smul_apply, smul_eq_mul,
    mul_comm]
theorem comb_deg (g) {φ : Rw D U → B[X]} (h : Low d φ) (e : H) :
    (∑ i, Polynomial.C (Γ g (Pi.single i 1) e) * φ i).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (h i)
theorem comb_eval (g) (φ : Rw D U → B[X]) (e : H) (a : B) :
    (∑ i, Polynomial.C (Γ g (Pi.single i 1) e) * φ i).eval a = Γ g (fun i => (φ i).eval a) e := by
  conv_rhs => rw [pi_eq_sum_univ' (fun i => (φ i).eval a), map_sum]
  simp [eval_finsetSum, mul_comm]
end Hide
open Hide
variable {Pad : Type} (F : n.Fill Pad) (g : G) (r : C) (δ : P → L) (T : Finset B)
/-- Completeness, for all coins and any set of opened points. -/
theorem complete (hx : Function.Injective x) (hM : M.natDegree ≤ Fintype.card I) :
    Set.MapsTo (view n κ x M Γ F g r δ T) (Tapes n x M d F) (Views n κ x M Γ d g r δ T) := by
  rintro ⟨π, μ, φ⟩ ⟨h1, h2, h3, h4, h5⟩
  refine ⟨rfl, rfl, rfl, ⟨fun e => natDegree_add_le_of_degree_le (h2 e) (comb_deg Γ g h3 e), (F.bij r).mapsTo h1,
    fun u => natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ((h3 _).trans (by omega))
      (natDegree_mul_le.trans (by have := h3 (.inr (1, u)); simp only at this ⊢; omega)))
      (data_deg n κ hx (fun i => h3 (.inl i)) _ _ _ u), fun u => ?_⟩, fun a => ⟨fun e => ?_, fun u => ?_⟩⟩
  · have := data_sum n κ hx (fun i => φ (.inl i)) r _ δ u (by have := F.tru r π h1; rwa [← h4] at this)
    simp only [view, honW, eval_add (p := _ + _), sum_add_distrib, this]
    rw [h5 u, zero_add]
  · simp only [view, honR, eval_add, comb_eval]
  · simp only [view, honW, eval_add, eval_mul, eval_finsetSum]
/-- With exactly l opened points off the symbol points, the view runs once through the accepted views. -/
theorem hides (hx : Function.Injective x) (hT : ∀ ω, x ω ∉ T) (hd : d + 1 = Fintype.card I + #T)
    (hM : M.natDegree = Fintype.card I) (M0 : M ≠ 0) :
    Set.BijOn (view n κ x M Γ F g r δ T) (Tapes n x M d F) (Views n κ x M Γ d g r δ T) := by
  refine ⟨complete n κ Γ F g r δ T hx hM.le, ?_, ?_⟩
  · rintro ⟨π, μ, φ⟩ ⟨h1, -, h3, h4, -⟩ ⟨π', μ', φ'⟩ ⟨h1', -, h3', h4', -⟩ e
    obtain rfl : π = π' := (F.bij r).injOn h1 h1' (congrArg (·.1.y) e)
    have o : ∀ i (a : T), (φ i).eval a.1 = (φ' i).eval a.1 := fun i a => congrArg (fun v => (v.2 a).2 i) e
    have e1 : ∀ i, φ (.inl i) = φ' (.inl i) := fun i => (row hx T hT hd (F.t π i) _).unique
      ⟨h3 _, congrFun (congrFun h4 i), o _⟩ ⟨h3' _, congrFun (congrFun h4' i), fun _ => rfl⟩
    have e2 : ∀ u, (φ (.inr (0, u)), φ (.inr (1, u))) = (φ' (.inr (0, u)), φ' (.inr (1, u))) := fun u => by
      have w : honW n κ x M r _ δ φ u = honW n κ x M r _ δ φ' u := congrArg (·.1.W u) e
      simp only [honW, e1] at w
      exact (mask M0 T (hM ▸ hd) _ (natDegree_add_le_of_degree_le ((h3' _).trans (by omega)) (natDegree_mul_le.trans
        (by have := h3' (.inr (1, u)); simp only at this; omega))) _).unique ⟨h3 _, h3 _, add_right_cancel w, o _⟩
        ⟨h3' _, h3' _, rfl, fun _ => rfl⟩
    obtain rfl : φ = φ' := funext fun i => by
      rcases i with i | ⟨j, u⟩
      · exact e1 i
      · fin_cases j
        exacts [congrArg Prod.fst (e2 u), congrArg Prod.snd (e2 u)]
    obtain rfl : μ = μ' := funext fun h => add_right_cancel (congrArg (·.1.R h) e)
    rfl
  · rintro ⟨⟨g, r, R, y, δ, W⟩, v⟩ ⟨rfl, rfl, rfl, ⟨c1, c2, c3, c4⟩, ft⟩
    obtain ⟨π, hπ, rfl⟩ := (F.bij r).surjOn c2
    choose φ f1 f2 f3 using fun i => (row hx T hT hd (F.t π i) fun a => (v a).2 (.inl i)).exists
    have ds := fun u => data_sum n κ hx φ r _ δ u (by simpa only [f2] using F.tru r π hπ)
    choose z z1 z2 z3 z4 using fun u => (mask M0 T (hM ▸ hd) (W u - ∑ i, wt n κ x r (F.y r π) δ i u * φ i)
      ((natDegree_sub_le _ _).trans (hM ▸ max_le (c3 u) (data_deg n κ hx f1 _ _ _ u))) fun a => (v a).2 (.inr (1, u))).exists
    let ψ : Rw D U → B[X] := Sum.elim φ fun q => ![(z q.2).1, (z q.2).2] q.1
    have p0 : ∀ u, ψ (.inr (0, u)) = (z u).1 := fun u => rfl
    have p1 : ∀ u, ψ (.inr (1, u)) = (z u).2 := fun u => rfl
    have lo : Low d ψ := fun i => by
      rcases i with i | ⟨j, u⟩
      · exact f1 i
      · fin_cases j
        exacts [(p0 u).symm ▸ z1 u, (p1 u).symm ▸ z2 u]
    have op : ∀ a : T, (fun i => (ψ i).eval a.1) = (v a).2 := fun a => funext fun i => by
      rcases i with i | ⟨j, u⟩
      · exact f3 i a
      · fin_cases j
        · have h1 := congrArg (eval a.1) (z3 u)
          have h2 := (ft a).2 u
          simp only [eval_add, eval_sub, eval_mul, eval_finsetSum, z4, f3] at h1 h2
          exact (by linear_combination h1 + h2 : (z u).1.eval a.1 = (v a).2 (.inr (0, u)))
        · exact (congrArg (eval a.1) (p1 u)).trans (z4 u a)
    refine ⟨(π, fun e => R e - ∑ i, Polynomial.C (Γ g (Pi.single i 1) e) * ψ i, ψ), ⟨hπ, fun e =>
      (natDegree_sub_le _ _).trans (max_le (c1 e) (comb_deg Γ g lo e)), lo, funext fun i => funext (f2 i), fun u => ?_⟩, ?_⟩
    · simp only [p0, p1, z3, eval_sub, sum_sub_distrib, ds]
      exact sub_eq_zero.2 (c4 u)
    · refine Prod.ext ?_ (funext fun a => Prod.ext (funext fun e => ?_) (op a))
      · simp only [view, Pre.mk.injEq, true_and]
        exact ⟨funext fun e => sub_add_cancel _ _, funext fun u => by
          rw [honW, p0, p1, z3]; exact sub_add_cancel _ _⟩
      · have := (ft a).1 e
        simp only [view, eval_sub, comb_eval, op] at this ⊢
        rw [this, add_sub_cancel_right]
theorem tapes_finite [Finite Pad] : (Tapes (H := H) (U := U) n x M d F).Finite := by
  have f : {p : B[X] | p.natDegree ≤ d}.Finite := Set.Finite.of_finite_image (f := fun p (i : Fin (d + 1)) => p.coeff i)
    (Set.toFinite _) fun p hp q hq e => (ext_iff_natDegree_le hp hq).2 fun i hi => congrFun e ⟨i, by omega⟩
  exact (Set.finite_univ.prod ((Set.Finite.pi' fun _ => f).prod (Set.Finite.pi' fun _ => f))).subset
    fun z h => ⟨trivial, h.2.1, h.2.2.1⟩
end outer
end LoggedLedger.ApprovalProof
