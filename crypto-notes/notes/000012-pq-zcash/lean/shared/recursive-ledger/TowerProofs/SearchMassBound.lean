import TowerProofs.QuantumSqueeze
/-! The compressed-oracle mass bound with the constant of search: a program's compressed state is orthogonal to |+> on every cell, so a query moves amplitude at most 2 sqrt(e + 2 n) INTO the event. -/
open Finset Classical Function
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
namespace TowerProofs
open HashProofs.CompressedOracleModel
variable {X Y H : Type} [Fintype X] [Fintype Y] [Nonempty Y] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- a new entry moves a database of fewer than T entries into P with chance at most e + n, out of P with chance at most n -/
def InstEntry (P : (X → Option Y) → Prop) (T : ℕ) (e n : ℝ) : Prop := ∀ D x, D x = none → size D < T → (flips (fun c => P (update D x c)) : ℝ) / Fintype.card Y ≤ if P D then n else e + n
theorem blk4 (U : Option Y → H →+ H) (hU : ∀ c h, ‖U c h‖ ≤ ‖h‖) (p : Option Y → Prop) (φ : Option Y → H) (o : Cop φ none = 0) : ∃ a b, query U φ = a + b ∧ ∑ c with p c, ‖a c‖ ^ 2 ≤ ∑ c with p c, ‖φ c‖ ^ 2 ∧
    ∑ c with p c, ‖b c‖ ^ 2 ≤ (if p none then 8 else 4) * ((flips p : ℝ) / Fintype.card Y) * nsq φ := by
  have B := block_query U hU
  split_ifs with k
  · refine ⟨query U fun c => if p c then φ c else 0, query U fun c => if p c then 0 else φ c, (congrArg _ (funext fun c => by simp only [Pi.add_apply]; split_ifs <;> simp)).trans (B.add _ _),
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _).trans ((B.contr _).trans (le_of_eq ?_)), (B.flip p _ fun c h => if_pos h).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => ?_) (by positivity))⟩
    · rw [sum_filter]; exact sum_congr rfl fun c _ => by by_cases u : p c <;> simp [u]
    · by_cases u : p c <;> simp [u]
  refine ⟨Uop U φ, fun c => -U c (v Y c • m φ) + -(v Y c • m (Uop U (Cop φ))), funext fun c => by simp only [query, Cop, Uop, Pi.add_apply, map_sub]; abel, sum_le_sum fun c _ => pow_le_pow_left₀ (norm_nonneg _) (hU c _) 2, ?_⟩
  have a1 : ‖m φ‖ ^ 2 ≤ nsq φ := by
    rw [show m φ = -φ none from eq_neg_of_add_eq_zero_right (by simpa [Cop, v] using o), norm_neg]; exact single_le_sum (f := fun c => ‖φ c‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
  have a2 := m_sq_le (Uop U (Cop φ)) (univ.erase none) fun c h => by rw [show c = none by simpa using h, Uop, o, map_zero]
  rw [sum_erase_eq_sub (mem_univ _), v_sq, show (2 : ℝ) - v Y none ^ 2 = 1 by simp [v]; norm_num, one_mul] at a2
  replace a2 := a2.trans ((nsq_Uop U hU _).trans_eq (nsq_Cop φ))
  rw [← v_sum_flips, show (univ.filter fun c => ¬ (p c ↔ p none)) = univ.filter p by ext c; simp [k], mul_sum, sum_mul]
  refine sum_le_sum fun c _ => (add_sq_le _ _).trans ?_
  have b := pow_le_pow_left₀ (norm_nonneg _) (hU c (v Y c • m φ)) 2
  simp only [norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at b ⊢
  nlinarith [mul_le_mul_of_nonneg_left a1 (sq_nonneg (v Y c)), mul_le_mul_of_nonneg_left a2 (sq_nonneg (v Y c))]
theorem orth (φ : X → H) (z) : ∀ (q : List (Step X Y H)) x D, D z = none → Cz z (fun D => runC φ q D x) D = 0
  | [], x, D, h => by
    have : (fun c => runC (Y := Y) φ [] (update D z c) x) = fun c => c.elim (runC (Y := Y) φ [] (update D z none) x) fun _ => 0 := funext fun c => by
      cases c; rfl; exact congrFun (if_neg fun e => by simpa using congrFun e z) x
    rw [Cz, this, Cop_bot, h]; rfl
  | s :: q, x, D, h => by
    have a : ∀ D, D z = none → Cz z (fun D => s.A (runC φ q D) x) D = 0 := fun D h => (congrFun (Call_adv [z] s.A (runC φ q) x) D).trans (by
      rw [show (fun x' => Call [z] (fun D => runC φ q D x') D) = 0 from funext fun x' => orth φ z q x' D h, map_zero]; rfl)
    rw [show (fun D => runC φ (s :: q) D x) = Cz x (Uz x (s.U x) (Cz x fun D => s.A (runC φ q D) x)) by funext D; simp only [runC, lift, query, Cz, Uz, update_self, update_idem]; rfl]
    generalize (fun D => s.A (runC φ q D) x) = f at a
    by_cases e : z = x
    · subst e; rw [Cz_Cz, Uz, a D h, map_zero]
    have c : ∀ g : (X → Option Y) → H, (∀ D, D z = none → g D = 0) → ∀ D, D z = none → Cz x g D = 0 := fun g k D h => by
      rw [Cz, show (fun c => g (update D x c)) = fun _ => 0 from funext fun c => k _ (by rwa [update_of_ne e])]; simp [Cop, m]
    rw [Cz_comm e, Cz_Uz e, Cz_comm e]; exact c _ (fun D h => by rw [Uz, c _ a D h, map_zero]) D h
variable {P : (X → Option Y) → Prop} {T : ℕ} {e n : ℝ}
theorem step4 (e0 : 0 ≤ e) (n0 : 0 ≤ n) (h : InstEntry P T e n) (U : X → Option Y → H →+ H) (hU : ∀ x c h, ‖U x c h‖ ≤ ‖h‖) {Ψ : HashProofs.CompressedOracleModel.St X Y H} (o : ∀ D x, Cop (fun c => Ψ (update D x c) x) none = 0)
    (r : mass (fun _ => True) Ψ ≤ 1) (z : ∀ D, T ≤ size D → Ψ D = 0) {a} (a0 : 0 ≤ a) (ih : mass P Ψ ≤ a ^ 2) : mass P (lift (fun _ x => query (U x)) Ψ) ≤ (a + √(4 * (e + 2 * n))) ^ 2 := by
  choose A B k using fun D x => blk4 (U x) (hU x) (fun c => P (update D x c)) _ (o D x)
  rw [show lift (fun _ x => query (U x)) Ψ = lift (fun D x _ => A D x) Ψ + lift (fun D x _ => B D x) Ψ from funext₂ fun D x => by simpa [lift] using congrFun (k (update D x none) x).1 (D x)]
  refine mass_add P _ _ a0 (Real.sqrt_nonneg _) (le_trans ?_ ih) ?_
  · rw [mass_blocks, mass_blocks]; exact sum_le_sum fun x _ => sum_le_sum fun D m => by simp only [lift_update _ Ψ D x (mf.1 m).2]; exact (k D x).2.1
  rw [Real.sq_sqrt (by positivity)]; refine le_trans ?_ (mul_le_of_le_one_right (by positivity) r)
  rw [mass_blocks, mass_blocks, mul_sum]; refine sum_le_sum fun x _ => ?_
  rw [mul_sum]; refine sum_le_sum fun D m => ?_
  have d : D x = none := by simpa using (mf.1 m).2
  have u : update D x none = D := d ▸ update_eq_self x D
  simp only [lift_update _ Ψ D x (mf.1 m).2, filter_true]; refine (k D x).2.2.trans ?_
  by_cases l : size D < T
  · refine mul_le_mul_of_nonneg_right ?_ (nsq_nonneg _)
    have := h D x d l; rw [u]; split_ifs at this ⊢ <;> linarith
  · simp [nsq, show ∀ c, Ψ (update D x c) = 0 from fun c => z _ ((not_lt.1 l).trans (by have := size_erase_le D x c; rwa [u] at this))]
/-- The mass bound, with the constant of search -/
theorem mass_bound_search (hP : ¬ P fun _ => none) (e0 : 0 ≤ e) (n0 : 0 ≤ n) (h : InstEntry P T e n) (φ : X → H) (h0 : ∑ x, ‖φ x‖ ^ 2 ≤ 1) : ∀ q : List (Step X Y H), q.length ≤ T →
    (∀ s ∈ q, ∀ φ, ∑ x, ‖s.A φ x‖ ^ 2 ≤ ∑ x, ‖φ x‖ ^ 2) → (∀ s ∈ q, ∀ x c h, ‖s.U x c h‖ ≤ ‖h‖) → mass P (runC φ q) ≤ (q.length * √(4 * (e + 2 * n))) ^ 2
  | [], _, _, _ => (sum_eq_zero fun D m => by simp [runC, show D ≠ fun _ => none from fun e => hP (e ▸ (mf.1 m).2)]).trans_le (sq_nonneg _)
  | s :: q, l, hA, hU => by
    rw [List.forall_mem_cons] at hA hU
    have r := (HashProofs.CompressedOracleModel.Reach.adv (fun _ φ => s.A φ) (fun _ => hA.1) (reach_runC φ h0 q hA.2 hU.2)).inv
    refine (step4 e0 n0 h (fun x c => (s.U x c).toAddMonoidHom) hU.1 (fun D x => ?_) r.1 (fun D u => r.2 D (l.trans u)) (by positivity)
      ((sum_le_sum fun D _ => hA.1 _).trans (mass_bound_search hP e0 n0 h φ h0 q (Nat.le_of_succ_le l) hA.2 hU.2))).trans_eq (by rw [List.length_cons]; push_cast; ring)
    have := congrFun (Call_adv [x] s.A (runC φ q) x) (update D x none)
    rw [show (fun x' => Call [x] (fun D => runC φ q D x') (update D x none)) = 0 from funext fun x' => orth φ x q x' _ (update_self ..), map_zero] at this
    simpa [Call, Cz] using this
/-- after q queries and u privately SAMPLED entries (fresh cells; a party's classical call counts as a query), q + u <= T, by steps that may read the database: the databases in E have mass at most b -/
def QM (T : ℕ) (E : (X → Option Y) → Prop) (b : ℝ) : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] q u (Ψ : HashProofs.CompressedOracleModel.St X Y H), HashProofs.CompressedOracleModel.Reach q u Ψ → q + u ≤ T → mass E Ψ ≤ b
/-- the same after a PROGRAM of at most T queries (view_eq: its view is that of a random function) -/
def QP (T : ℕ) (E : (X → Option Y) → Prop) (b : ℝ) : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (φ : X → H) (q : List (Step X Y H)), ∑ x, ‖φ x‖ ^ 2 ≤ 1 → q.length ≤ T →
  (∀ s ∈ q, ∀ φ, ∑ x, ‖s.A φ x‖ ^ 2 ≤ ∑ x, ‖φ x‖ ^ 2) → (∀ s ∈ q, ∀ x c h, ‖s.U x c h‖ ≤ ‖h‖) → mass E (runC φ q) ≤ b
/-- e = share of bad coins, n = share of named digests -/
def QB (T : ℕ) (E : (X → Option Y) → Prop) (e n : ℝ) : Prop := QM T E (8 * T ^ 2 * (e + n)) ∧ QP T E (4 * T ^ 2 * (e + 2 * n))
variable {E : (X → Option Y) → Prop}
theorem QM.imp {b} (h : QM T P b) (g : ∀ D, E D → P D) : QM T E b := fun H _ _ _ _ Ψ r l => (mass_mono g Ψ).trans (h H _ _ Ψ r l)
theorem QB.imp (h : QB T P e n) (g : ∀ D, E D → P D) : QB T E e n := ⟨h.1.imp g, fun H _ _ φ q a b c d => (mass_mono g _).trans (h.2 H φ q a b c d)⟩
theorem QM.qp {b} (h : QM T P b) : QP T P b := fun H _ _ φ q a b c d => h H _ _ _ (reach_runC φ a q c d) b
theorem qb (hP : ¬ P fun _ => none) (e0 : 0 ≤ e) (n0 : 0 ≤ n) (h : InstEntry P T e n) : QB T P e n :=
  ⟨fun _ _ _ _ _ _ => instability_bound P hP (by positivity) fun D x a b => (h D x a b).trans (by split_ifs <;> linarith), fun _ _ _ φ q a b c d => (mass_bound_search hP e0 n0 h φ a q b c d).trans (by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_assoc, mul_comm _ 4]; gcongr)⟩
/-- past 2^69 queries the bounds say nothing if e >= 2^-140 -/
theorem qb_one (i : 1 / 2 ^ 140 ≤ e) (n0 : 0 ≤ n) (l : 2 ^ 69 ≤ T) : QB T E e n := by
  have : (2 ^ 69 : ℝ) ≤ T := by exact_mod_cast l
  have := mul_le_mul (pow_le_pow_left₀ (by positivity) this 2) i (by positivity) (by positivity)
  have k : ∀ b, 1 ≤ b → QM T E b := fun b u _ _ _ _ _ Ψ r _ => ((HashProofs.CompressedOracleModel.mass_mono _ Ψ).trans r.inv.1).trans u
  have := mul_nonneg (sq_nonneg (T : ℝ)) n0
  exact ⟨k _ (by linarith), (k _ (by linarith)).qp⟩
theorem Evt.inst2 {σ : Sig X Y} {ok} {f : X → Y → Y} {R Nw L p w w0 v v0} (V : Evt σ R Nw L w w0) (W : σ.Wt p v v0) (e0 : 0 ≤ e) (hf : ∀ x y, σ.dg (x, f x y) = σ.dg (x, y))
    (hB : ∀ D x, #D ≤ T → (#{y | Nw D (x, f x y)} : ℝ) ≤ e * Fintype.card Y) : InstEntry (fun D => R (dbF ∅ ok f D)) T e ((w0 + w * T) * p) := by
  intro D x h s
  have := W.p0
  have z : size (fun x => if ok x then (D x).map (f x) else none) ≤ size D := card_le_card fun a m => by by_cases o : ok a <;> simp_all
  have c : #(dbF ∅ ok f D) ≤ T := by unfold dbF; exact (db_card ∅ _).trans (by rw [card_empty, zero_add]; exact z.trans s.le)
  have l : (#(L (dbF ∅ ok f D) x) : ℝ) ≤ w0 + w * T := by exact_mod_cast (V.card _ x).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ c) _)
  have y := (Sig.hit_card W.hp x (L (dbF ∅ ok f D) x)).trans (show _ ≤ (w0 + w * T) * p * Fintype.card Y by gcongr)
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos), flips]
  simp only [dbF_update h, show update D x none = D from h ▸ update_eq_self x D]
  by_cases o : ok x; swap
  · simp only [if_neg o, not_true, filter_false, card_empty, Nat.cast_zero]; split_ifs <;> positivity
  simp only [if_pos o]; split_ifs with r
  · exact (Fmt.card_mono fun y m => by_contra fun g => m (iff_of_true (V.keep _ (x, f x y) (hf x y ▸ g) r) r)).trans y
  rw [add_mul]; refine le_trans ?_ (add_le_add (hB _ x c) y)
  rw [← Nat.cast_add]
  refine Nat.cast_le.mpr ((card_le_card fun y m => ?_).trans (card_union_le _ _))
  exact mem_union.mpr (or_iff_not_imp_right.mpr fun g => mf.mpr ⟨mem_univ _, (V.into _ (x, f x y) (fun k => g (mf.mpr ⟨mem_univ _, hf x y ▸ k⟩)) (by_contra fun u => (mf.1 m).2 (iff_of_false u r))).resolve_left r⟩)
/-- cells without squeezes apart -/
theorem rb_qb {σ : Sig X Y} {Bad p w w0} (W : σ.Wt p w w0) (e0 : 0 ≤ e) (hB : ∀ B x, (#{y | Bad B (x, y)} : ℝ) ≤ e * Fintype.card Y) : QB T (fun D => σ.Rb Bad (db ∅ D)) e ((w0 + w * T) * p) := by
  have := W.p0; have k := (Evt.rb W Bad).inst2 (T := T) (ok := fun _ => True) (f := fun _ y => y) W e0 (fun _ _ => rfl) fun D x _ => hB (σ.Reach (· ∈ D) (σ.W x)) x
  unfold dbF at k; exact qb (by simpa [db] using Sig.not_rb_empty) e0 (by positivity) (by simpa using k)
#print axioms mass_bound_search
#print axioms rb_qb
end TowerProofs
