import TowerProofs.MeasuredCallsBound
/-! The mass bound for programs that also make backward queries. Programs run on tables; cmp is the compressed form of the run on a uniform table. A backward answer is read off the first cell that passes its test. -/
open Finset Classical Function
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
namespace TowerProofs
open HashProofs.CompressedOracleModel
variable {X Y R Z O H : Type} [Fintype X] [Fintype Y] [Nonempty Y] [Fintype R] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
section call
variable {l : List X} {f g : DB X Y → H} {z : X}
omit [Fintype X]
theorem Call_Call (n : l.Nodup) : Call l (Call l f) = f := by
  induction l with
  | nil => rfl
  | cons z l ih => obtain ⟨a, b⟩ := List.nodup_cons.1 n; change Cz z (Call l (Cz z (Call l f))) = f; rw [(Call_notMem l z a 0 _).1, Cz_Cz, ih b]
omit [Nonempty Y] [Fintype R]
theorem Call_lin (B : (R → H) →ₗ[ℝ] H) (Ψ : DB X Y → R → H) : Call l (fun D => B (Ψ D)) = fun D => B fun r => Call l (Ψ · r) D := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    change Cz z (Call l _) = fun D => B fun r => Cz z (Call l (Ψ · r)) D
    rw [ih]; funext D
    rw [show (fun r => Cz z (Call l (Ψ · r)) D) = (fun r => Call l (Ψ · r) D) - v Y (D z) • ∑ c, v Y c • fun r => Call l (Ψ · r) (update D z c) by funext r; simp [Cz, Cop, m]]
    simp [Cz, Cop, m]
theorem Call_sum {ι : Type} (s : Finset ι) (V : H →ₗ[ℝ] H) (Ψ : DB X Y → ι → H) (D) : Call l (fun D => V (∑ i ∈ s, Ψ D i)) D = V (∑ i ∈ s, Call l (Ψ · i) D) := by
  simpa using congrFun (Call_lin (l := l) (V ∘ₗ ∑ i ∈ s, LinearMap.proj i) Ψ) D
theorem Call_split (m : z ∈ l) (n : l.Nodup) : ∃ u, z ∉ u ∧ ∀ f : DB X Y → H, Call l f = Cz z (Call u f) := by
  induction l with
  | nil => cases m
  | cons y l ih =>
    obtain ⟨a, b⟩ := List.nodup_cons.1 n; by_cases e : z = y; exact ⟨l, e ▸ a, fun _ => e ▸ rfl⟩
    obtain ⟨u, c, d⟩ := ih ((List.mem_cons.1 m).resolve_left e) b
    exact ⟨y :: u, fun x => (List.mem_cons.1 x).elim e c, fun f => (congrArg (Cz y) (d f)).trans (Cz_comm (Ne.symm e) _)⟩
theorem Call_van {p : Option Y → Prop} (m : z ∉ l) (h : ∀ D, p (D z) → f D = 0) : ∀ D, p (D z) → Call l f D = 0 := by
  induction l with
  | nil => exact h
  | cons y l ih =>
    intro D a; change Cz y (Call l f) D = 0
    rw [Cz, show (fun c => Call l f (update D y c)) = fun _ => 0 from funext fun c => ih (fun x => m (.tail _ x)) _ (by rwa [update_of_ne fun e => m (List.mem_cons.2 (.inl e))])]; simp [Cop, HashProofs.CompressedOracleModel.m]
end call
noncomputable def Sa (f : DB X Y → H) : DB X Y → H := Call univ.toList f
def n2 {ι : Type} [Fintype ι] (f : ι → H) : ℝ := ∑ i, ‖f i‖ ^ 2
section
variable {ι : Type} [Fintype ι] {f g u : ι → H} {p : ι → Prop}
omit [InnerProductSpace ℝ H]
theorem n20 : 0 ≤ n2 f := by unfold n2; positivity
theorem n2_tri (e : ∀ i, ‖u i‖ ≤ ‖f i‖ + ‖g i‖) : √(n2 u) ≤ √(n2 f) + √(n2 g) := (Real.sqrt_le_sqrt (sum_le_sum fun _ _ => pow_le_pow_left₀ (norm_nonneg _) (e _) 2)).trans (mink univ (‖f ·‖) (‖g ·‖))
theorem n2_le (e : ∀ i, ‖f i‖ ≤ ‖g i‖) : n2 f ≤ n2 g := sum_le_sum fun _ _ => pow_le_pow_left₀ (norm_nonneg _) (e _) 2
theorem n2_rp : n2 (rp p f) ≤ n2 f := n2_le fun i => by unfold rp; split <;> simp
theorem n2_sum {κ : Type} (s : Finset κ) (F : κ → ι → H) : √(n2 fun i => ∑ k ∈ s, F k i) ≤ ∑ k ∈ s, √(n2 (F k)) := by
  induction s using Finset.induction_on with
  | empty => simp [n2]
  | insert k s n ih => simp only [sum_insert n]; exact (n2_tri fun _ => norm_add_le _ _).trans (add_le_add_right ih _)
end
theorem Sa_n (f : DB X Y → H) : n2 (Sa f) = n2 f := Call_norm _ f
theorem Sa_flip (z : X) (p : Option Y → Prop) {f : DB X Y → H} (h : ∀ D, p (D z) → f D = 0) : n2 (rp (fun D => p (D z)) (Sa f)) ≤ 2 * ((flips p : ℝ) / Fintype.card Y) * n2 f := by
  obtain ⟨u, a, b⟩ := Call_split (Y := Y) (H := H) (mem_toList.2 (mem_univ z)) (nodup_toList _)
  rw [Sa, b, n2, n2, ← Call_norm u f, sum_blocks z, sum_blocks z fun D => ‖Call u f D‖ ^ 2, mul_sum]
  refine sum_le_sum fun D _ => le_trans (le_of_eq ?_) (nsq_rp.trans_le (block_cop.flip p _ fun c k => Call_van a h _ (by rwa [update_self])))
  simp only [nsq, rp, Cz, update_self, update_idem]
/-- J D = the first of the m tests (cell z u, set p u) that D passes, else m; their shares add to at most ν -/
def Scan (J : DB X Y → ℕ) (ν : ℝ) : Prop := ∃ (m : ℕ) (z : ℕ → X) (p : ℕ → Option Y → Prop), (∀ D, J D ≤ m) ∧ (∀ D, ∀ u < m, (J D = u → p u (D (z u))) ∧ (u < J D → ¬ p u (D (z u)))) ∧ ∑ u ∈ range m, (flips (p u) : ℝ) / Fintype.card Y ≤ ν
variable {J : DB X Y → ℕ} {ν : ℝ}
theorem Scan.off (s : Scan J ν) (f : DB X Y → H) : √(n2 fun D => Sa (rp (J · ≠ J D) f) D) ≤ 2 * √(2 * ν) * √(n2 f) := by
  obtain ⟨m, z, p, a, b, c⟩ := s
  have c2 : ∑ u ∈ range m, 2 * ((flips (p u) : ℝ) / Fintype.card Y) ≤ 2 * ν := by rw [← mul_sum]; linarith
  have v0 : 0 ≤ 2 * ν := le_trans (by positivity) c2
  have pt : ∀ g : ℕ → DB X Y → H, ∑ u ∈ range m, n2 (rp (J · = u) (g u)) = n2 (rp (J · < m) fun D => g (J D) D) := fun g => by
    simp only [n2]; rw [sum_comm]; refine sum_congr rfl fun D _ => ?_
    simp only [rp, apply_ite (‖·‖ ^ 2 : H → ℝ), norm_zero, zero_pow two_ne_zero, sum_ite_eq, mem_range]
  have sm : ∀ n j (x : H), ∑ i ∈ range n, @ite _ (j = i) (propDecidable _) x 0 = if j < n then x else 0 := fun n j x => by convert sum_ite_eq (range n) j fun _ => x; exact mem_range.symm
  rw [two_mul, add_mul]
  refine (n2_tri (f := rp (J · < m) fun D => Sa (rp (J D < J ·) f) D) (g := fun D => ∑ u ∈ range m, rp (u < J ·) (Sa (rp (J · = u) f)) D) fun D => le_trans (le_of_eq (congrArg _ ?_)) (norm_add_le _ _)).trans (add_le_add ?_ ?_)
  · have e := Call_sum (l := univ.toList) (range (J D + 1)) .id (fun E u => if u = J D then rp (J D < J ·) f E else rp (J · = u) f E) D
    simp only [LinearMap.id_apply, sum_range_succ, if_true] at e
    rw [sum_congr rfl fun u k => show Call _ _ D = Sa (rp (J · = u) f) D by simp only [if_neg (mem_range.1 k).ne]; rfl] at e
    rw [add_comm]; convert e using 2
    · refine congrFun (congrArg _ (funext fun E => ?_)) D
      rw [sum_congr rfl fun u k => if_neg (mem_range.1 k).ne]; simp only [rp, sm]; split_ifs <;> first | omega | simp
    · exact (sum_subset (range_subset_range.2 (a D)) fun u _ k => if_neg (by simpa using k)).symm.trans (sum_congr rfl fun u k => if_pos (mem_range.1 k))
    · by_cases k : J D < m; exact if_pos k
      exact ((if_neg k).trans (Call_sum (ι := Unit) ∅ .id (fun _ _ => (0 : H)) D).symm).trans (congrFun (congrArg _ (funext fun E => (if_neg (by have := a E; omega)).symm)) D)
  · rw [← pt fun u => Sa (rp (u < J ·) f), ← Real.sqrt_mul v0]
    refine Real.sqrt_le_sqrt ((sum_le_sum fun u k => le_trans (n2_le fun D => ?_) ((Sa_flip (z u) (p u) (f := rp (u < J ·) f) fun D x => if_neg fun y => (b D u (mem_range.1 k)).2 y x).trans (mul_le_mul_of_nonneg_left n2_rp (by positivity)))).trans ?_)
    · simp only [rp]; split_ifs with x y <;> first | exact (y ((b D u (mem_range.1 k)).1 x)).elim | simp
    · rw [← sum_mul]; exact mul_le_mul_of_nonneg_right c2 n20
  refine (n2_sum _ _).trans ((sum_le_sum fun u k => ?_).trans ((Real.sum_mul_le_sqrt_mul_sqrt _ (fun u => √(2 * ((flips (p u) : ℝ) / Fintype.card Y))) fun u => √(n2 (rp (J · = u) f))).trans ?_))
  · rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt (le_trans (n2_le fun D => ?_) ((Sa_flip (z u) (¬ p u ·) (f := rp (J · = u) f) fun D x => if_neg fun y => x ((b D u (mem_range.1 k)).1 y)).trans_eq (by rw [show flips (¬ p u ·) = flips (p u) by unfold flips; congr; ext; simp only [not_iff_not]])))
    simp only [rp]; split_ifs with x y <;> first | exact ((b D u (mem_range.1 k)).2 x y).elim | simp
  · simp only [Real.sq_sqrt n20, pt fun _ => f]; rw [sum_congr rfl fun u _ => Real.sq_sqrt (by positivity)]; gcongr; exact n2_rp
/-- the exact step and the look-up step differ by sqrt(32 ν) -/
theorem Scan.step (s : Scan J ν) (V : DB X Y → H →ₗ[ℝ] H) (k : ∀ D E, J D = J E → V D = V E) (c : ∀ D h, ‖V D h‖ ≤ ‖h‖) (f : DB X Y → H) : √(n2 fun D => Sa (fun D => V D (f D)) D - V D (Sa f D)) ≤ 4 * √(2 * ν) * √(n2 f) := by
  have e : ∀ (g : DB X Y → H) D, Sa g D = Sa (rp (J · = J D) g) D + Sa (rp (J · ≠ J D) g) D := fun g D => by
    have := Call_sum (l := univ.toList) univ .id (fun E (b : Bool) => cond b (rp (J · = J D) g E) (rp (J · ≠ J D) g E)) D
    simp only [LinearMap.id_apply, Fintype.sum_bool, cond] at this; refine Eq.trans (congrFun (congrArg _ (funext fun E => ?_)) D) this; by_cases x : J E = J D <;> simp [rp, x]
  refine (n2_tri fun D => ?_).trans ((add_le_add ((s.off fun D => V D (f D)).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (n2_le fun _ => c _ _)) (by positivity))) (s.off f)).trans_eq (by ring))
  have := Call_sum (l := univ.toList) univ (V D) (fun E (_ : Unit) => rp (J · = J D) f E) D
  simp only [univ_unique, sum_singleton] at this
  rw [e, e f, map_add, show Sa (rp (J · = J D) fun D => V D (f D)) D = V D (Sa (rp (J · = J D) f) D) from Eq.trans (congrFun (congrArg _ (funext fun E => by by_cases x : J E = J D <;> simp [rp, x]; rw [k _ _ x])) D) this, add_sub_add_left_eq_sub]
  exact (norm_sub_le _ _).trans (add_le_add_right (c _ _) _)
/-- programs over a pair of oracles, forward and backward; cal = a measured forward call, br = an own measurement -/
inductive Pg2 (R Z O H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  | ret (o : O)
  | ask (back : Bool) (A : (R → H) →ₗ[ℝ] (R → H)) (U : R → Z → H →ₗ[ℝ] H) (k : Pg2 R Z O H)
  | cal (A : (R → H) →ₗ[ℝ] (R → H)) (k : R → Z → Pg2 R Z O H)
  | br (j : ℕ) (M : Fin j → (R → H) →ₗ[ℝ] (R → H)) (k : Fin j → Pg2 R Z O H)
namespace Pg2
/-- contractions; at most q forward queries, b backward queries, c calls on every branch -/
inductive Ok : ℕ → ℕ → ℕ → Pg2 R Z O H → Prop
  | ret {q b c o} : Ok q b c (.ret o)
  | fw {q b c A U k} : (∀ φ, n2 (A φ) ≤ n2 φ) → (∀ r z h, ‖U r z h‖ ≤ ‖h‖) → Ok q b c k → Ok (q + 1) b c (.ask false A U k)
  | bw {q b c A U k} : (∀ φ, n2 (A φ) ≤ n2 φ) → (∀ r z h, ‖U r z h‖ ≤ ‖h‖) → Ok q b c k → Ok q (b + 1) c (.ask true A U k)
  | cal {q b c A k} : (∀ φ, n2 (A φ) ≤ n2 φ) → (∀ r z, Ok q b c (k r z)) → Ok q b (c + 1) (.cal A k)
  | br {q b c j M k} : (∀ φ, ∑ o, n2 (M o φ) ≤ n2 φ) → (∀ o, Ok q b c (k o)) → Ok q b c (.br j M k)
/-- The real run: the chance of an outcome in S against the oracles w false, w true -/
noncomputable def val (w : Bool → R → Z) (S : O → Prop) : Pg2 R Z O H → (R → H) → ℝ
  | .ret o, φ => if S o then n2 φ else 0
  | .ask b A U k, φ => k.val w S fun r => U r (w b r) (A φ r)
  | .cal A k, φ => ∑ r, (k r (w false r)).val w S (rp (· = r) (A φ))
  | .br _ M k, φ => ∑ o, (k o).val w S (M o φ)
variable (a : R → X) (π : R → Option Y → Z) (g : DB X Y → R → Z)
/-- the oracles of the table D: forward from the cell a r, backward g D -/
def orc (D : DB X Y) : Bool → R → Z | false, r => π r (D (a r)) | true, r => g D r
noncomputable def ct (p : R × Y) (Φ : DB X Y → R → H) : DB X Y → R → H := fun D r => if r = p.1 ∧ D (a r) = some p.2 then Φ D r else 0
/-- the runs on all tables at once; a call records its whole cell in the history h -/
noncomputable def sum (F : O → List (X × Y) → (DB X Y → R → H) → ℝ) : Pg2 R Z O H → List (X × Y) → (DB X Y → R → H) → ℝ
  | .ret o, h, Φ => F o h Φ
  | .ask b A U k, h, Φ => k.sum F h fun D r => U r (orc a π g D b r) (A (Φ D) r)
  | .cal A k, h, Φ => ∑ p : R × Y, (k p.1 (π p.1 (some p.2))).sum F ((a p.1, p.2) :: h) (ct a p fun D => A (Φ D))
  | .br _ M k, h, Φ => ∑ o, (k o).sum F h fun D => M o (Φ D)
end Pg2
open Pg2
/-- compress every cell -/
noncomputable def cmp (Φ : DB X Y → R → H) : DB X Y → R → H := fun D r => Sa (Φ · r) D
noncomputable def nr (Ψ : DB X Y → R → H) : ℝ := n2 fun z : R × DB X Y => Ψ z.2 z.1
noncomputable def lf (a : R → X) (V : DB X Y → R → (Option Y → H) → Option Y → H) (Ψ : DB X Y → R → H) : DB X Y → R → H := fun D r => V (update D (a r) none) r (fun c => Ψ (update D (a r) c) r) (D (a r))
variable {a : R → X} {π : R → Option Y → Z} {g : DB X Y → R → Z} {Φ Ψ C : DB X Y → R → H} {P : DB X Y → Prop}
def Tot (Φ : DB X Y → R → H) : Prop := ∀ D x, D x = none → Φ D = 0
section
omit [Nonempty Y]
omit [InnerProductSpace ℝ H] in
theorem nr_eq : nr Ψ = ∑ r, n2 (Ψ · r) ∧ nr Ψ = ∑ D, n2 (Ψ D) := ⟨Fintype.sum_prod_type _, Fintype.sum_prod_type_right _⟩
omit [InnerProductSpace ℝ H] in
theorem nr_blk (a : R → X) : nr Ψ = ∑ z : R × DB X Y with (z.2 (a z.1)).isNone, nsq fun c => Ψ (update z.2 (a z.1) c) z.1 := by
  rw [nr_eq.1, sum_filter, Fintype.sum_prod_type]; exact sum_congr rfl fun r _ => by rw [n2, sum_blocks (a r), sum_filter]; rfl
omit [Fintype R] in
theorem cmp_A (A : (R → H) →ₗ[ℝ] (R → H)) : cmp (fun D => A (Φ D)) = fun D => A (cmp Φ D) := funext₂ fun D r => congrFun (Call_lin (LinearMap.proj (R := ℝ) (φ := fun _ => H) r ∘ₗ A) Φ) D
theorem br2 {j} {M : Fin j → (R → H) →ₗ[ℝ] (R → H)} (k : ∀ φ, ∑ o, n2 (M o φ) ≤ n2 φ) (Ψ : DB X Y → R → H) : ∑ o, nr (fun D => M o (Ψ D)) ≤ nr Ψ := by
  simp only [nr_eq.2]; rw [sum_comm]; exact sum_le_sum fun _ _ => k _
omit [InnerProductSpace ℝ H]
theorem ct_le : ∑ p, nr (ct a p Ψ) ≤ nr Ψ := by
  simp only [nr, n2]; rw [sum_comm]; refine sum_le_sum fun z _ => ?_
  cases d : z.2 (a z.1) with
  | none => simp [ct, d]
  | some y => rw [sum_eq_single (z.1, y) (fun g _ n => by rw [ct, if_neg fun e => n (Prod.ext e.1.symm (Option.some.inj (e.2.symm.trans d)))]; simp) (by simp)]; simp [ct, d]
omit [Fintype R] [Fintype X] [Fintype Y] [NormedAddCommGroup H] in
theorem lf_up {V D r} (d : (D (a r)).isNone) (c) : lf a V Ψ (update D (a r) c) r = V D r (fun c => Ψ (update D (a r) c) r) c := by
  simp only [lf, update_idem, update_self]; rw [← Option.isNone_iff_eq_none.1 d, update_eq_self]
/-- P, or more than t entries -/
def Pt (P : DB X Y → Prop) (t : ℕ) (D : DB X Y) : Prop := P D ∨ t < size D
theorem globBound {V : R → (Option Y → H) → Option Y → H} {G : DB X Y → R → Prop} {E β α : ℝ} {t : ℕ} (b0 : 0 ≤ β) (a0 : 0 ≤ α) (E0 : 0 ≤ E) (v0 : ∀ r φ, nsq (V r φ) ≤ nsq φ) (z : ∀ D r, ¬ (P D ∧ size D ≤ t) → C D r = 0)
    (h : ∀ D r, D (a r) = none → size D ≤ t → One (fun c => P (update D (a r) c)) (fun c => G (update D (a r) c) r) (fun c => Ψ (update D (a r) c) r) (fun c => C (update D (a r) c) r) (V r fun c => Ψ (update D (a r) c) r) E β α) :
    ∃ C' : DB X Y → R → H, (∀ D r, ¬ (G D r ∧ size D ≤ t + 1) → C' D r = 0) ∧ nr C' ≤ nr C + E * nr Ψ ∧ √(nr (rp (Pt P (t + 1)) (lf a (fun _ => V) Ψ) - C')) ≤ √(nr (rp (Pt P t) Ψ - C)) + β * √(nr C) + α * √(nr Ψ) := by
  have k : ∀ D r, D (a r) = none → let φ := fun c => Ψ (update D (a r) c) r; let u := fun c => C (update D (a r) c) r; ∃ u', (∀ c, ¬ (size D ≤ t ∧ G (update D (a r) c) r) → u' c = 0) ∧ nsq u' ≤ nsq u + E * nsq φ ∧
      √(nsq (rp (fun c => Pt P (t + 1) (update D (a r) c)) (V r φ) - u')) ≤ √(nsq (rp (fun c => Pt P t (update D (a r) c)) φ - u)) + β * √(nsq u) + α * √(nsq φ) := fun D r d => by
    intro φ u
    have e : update D (a r) none = D := d ▸ update_eq_self _ D
    by_cases l : size D ≤ t
    · obtain ⟨u', x, y, w⟩ := h D r d l
      refine ⟨u', fun c n => x c fun i => n ⟨l, i⟩, y, le_trans (le_of_eq ?_) (w.trans (add_le_add_left (add_le_add_left (Real.sqrt_le_sqrt (n2_le fun c => ?_)) _) _))⟩
      · congr 4; funext c; have := size_le_erase (update D (a r) c) (a r); rw [update_idem, e] at this; exact propext (or_iff_left (by omega))
      · by_cases p : P (update D (a r) c) <;> simp [rp, Pt, p, u, φ, z]
    have y : ∀ c, t < size (update D (a r) c) := fun c => (not_le.1 l).trans_le (by have := size_erase_le D (a r) c; rwa [e] at this)
    have := nsq_nonneg φ; have := nsq_nonneg u
    refine ⟨0, fun _ _ => rfl, by simp only [nsq, Pi.zero_apply, norm_zero, zero_pow two_ne_zero, sum_const_zero] at *; positivity, le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (Real.sqrt_le_sqrt ?_) (by positivity)) (by positivity)⟩
    rw [sub_zero]; exact rp_le.trans ((v0 _ _).trans_eq (congrArg nsq (funext fun c => by simp [rp, Pt, y c, u, z _ r fun i => (y c).not_ge i.2])))
  choose! u k using k
  refine ⟨lf a (fun D r _ => u D r) Ψ, fun D r n => (k _ r (update_self ..)).1 _ fun i => n ⟨by simpa using i.2, by have := size_le_erase D (a r); omega⟩, ?_, ?_⟩ <;> simp only [nr_blk a]
  · rw [mul_sum, ← sum_add_distrib]; exact sum_le_sum fun y m => by simp only [lf_up (mf.1 m).2]; exact (k _ _ (by simpa using (mf.1 m).2)).2.1
  refine mink3 b0 a0 (fun _ => ⟨nsq_nonneg _, nsq_nonneg _, nsq_nonneg _⟩) fun y m => ?_
  convert (k y.2 y.1 (by simpa using (mf.1 m).2)).2.2 using 5 <;> simp only [rp, Pi.sub_apply, ite_apply, Pi.zero_apply, lf_up (mf.1 m).2, funext_iff, implies_true]
end
theorem nr_cmp : nr (cmp Φ) = nr Φ := by simp only [nr_eq.1]; exact sum_congr rfl fun _ _ => Sa_n _
section
omit [Fintype R]
theorem cmp_U (U : R → Option Y → H →ₗ[ℝ] H) : cmp (fun D r => U r (D (a r)) (Φ D r)) = lf a (fun _ r => query fun c => (U r c).toAddMonoidHom) (cmp Φ) := funext₂ fun D r => by
  have n := nodup_toList (univ : Finset X); have := congrArg (Call univ.toList) (Call_query _ n (a r) (by simp) (U r) (Sa (Φ · r)))
  rw [Call_Call n, Sa, Call_Call n] at this; refine (congrFun this D).symm.trans ?_; simp only [lf, query, Cz, Uz, update_self, update_idem]; rfl
theorem cmp_ct (p) : cmp (ct a p Φ) = lf a (fun _ _ => Cop) (ct a p (lf a (fun _ _ => Cop) (cmp Φ))) := by
  refine Eq.trans (congrArg cmp (funext₂ fun D r => by simp only [ct]; split_ifs <;> rfl)) ((cmp_U (a := a) (Φ := Φ) fun r c => if r = p.1 ∧ c = some p.2 then .id else 0).trans (funext₂ fun D r => ?_))
  simp only [lf, query]; congr 1; funext c; simp only [Uop, ct, lf, update_self, update_idem]; split_ifs <;> rfl
theorem Tot.val (t : Tot Φ) (D x r) : Cop (fun c => cmp Φ (update D x c) r) none = 0 := by
  obtain ⟨u, b, e⟩ := Call_split (Y := Y) (H := H) (mem_toList.2 (mem_univ x)) (nodup_toList _)
  have := congrFun (Cz_Cz x (Call u (Φ · r))) (update D x none)
  rw [← e, Call_van (p := (· = none)) b (fun D k => congrFun (t D x k) r) _ (update_self ..)] at this; simp only [Cz, update_idem, update_self] at this; exact this
end
theorem recomp2 (p : R × Y) : nr (lf a (fun _ _ => Cop) (ct a p Ψ) - ct a p Ψ) ≤ 2 * (1 / Fintype.card Y) * nr (ct a p Ψ) := by
  simp only [nr_blk a]; rw [mul_sum]; refine sum_le_sum fun z i => ?_
  have := m_sq_le (fun c => ct a p Ψ (update z.2 (a z.1) c) z.1) {some p.2} fun c n => if_neg fun e => n (by simpa using e.2)
  rw [sum_singleton, v_some_sq, ← one_div] at this
  simp only [Pi.sub_apply, lf_up (mf.1 i).2, Cop, sub_sub_cancel_left]
  rw [nsq]; simp only [norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← sum_mul, v_sq]; linarith
variable {Bd : DB X Y → X × Y → Prop} {T : ℕ} {e n : ℝ}
/-- each backward answer depends on the table through a scan -/
def Back (g : DB X Y → R → Z) (ν : ℝ) : Prop := ∀ r, ∃ J, Scan J ν ∧ ∀ D E, J D = J E → g D r = g E r
theorem ind2 (e0 : 0 ≤ e) (n0 : 0 ≤ n) (i : InstEntry P T e n) (k : Hyb P Bd T n) (s : Back g ν) {μ α : ℝ} (v0 : 0 ≤ μ) (a0 : 0 ≤ α) (hν : 2 * (n + T / Fintype.card Y) ≤ μ ^ 2) (hα : 4 * (e + 2 * n) ≤ α ^ 2) {q b c} {t : Pg2 R Z O H} (o : t.Ok q b c) :
    ∀ Φ τ (h : List (X × Y)) C, τ + q + c ≤ T → h.length ≤ τ → Tot Φ → (∀ D r, ¬ (BH Bd h D ∧ size D ≤ τ) → C D r = 0) →
    √(t.sum a π g (fun _ _ Φ => nr (rp P (cmp Φ))) h Φ) ≤ √(nr (rp (Pt P τ) (cmp Φ) - C)) + (1 + (q + c) * (2 * μ)) * √(nr C + c * (e + n) * nr Φ) + (q * α + c * (2 * μ) + b * (4 * √(2 * ν))) * √(nr Φ) := by
  have ad : ∀ {A : (R → H) →ₗ[ℝ] (R → H)}, (∀ φ, n2 (A φ) ≤ n2 φ) → ∀ (Ψ C : DB X Y → R → H) P, nr (fun D => A (Ψ D)) ≤ nr Ψ ∧ nr (rp P (cmp fun D => A (Ψ D)) - fun D => A (C D)) ≤ nr (rp P (cmp Ψ) - C) := fun {A} a Ψ C P => by
    simp only [nr_eq.2, cmp_A]; exact ⟨sum_le_sum fun D _ => a _, sum_le_sum fun D _ => le_trans (le_of_eq (by by_cases u : P D <;> simp [rp, u])) (a _)⟩
  have pb : ∀ h D, BH Bd h D → P D := fun _ D ⟨g, _, v⟩ => k.1 D g v.1 v.2
  have T0 : (0 : ℝ) ≤ T / Fintype.card Y := by positivity
  have zr : ∀ {A : (R → H) →ₗ[ℝ] (R → H)} {φ r}, (∀ r, φ r = 0) → A φ r = 0 := fun w => by rw [funext w]; exact congrFun (map_zero _) _
  have p0 : ∀ Ψ : DB X Y → R → H, 0 ≤ nr Ψ := fun _ => n20
  induction o with
  | @ret q b c =>
    intro Φ τ h C _ _ _ _; have := p0 Φ
    refine (n2_tri (f := fun z : R × DB X Y => (rp (Pt P τ) (cmp Φ) - C) z.2 z.1) (g := fun z => C z.2 z.1) fun z => le_trans ?_ (norm_le_norm_sub_add _ _)).trans (le_add_of_le_of_nonneg (add_le_add_right ?_ _) (by positivity))
    · by_cases p : P z.2 <;> simp [rp, Pt, p]
    exact (Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))).trans (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity)))
  | @fw q b c A U t x u _ ih =>
    intro Φ τ h C r j z w; have := p0 Φ
    have z1 : Tot fun D => A (Φ D) := fun D x y => (congrArg A (z D x y)).trans (map_zero _)
    obtain ⟨C', w', b1, b2⟩ := globBound (a := a) (P := P) (t := τ) (Ψ := cmp fun D => A (Φ D)) (C := fun D => A (C D)) (G := fun D _ => BH Bd h D) (E := 0) (β := 2 * μ) (V := fun r => query fun c => (U r (π r c)).toAddMonoidHom) (by positivity) a0 le_rfl
      (fun r => (block_query _ fun _ => u r _).contr) (fun D _ y => zr fun r => w D r fun v => y ⟨pb _ _ v.1, v.2⟩) fun D r d y => by
      exact one_q (p := fun c => P (update D (a r) c)) (b := fun c => BH Bd h (update D (a r) c)) (β := 2 * μ) (z1.val D _ r) (fun _ => pb _ _) (fun c b => zr fun r => w _ r fun v => b v.1) (by positivity) a0 (by linarith [(k.fl (h := h) (by omega) d (by omega)).1]) (fun c => (U r (π r c)).toAddMonoidHom) (fun _ => u r _) (by
        have := i D _ d (by omega); rw [show update D (a r) none = D from d ▸ update_eq_self _ D]; split_ifs at this ⊢ <;> linarith)
    rw [← cmp_U fun r c => U r (π r c), nr_cmp] at b2
    have m1 : nr (fun D r => U r (π r (D (a r))) (A (Φ D) r)) ≤ nr Φ := (n2_le fun _ => u _ _ _).trans (ad x Φ C P).1
    replace b1 : nr C' ≤ nr C := by linarith [(ad x C C P).1]
    refine (ih _ (τ + 1) h C' (by omega) (by omega) (fun D y v => funext fun r => by rw [z D y v, map_zero]; exact map_zero _) w').trans ?_
    have c4 : √(nr fun D => A (C D)) ≤ √(nr C + c * (e + n) * nr Φ) := Real.sqrt_le_sqrt ((ad x C C P).1.trans (le_add_of_nonneg_right (by positivity)))
    refine (add_le_add_three (b2.trans (add_le_add_three (Real.sqrt_le_sqrt (ad x Φ C _).2) (mul_le_mul_of_nonneg_left c4 (by positivity)) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (ad x Φ C P).1) a0)))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add b1 (mul_le_mul_of_nonneg_left m1 (by positivity)))) (by positivity)) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt m1) (by positivity))).trans_eq ?_
    push_cast; ring
  | @bw q b c A U t x u _ ih =>
    intro Φ τ h C r j z w; have := p0 Φ
    have m1 : ∀ Φ : DB X Y → R → H, nr (fun D r => U r (g D r) (A (Φ D) r)) ≤ nr Φ := fun Φ => (n2_le fun _ => u _ _ _).trans (ad x Φ C P).1
    have b0 := mink3 (s := univ) (r := fun _ => 0) (a := fun _ => 0) (c := fun r => n2 fun D => A (Φ D) r) (β := 4 * √(2 * ν)) (α := 0) (by positivity) le_rfl (fun _ => ⟨le_rfl, n20, le_rfl⟩) fun r _ => have ⟨_, s1, s2⟩ := s r
      (s1.step (fun D => U r (g D r)) (fun D E y => by rw [s2 D E y]) (fun _ => u _ _) fun D => A (Φ D) r).trans_eq (by rw [Real.sqrt_zero, zero_add, zero_mul, add_zero])
    rw [sum_const_zero, Real.sqrt_zero, zero_add, zero_mul, add_zero, ← nr_eq.1, ← (nr_eq (Ψ := fun D => A (Φ D))).1] at b0
    refine (ih _ τ h (fun D r => U r (g D r) (A (C D) r)) r j (fun D y v => funext fun r => by rw [z D y v, map_zero]; exact map_zero _) fun D r y => by rw [zr fun r => w D r y, map_zero]).trans ?_
    refine (add_le_add_three ((n2_tri fun y => ?_).trans (add_le_add (Real.sqrt_le_sqrt (ad x Φ C _).2) (b0.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (ad x Φ C P).1) (by positivity)))))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add (m1 C) (mul_le_mul_of_nonneg_left (m1 Φ) (by positivity)))) (by positivity)) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (m1 Φ)) (by positivity))).trans_eq (by push_cast; ring)
    refine le_trans ?_ (add_le_add_left (u y.1 (g y.2 y.1) _) _); simp only [rp, Pi.sub_apply, ite_apply, Pi.zero_apply, map_sub]; split_ifs
    exacts [(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_eq (add_comm _ _), by simp]
  | @cal q b c A t x _ ih =>
    intro Φ τ h C r j z w; have := p0 Φ
    have z1 : Tot fun D => A (Φ D) := fun D x y => (congrArg A (z D x y)).trans (map_zero _)
    obtain ⟨C', w', b1, b2⟩ := globBound (a := a) (P := P) (t := τ) (V := fun _ => Cop) (Ψ := cmp fun D => A (Φ D)) (C := fun D => A (C D)) (G := fun D r => BH Bd h D ∨ BH Bd ((D (a r)).toList.map (a r, ·)) D ∧ ¬ BH Bd h D) (E := e + n) (β := 2 * μ) (by positivity) v0 (by positivity)
      (fun _ => block_cop.contr) (fun D _ y => zr fun r => w D r fun v => y ⟨pb _ _ v.1, v.2⟩) fun D r d y => have f := k.fl (h := h) (by omega) d (by omega)
      one_c (z1.val D _ r) (fun _ => pb _ _) (fun c b => zr fun r => w _ r fun v => b v.1) (by positivity) v0 (by linarith [f.1]) (fun _ b => ⟨pb _ _ b.1, b.2⟩) (by positivity) (by
        have := i D _ d (by omega); rw [show update D (a r) none = D from d ▸ update_eq_self _ D]; split_ifs at this ⊢ with p; exacts [by linarith, ⟨this, by linarith [f.2 p]⟩])
    have ru := cmp_ct (a := a) (Φ := fun D => A (Φ D)); rw [nr_cmp] at b1 b2
    have m0 : nr (lf a (fun _ _ => Cop) (cmp fun D => A (Φ D))) ≤ nr Φ := le_trans (by rw [← nr_cmp (Φ := fun D => A (Φ D))]; simp only [nr_blk a]; exact sum_le_sum fun y m => by simp only [lf_up (mf.1 m).2]; exact (nsq_Cop _).le) (ad x Φ C P).1
    generalize lf a (fun _ _ => Cop) (cmp fun D => A (Φ D)) = S at b2 ru m0
    have m1 := (ct_le (a := a)).trans (ad x Φ C P).1
    refine (mink3 (by positivity) (by positivity) (fun g => ⟨n20, add_nonneg n20 (mul_nonneg (by positivity) n20), n20⟩) fun p _ => ih p.1 _ _ (τ + 1) ((a p.1, p.2) :: h) (ct a p C') (by omega) (by simpa using j)
      (fun D y v => funext fun r => ite_eq_right_iff.2 fun _ => congrFun (z1 D y v) r) fun D x b => ?_).trans ?_
    · refine ite_eq_right_iff.2 fun y => w' D x fun v => b ⟨v.1.elim (fun ⟨u, m, v⟩ => ⟨u, .tail _ m, v⟩) fun ⟨⟨u, m, v⟩, _⟩ => ⟨u, ?_, v⟩, v.2⟩
      rw [y.2, y.1] at m; cases List.mem_singleton.1 m; exact .head _
    have N : 2 * (1 / Fintype.card Y : ℝ) ≤ μ ^ 2 := by
      have : (1 : ℝ) / Fintype.card Y ≤ T / Fintype.card Y := by gcongr; exact_mod_cast (by omega : 1 ≤ T)
      linarith
    have c0 := mink3 (s := univ) (t := fun p => nr (rp (Pt P (τ + 1)) (cmp (ct a p fun D => A (Φ D))) - ct a p C')) (r := fun p => nr (ct a p (rp (Pt P (τ + 1)) S - C'))) (c := fun p => nr (ct a p S)) (a := fun _ => 0) v0 le_rfl (fun _ => ⟨n20, n20, le_rfl⟩) fun p _ => by
      rw [zero_mul, add_zero, ru]; refine (n2_tri fun y => ?_).trans (add_le_add_right (rt v0 n20 (recomp2 p) N) _)
      simp only [rp, ct, Pi.sub_apply, ite_apply, Pi.zero_apply]; split_ifs
      exacts [(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_eq (add_comm _ _), by simp, by simp, by simp]
    rw [zero_mul, add_zero] at c0
    have c4 : √(nr fun D => A (C D)) ≤ √(nr C + (c + 1 : ℕ) * (e + n) * nr Φ) := Real.sqrt_le_sqrt ((ad x C C P).1.trans (le_add_of_nonneg_right (by positivity)))
    have c5 : √(∑ p, (nr (ct a p C') + c * (e + n) * nr (ct a p fun D => A (Φ D)))) ≤ √(nr C + (c + 1 : ℕ) * (e + n) * nr Φ) := Real.sqrt_le_sqrt (by
      rw [sum_add_distrib, ← mul_sum]; push_cast
      linarith [ct_le (a := a) (Ψ := C'), (ad x C C P).1, mul_le_mul_of_nonneg_left m1 (show 0 ≤ c * (e + n) by positivity), mul_le_mul_of_nonneg_left (ad x Φ C P).1 (show 0 ≤ e + n by positivity)])
    refine (add_le_add_three (c0.trans (add_le_add ((Real.sqrt_le_sqrt ct_le).trans (b2.trans (add_le_add_three (Real.sqrt_le_sqrt (ad x Φ C _).2) (mul_le_mul_of_nonneg_left c4 (by positivity)) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (ad x Φ C P).1) v0))))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (ct_le.trans m0)) v0))) (mul_le_mul_of_nonneg_left c5 (by positivity)) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt m1) (by positivity))).trans_eq ?_
    push_cast; ring
  | @br q b c _ M t x _ ih =>
    intro Φ τ h C r j z w; have := p0 Φ
    refine (mink3 (by positivity) (by positivity) (fun g => ⟨n20, add_nonneg n20 (mul_nonneg (by positivity) n20), n20⟩) fun o _ => ih o _ τ h (fun D => M o (C D)) r j (fun D y v => (congrArg (M o) (z D y v)).trans (map_zero _)) fun D _ y => zr fun r => w D r y).trans ?_
    simp only [cmp_A, sum_add_distrib, ← mul_sum]; gcongr; exacts [le_trans (sum_le_sum fun o _ => le_of_eq (congrArg nr (funext fun D => by by_cases u : Pt P τ D <;> simp [rp, u]))) (br2 x _), br2 x _, br2 x _, br2 x _]
/-- φ beside a uniform table -/
noncomputable def ini (φ : R → H) : DB X Y → R → H := fun D => (if ∀ z, (D z).isSome then (√(Fintype.card Y : ℝ))⁻¹ ^ Fintype.card X else 0 : ℝ) • φ
omit [Fintype R] in
theorem cmp_ini (φ : R → H) : cmp (ini φ) = fun D : DB X Y => if D = fun _ => none then φ else 0 := funext₂ fun D r => by
  have n := nodup_toList (univ : Finset X); have := congrArg (Call univ.toList) (Call_empty (Y := Y) _ n (φ r)); rw [Call_Call n] at this
  rw [ite_apply]; refine Eq.trans (congrFun (congrArg _ (funext fun E => by simp [ini, ite_apply])) D) ((congrFun this D).symm.trans (by congr))
theorem nr_ini (φ : R → H) : nr (ini (X := X) (Y := Y) φ) = n2 φ := by
  rw [← nr_cmp, cmp_ini, nr_eq.2, sum_eq_single (fun _ => none) (fun D _ n => by simp [n, n2]) (by simp), if_pos rfl]
omit [Nonempty Y] [Fintype R] in
theorem tot_ini (φ : R → H) : Tot (ini (X := X) (Y := Y) φ) := fun D x d => by rw [ini, if_neg fun k => by simpa [d] using k x, zero_smul]
namespace Pg2
variable {t : Pg2 R Z O H} {F G : O → List (X × Y) → (DB X Y → R → H) → ℝ} {S : O → Prop} {q b c : ℕ}
omit [Nonempty Y]
theorem val_smul {w} (x : ℝ) : ∀ φ, t.val w S (x • φ) = x ^ 2 * t.val w S φ := by
  induction t with
  | ret => intro φ; simp only [val, n2, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← mul_sum, mul_ite, mul_zero]
  | ask _ A U _ ih => intro φ; rw [val, val, ← ih]; exact congrArg _ (funext fun r => by simp)
  | cal A _ ih => intro φ; rw [val, val, mul_sum]; exact sum_congr rfl fun r _ => Eq.trans (congrArg _ (funext fun r => by simp [rp])) (ih _ _ _)
  | br _ M _ ih => intro φ; rw [val, val, mul_sum]; exact sum_congr rfl fun r _ => Eq.trans (congrArg _ (map_smul ..)) (ih _ _)
theorem val_zero {w} : t.val w S 0 = 0 := by simpa using val_smul (t := t) (S := S) (w := w) 0 0
theorem sum_val : ∀ h Φ, Tot Φ → t.sum a π g (fun o _ Φ => if S o then nr Φ else 0) h Φ = ∑ D, t.val (orc a π g D) S (Φ D) := by
  induction t with
  | ret => intro h Φ _; simp only [sum, val]; split; exacts [nr_eq.2, by simp]
  | ask _ A U _ ih => exact fun h Φ z => ih _ _ fun D y v => funext fun r => by rw [z D y v, map_zero]; exact map_zero _
  | br _ M _ ih => intro h Φ z; simp only [sum, val]; rw [sum_comm]; exact sum_congr rfl fun o _ => ih _ _ _ fun D y v => (congrArg (M o) (z D y v)).trans (map_zero _)
  | cal A k ih =>
    intro h Φ z; simp only [sum, val]
    refine (sum_congr rfl fun p _ => ih _ _ _ _ fun D y v => funext fun r => by simp [ct, z D y v]).trans (sum_comm.trans (sum_congr rfl fun D _ => (Fintype.sum_prod_type _).trans (sum_congr rfl fun r _ => ?_)))
    have e : ∀ y, D (a r) ≠ some y → (k r (π r (some y))).val (orc a π g D) S (ct a (r, y) (fun D => A (Φ D)) D) = 0 := fun y n => Eq.trans (congrArg _ (funext fun s => if_neg fun u : s = r ∧ D (a s) = some y => n (u.1 ▸ u.2))) val_zero
    cases d : D (a r) with
    | none => rw [sum_eq_zero fun y _ => e y (by simp [d]), z D _ d, map_zero]; exact (Eq.trans (congrArg _ (funext fun s => ite_self _)) val_zero).symm
    | some y => rw [sum_eq_single y (fun u _ n => e u (by simp [d, n.symm])) (by simp)]; simp only [orc, d]; exact congrArg _ (funext fun s => by by_cases u : s = r <;> simp [ct, rp, u, d])
omit [Fintype X]
theorem sum_add : ∀ h Φ, t.sum a π g (fun o h Φ => F o h Φ + G o h Φ) h Φ = t.sum a π g F h Φ + t.sum a π g G h Φ := by
  induction t with
  | ret => exact fun _ _ => rfl
  | ask _ _ _ _ ih => exact fun _ _ => ih _ _
  | cal _ _ ih | br _ _ _ ih => intro h Φ; simp only [sum, ih, sum_add_distrib]
/-- on every branch the pairs L o have been called -/
def Rd (L : O → R × Z → Prop) : Pg2 R Z O H → List (R × Z) → Prop
  | .ret o, l => ∀ x, L o x → x ∈ l
  | .ask _ _ _ k, l => k.Rd L l
  | .cal _ k, l => ∀ r z, (k r z).Rd L ((r, z) :: l)
  | .br _ _ k, l => ∀ o, (k o).Rd L l
theorem sum_le {L} (m : ∀ o h Φ, (∀ x, L o x → ∃ y, (a x.1, y) ∈ h ∧ π x.1 (some y) = x.2) → F o h Φ ≤ G o h Φ) : ∀ l h Φ, t.Rd L l → (∀ x ∈ l, ∃ y, (a x.1, y) ∈ h ∧ π x.1 (some y) = x.2) → t.sum a π g F h Φ ≤ t.sum a π g G h Φ := by
  induction t with
  | ret => exact fun _ _ _ r u => m _ _ _ fun x v => u x (r x v)
  | ask _ _ _ _ ih => exact fun _ _ _ => ih _ _ _
  | cal _ _ ih => exact fun _ _ _ r u => sum_le_sum fun p _ => ih _ _ _ _ _ (r _ _) (List.forall_mem_cons.2 ⟨⟨_, .head _, rfl⟩, fun x v => (u x v).imp fun _ y => ⟨.tail _ y.1, y.2⟩⟩)
  | br _ _ _ ih => exact fun _ _ _ r u => sum_le_sum fun o _ => ih _ _ _ _ (r o) u
variable [Fintype X] [Nonempty Y]
theorem hist (o : t.Ok q b c) : ∀ h Φ, (∀ D, ∀ x ∈ h, D x.1 ≠ some x.2 → Φ D = 0) → t.sum a π g (fun _ h Φ => nr (rp (fun D => ∃ x ∈ h, D x.1 ≠ some x.2) (cmp Φ))) h Φ ≤ 2 * (h.length + c) / Fintype.card Y * nr Φ := by
  have ad : ∀ {A : (R → H) →ₗ[ℝ] (R → H)}, (∀ φ, n2 (A φ) ≤ n2 φ) → ∀ Ψ : DB X Y → R → H, nr (fun D => A (Ψ D)) ≤ nr Ψ := fun a Ψ => by simp only [nr_eq.2]; exact sum_le_sum fun D _ => a _
  induction o with
  | @ret _ _ c =>
    intro h Φ z; have : 0 ≤ nr Φ := n20; rw [sum]
    induction h with
    | nil => simp only [nr, n2, rp]; simp; positivity
    | cons x h ih =>
      have u : nr (rp (fun D => D x.1 ≠ some x.2) (cmp Φ)) ≤ 2 * (1 / Fintype.card Y) * nr Φ := by
        simp only [nr_eq.1, mul_sum]; refine sum_le_sum fun r _ => le_trans (le_of_eq (congrArg n2 (funext fun D => by simp only [rp]; split <;> rfl))) ((Sa_flip x.1 (· ≠ some x.2) fun D k => congrFun (z D x (.head _) k) r).trans_eq ?_)
        rw [show flips (· ≠ some x.2) = 1 from card_eq_one.2 ⟨x.2, by ext; simp⟩, Nat.cast_one]
      refine le_trans ?_ ((add_le_add u (ih fun D y m => z D y (.tail _ m))).trans_eq (by rw [List.length_cons]; push_cast; ring))
      simp only [nr, n2, ← sum_add_distrib, rp, List.exists_mem_cons_iff]; refine sum_le_sum fun y _ => ?_
      split_ifs with i j k <;> first | exact (i.elim j ‹_›).elim | simp | positivity
  | fw x u _ ih | bw x u _ ih => exact fun h Φ z => (ih _ _ fun D y m v => funext fun r => by rw [z D y m v, map_zero]; exact map_zero _).trans (mul_le_mul_of_nonneg_left ((n2_le fun _ => u _ _ _).trans (ad x Φ)) (by positivity))
  | br x _ ih => exact fun h Φ z => (sum_le_sum fun o _ => ih o _ _ fun D y m v => by rw [z D y m v, map_zero]).trans (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (br2 x _) (by positivity))
  | cal x _ ih =>
    refine fun h Φ z => (sum_le_sum fun p _ => ih _ _ _ _ fun D y m v => funext fun r => ite_eq_right_iff.2 fun k => ?_).trans ?_
    · obtain rfl | m := List.mem_cons.1 m; exacts [(v (k.1 ▸ k.2)).elim, by rw [z D y m v, map_zero]]
    · simp only [List.length_cons, ← mul_sum]; exact (mul_le_mul_of_nonneg_left (ct_le.trans (ad x Φ)) (by positivity)).trans_eq (by push_cast; ring)
end Pg2
/-- E lies in an event with the two premises of mass_bound_calls -/
def QI (T : ℕ) (E : DB X Y → Prop) (e n : ℝ) : Prop := ∃ P Bd, (¬ P fun _ => none) ∧ (∀ D, E D → P D) ∧ InstEntry P T e n ∧ Hyb P Bd T n ∧ 0 ≤ e ∧ 8 * ((T : ℝ) / Fintype.card Y) ≤ n
omit [Nonempty Y] in
theorem QI.imp {E} (h : QI T P e n) (g : ∀ D, E D → P D) : QI T E e n := have ⟨a, b, c, d, f⟩ := h; ⟨a, b, c, fun D x => d D (g D x), f⟩
variable (a π g) in
/-- The extractor's run: outcome in S, and the database measured at the end lies in Gd -/
noncomputable def Pg2.ext (t : Pg2 R Z O H) (S : O → Prop) (Gd : O → DB X Y → Prop) (φ : R → H) : ℝ := t.sum a π g (fun o _ Φ => if S o then nr (rp (Gd o) (cmp Φ)) else 0) [] (ini φ)
/-- real run on a uniform table, forward and backward, against the extractor's run with a database that is off E and holds the called pairs -/
theorem extractor_run_match {q b c E L S} {t : Pg2 R Z O H} {φ} (i : QI (q + c) E e n) (s : Back g ν) (o : t.Ok q b c) (r : t.Rd L []) (u : n2 φ ≤ 1) : (∑ h : X → Y, t.val (orc a π g fun x => some (h x)) S φ) / Fintype.card (X → Y) ≤
    t.ext a π g S (fun o D => ¬ E D ∧ ∀ x, L o x → ∃ y, D (a x.1) = some y ∧ π x.1 (some y) = x.2) φ + ((amp q c e n + b * (4 * √(2 * ν))) ^ 2 + 2 * c / Fintype.card Y) := by
  obtain ⟨P, Bd, p, m, i, k, e0, N⟩ := i
  have n0 : 0 ≤ n := le_trans (by positivity) N
  have x := ind2 (a := a) (π := π) e0 n0 i k s (μ := 3 / 2 * √n) (α := 2 * √(e + 2 * n)) (by positivity) (by positivity) (by rw [mul_pow, Real.sq_sqrt n0]; linarith) (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith) o (ini φ) 0 [] 0
    (by simp) le_rfl (tot_ini φ) fun _ _ _ => rfl
  have z : nr (0 : DB X Y → R → H) = 0 := by simp [nr, n2]
  rw [show rp (Pt P 0) (cmp (ini φ)) - 0 = 0 from funext fun D => by by_cases d : D = fun _ => none <;> simp [cmp_ini, rp, d, Pt, p, size], z, nr_ini, Real.sqrt_zero, zero_add, zero_add] at x
  replace x := (Real.sqrt_le_iff.1 ((x.trans (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_of_le_one_right (by positivity) u)) (by positivity)) (mul_le_of_le_one_right (by positivity) (Real.sqrt_le_one.2 u)))).trans_eq
    (show _ = amp q c e n + b * (4 * √(2 * ν)) by unfold amp; ring))).2
  have y := (hist (a := a) (π := π) (g := g) o [] (ini φ) nofun).trans (mul_le_of_le_one_right (by positivity) ((nr_ini φ).trans_le u))
  rw [List.length_nil, Nat.cast_zero, zero_add] at y
  refine le_trans (le_of_eq ?_) (((sum_val (S := S) [] _ (tot_ini φ)).symm.trans_le (sum_le (fun o h Φ l => ?_) _ _ _ r nofun)).trans ((sum_add _ _).trans_le (add_le_add_right ((sum_add _ _).trans_le (add_le_add x y)) _)))
  · simp only [ini, val_smul]; rw [sum_div]
    refine sum_of_injOn (fun (h : X → Y) z => some (h z)) (fun a _ b _ h => funext fun z => by simpa using congrFun h z) (by simp) (fun D _ hD => ?_) fun h _ => ?_
    · rw [if_neg fun a => hD ⟨fun z => (D z).get (a z), by simp, by simp⟩]; simp
    · simp only [Option.isSome_some, implies_true, ite_true]; rw [← pow_mul, mul_comm (Fintype.card X), pow_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; simp [div_eq_inv_mul]
  split_ifs; swap; exact add_nonneg le_rfl (add_nonneg n20 n20)
  rw [← nr_cmp]; simp only [nr, n2, ← sum_add_distrib, rp]; refine sum_le_sum fun w _ => ?_
  by_cases j : P w.2; rw [if_pos j]; exact le_add_of_nonneg_of_le (by positivity) (le_add_of_nonneg_right (by positivity))
  by_cases v : ∃ x ∈ h, w.2 x.1 ≠ some x.2; rw [if_pos v]; exact le_add_of_nonneg_of_le (by positivity) (le_add_of_nonneg_left (by positivity))
  rw [if_pos ⟨mt (m _) j, fun x f => (l x f).imp fun y f => ⟨by_contra fun d => v ⟨_, f.1, d⟩, f.2⟩⟩]; exact le_add_of_nonneg_right (by positivity)
#print axioms extractor_run_match
end TowerProofs
