import Vrf.Qrom.Proof.Plant.Finite
/-! # Lucky answers on any domain -/
noncomputable section
namespace Vrf.Qrom
open Classical Common Quantum Quantum.Reset Function
open scoped ENNReal
variable {Ω Z Z' X α β : Type} {V : Z → Type} {V' : Z' → Type} {Y : X → Type}

/-- The bound on tables drawn on l. The program calls points X of a larger table tab g, in which e z holds g z. -/
theorem lucky_on {ν : (z : Z) → PMF (V z)} {lucky o ε} (h0 : 0 ≤ ε) (rare : Rare ν o lucky ε) (tab : Table V → Table Y)
    (e : Z → X) (he : Injective e) (put : ∀ g z v, ∃ y, tab (update g z v) = update (tab g) (e z) y) {m : X → Bool}
    (hm : ∀ z, o z → m (e z)) {p : Prog X Y α} {verify : α → Prog X Y Prop} {j q d h n} (cp : Counted all m j q d h p)
    (cv : ∀ y, Law.Calls m (verify y) n) (l : List Z) :
    mean (drawOn ν l) (fun g => mean (fixed (tab g) p) fun y => mean (fixed (tab g) (logged (verify y))) fun r =>
      ind (∃ z ∈ l, e z ∈ r.2 ∧ lucky g z)) ≤ .ofReal (Core.work (j * q) d (h + n) * ε) := by
  let C (g : Table V) (z : Z) (y : α) := mean (fixed (tab g) (logged (verify y))) fun r => ind (e z ∈ r.2)
  have step (g) : mean (fixed (tab g) p) (fun y => mean (fixed (tab g) (logged (verify y))) fun r =>
      ind (∃ z ∈ l, e z ∈ r.2 ∧ lucky g z)) ≤ ∑ z ∈ l.toFinset, ind (lucky g z) * mean (fixed (tab g) p) (C g z) := by
    simp only [← Common.mean_mul, ← mean_sum, C]
    refine Common.mean_mono _ fun y _ => Common.mean_mono _ fun r _ => ?_
    simp only [← ind_and, and_comm (a := lucky g _), ← List.mem_toFinset]
    exact ind_exists_mem_le _ _
  refine (Common.mean_mono _ fun g _ => step g).trans ?_
  rw [mean_sum, Finset.sum_congr rfl fun z hz => redraw ν (List.mem_toFinset.1 hz) _, ← mean_sum]
  refine Common.mean_le _ fun g _ => ?_
  let w (c : (z : Z) × V z) := ind (c.1 ∈ l.toFinset) * (ν c.1 c.2 * ind (lucky (update g c.1 c.2) c.1))
  have split (G : (z : Z) → V z → ℝ≥0∞) : ∑' c : (z : Z) × V z, w c * G c.1 c.2 =
      ∑ z ∈ l.toFinset, mean (ν z) fun v => ind (lucky (update g z v) z) * G z v := by
    rw [ENNReal.tsum_sigma', tsum_eq_sum (s := l.toFinset) fun z hz => by simp only [w, ind_neg hz, zero_mul, tsum_zero]]
    exact Finset.sum_congr rfl fun z hz => tsum_congr fun v => by simp only [w, ind_pos hz, one_mul, mul_assoc]
  have small (z) (c : ℝ≥0∞) : mean (ν z) (fun v => ind (lucky (update g z v) z) * c) ≤ .ofReal ε * (ind (o z) * c) := by
    rw [mean_mul_const]
    by_cases hz : o z
    · rw [ind_pos hz, one_mul]; exact mul_le_mul_left (rare.2 g z) _
    · simp [fun v => ind_neg fun u => hz (rare.1 (update g z v) z u)]
  obtain ⟨B, hB, same⟩ := cp
  have key := root_counts (j := j) (q := q) (d := d) (h := h) h0 (show 0 ≤ n * ε by positivity) fun lam hl => by
    have := family_form (a := all) (H₀ := fixedHost (tab g)) (H := fun c : (z : Z) × V z => fixedHost (tab (update g c.1 c.2)))
      (w := w) (ε := .ofReal ε) (still_fixedHost _ _) (fun x u => by
        simp only [fixedHost_ne]
        rw [split fun z v => ind (tab (update g z v) x ≠ tab g x)]
        refine (Finset.sum_le_sum fun z _ => (Common.mean_mono _ fun v _ => mul_le_mul_right (ind_mono (p' := x = e z) fun ne => ?_) _).trans
          (small z _)).trans ?_
        · obtain ⟨y, hy⟩ := put g z v
          exact by_contra fun nx => ne (by rw [hy, update_of_ne nx])
        · rw [← Finset.mul_sum, mul_comm]
          refine mul_le_mul_left ?_ _
          by_cases ex : ∃ z, o z ∧ x = e z
          · obtain ⟨z, hz, rfl⟩ := ex
            refine (Finset.sum_le_sum_of_subset (Finset.subset_insert z _)).trans ?_
            rw [Finset.sum_eq_single z (fun y _ ne => by simp [ind_neg fun u => ne (he u).symm]) (by simp)]
            simp [hm z hz, ind_pos hz]
          · exact (Finset.sum_eq_zero fun z _ => by rw [← ind_and, ind_neg fun u => ex ⟨z, u⟩]).le.trans zero_le)
      (hB.2 ()) (φ := fun c y => C g c.1 y.1) (ε' := .ofReal (n * ε)) (fun _ _ => mean_ind_le_one _ _) (fun y => by
        rw [split fun z _ => C g z y.1]
        refine (Finset.sum_le_sum fun z _ => small z _).trans ?_
        rw [← Finset.mul_sum, mul_comm, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
        refine mul_le_mul_left (le_trans ?_ (calls_sum (tab g) m (l.toFinset.map ⟨e, he⟩) (cv y.1))) _
        rw [Finset.sum_map]
        exact Finset.sum_le_sum fun z _ => mul_le_mul_left (ind_mono (hm z)) _) B.start () hl
    rwa [hB.1, ENNReal.ofReal_one, mul_one, mul_one] at this
  refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
  · refine Eq.trans ?_ (split fun z v => (B.tree ()).form (fixedHost (tab (update g z v))) (value (fixedHost (tab (update g z v))))
      (fun y => C g z y.1) B.start ()).symm
    refine Finset.sum_congr rfl fun z _ => congrArg _ (funext fun v => congrArg _ ?_)
    obtain ⟨y, hy⟩ := put g z v
    have : C (update g z v) z = C g z := funext fun a => by simp only [C, hy, seen]
    rw [this, fixed_same same, Common.mean, fixed_mean]
    exact mean_eq_form _ _ _ (hB.2 ()) (fun f s u => law_reads (still_fixedHost _ all) u s) hB.1 ()
  · rw [work_mul h0]; congr 4; ring

theorem map_bind_logged (p : Prog X Y α) (verify : α → Prog X Y Prop) :
    p >>= verify = Prod.fst <$> (p >>= fun y => logged (verify y)) := by
  rw [_root_.map_bind]; simp only [logged_fst]
theorem law_map (E : Env X Y) (f : α → β) (p : Prog X Y α) : E.law (f <$> p) = (E.law p).map f := by
  simp only [Env.law, lawWith_map, PMF.map_bind, PMF.map_comp]; rfl
theorem lucky : Lucky := by
  intro Z α V ν lucky p verify o j q d h n ε h0 rare cp cv sound
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (sq_nonneg _) h0) ?_
  rw [← mean_ind_true, map_bind_logged, law_map, Common.mean_map]
  refine random_le ν _ _ Prod.snd fun l => le_trans (Common.mean_mono _ fun g hg => ?_)
    (lucky_on h0 rare id id injective_id (fun g z v => ⟨v, rfl⟩) (fun _ => id) cp cv l)
  rw [bind_eq, fixed_bind', Common.mean_bind]
  refine Common.mean_mono _ fun y hy => Common.mean_mono _ fun r hr => ?_
  rw [← ind_and]
  refine ind_mono fun u => ?_
  obtain ⟨z, hz, lz⟩ := sound g (drawOn_fits ν l g hg) y hy r hr u.1
  exact ⟨z, u.2 z hz, hz, lz⟩

theorem fixed_fill (g : Table V) (t : Table V') (p : Prog (Z ⊕ Z') (Two V V') α) :
    fixed g (fixSide t p) = fixed (V := Two V V') (fun | .inl z => g z | .inr z => t z) p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask x k ih => cases x <;> exact ih _
theorem beside_law (E : Env Z V) (τ : PMF Ω) (tab : Ω → Table V') (p : Prog (Z ⊕ Z') (Two V V') α) :
    (Core.beside E (Core.table τ tab)).law p = τ.bind fun w => E.law (fixSide (tab w) p) := by
  have one (w s) : (lawWith (Core.beside E (Core.table τ tab)).answer p (s, w)).map Prod.fst =
      (lawWith E.answer (fixSide (tab w) p) s).map Prod.fst := by
    induction p generalizing s with
    | ret a => simp only [lawWith, fixSide, PMF.pure_map]
    | draw p k ih => simp only [lawWith, fixSide, PMF.map_bind, ih]
    | ask x k ih =>
      cases x with
      | inl z => simp only [lawWith, fixSide, Core.beside, PMF.map_bind, PMF.bind_map]; exact congrArg _ (funext fun r => ih r.1 r.2)
      | inr z =>
        have : (Core.beside E (Core.table τ tab)).answer (.inr z) (s, w) = .pure (tab w z, s, w) := PMF.pure_map _ _
        refine Eq.trans (congrArg (PMF.map Prod.fst) ((congrArg (PMF.bind · _) this).trans (PMF.pure_bind _ _))) (ih _ s)
  simp only [Env.law]
  rw [PMF.bind_comm]
  refine (PMF.bind_bind ..).trans (congrArg _ (funext fun s => (PMF.bind_map ..).trans (congrArg _ (funext fun w => one w s))))
theorem luckyBeside : LuckyBeside := by
  intro Ω Z Z' α V V' ν τ tab lucky p verify o j q d h n share ε h0 rare avg mark both cp cv sound
  have w0 : 0 ≤ Core.work (j * q) d (h + n) := sq_nonneg _
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg w0 h0) ?_
  rw [← mean_ind_true, map_bind_logged, law_map, Common.mean_map, beside_law, Common.mean_bind, ENNReal.ofReal_mul w0]
  refine le_trans (Common.mean_mono _ fun w hw => ?_) ((Common.mean_mul ..).le.trans (mul_le_mul_right avg _))
  rw [← ENNReal.ofReal_mul w0]
  refine random_le ν _ _ (fun r => r.2.filterMap Sum.getLeft?) fun l => le_trans (Common.mean_mono _ fun g hg => ?_)
    (lucky_on (rare w).1 (rare w).2 (both · w) .inl Sum.inl_injective (fun g z v => ⟨v, funext fun
      | .inl y => by
        by_cases e : y = z
        · subst e; simp [both]
        · simp [both, e]
      | .inr y => by simp [both]⟩) (fun _ => id) cp cv l)
  rw [fixed_fill, bind_eq, fixed_bind', Common.mean_bind]
  refine Common.mean_mono _ fun y hy => Common.mean_mono _ fun r hr => ?_
  rw [← ind_and]
  refine ind_mono fun u => ?_
  obtain ⟨z, hz, lz⟩ := sound g (drawOn_fits ν l g hg) w hw y hy r hr u.1
  exact ⟨z, u.2 z (List.mem_filterMap.2 ⟨_, hz, rfl⟩), hz, lz⟩
end Vrf.Qrom
