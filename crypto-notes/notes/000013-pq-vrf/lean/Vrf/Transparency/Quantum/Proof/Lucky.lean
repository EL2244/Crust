import Vrf.Transparency.Quantum.Proof.Audit
/-! # Rare answers and collisions of a random oracle, from `Select.Tuples` -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Core Vrf.Qrom Vrf.Select Vrf.Vole
open scoped ENNReal
variable {X Y G α : Type} {RG : G → Type} [Fintype Y]
theorem isLeft_eq : (Sum.isLeft : X ⊕ G → Bool) = Sum.elim Qrom.all fun _ => false := funext fun x => by cases x <;> rfl
omit [Fintype Y] in
theorem pr_passes (μ : PMF Y) (E : Env G RG) (p : Prog (X ⊕ G) (Two (fun _ => Y) RG) α) (test : α → Prop) {b : ℝ} (h0 : 0 ≤ b)
    (h : mean (PMF.pure ()) (fun _ => passes (fun _ => μ) E p test) ≤ .ofReal b) :
    (beside (.random fun _ => μ) E).Pr (test <$> p) ≤ b := by
  rw [mean_pure] at h
  exact ENNReal.toReal_le_of_le_ofReal h0 h
theorem rare (μ : PMF Y) {E : Env G RG} {a} (tab : Quantum.Tabled E a) {bad : X → Y → Prop} {ε : ℝ} (h0 : 0 ≤ ε)
    (hb : ∀ x, mean μ (fun v => ind (bad x v)) ≤ .ofReal ε) {p : Prog (X ⊕ G) (Two (fun _ => Y) RG) α} {q d h : ℕ}
    (c : Counted (Sum.elim Qrom.all a) Sum.isLeft 1 q d h p) {test : α → Prop} (pt : α → X)
    (i : ∀ g : X → Y, ∀ y ∈ (E.law (given g p)).support, test y → bad (pt y) (g (pt y))) :
    (beside (.random fun _ => μ) E).Pr (test <$> p) ≤ work q d (h + 1) * ε := by
  refine pr_passes μ E p test (mul_nonneg (sq_nonneg _) h0) ?_
  have := tuples Unit X G Bool α (fun _ => Y) RG (fun _ => μ) (.pure ()) (fun _ => E) a Qrom.all 1
    ⟨fun _ _ => True, fun _ z v => decide (bad z v), fun _ b => if b then .ofReal ε else 1⟩ (fun _ => {y | y 0 = true}) (fun _ => p)
    (fun _ => test) (fun y _ => pt y) q d h ε (fun _ z _ => ⟨rfl, fun b => ?_⟩)
    (fun _ => ⟨tab, by rwa [isLeft_eq] at c, fun g _ y m t => ⟨fun _ _ _ => Subsingleton.elim .., fun _ => trivial, decide_eq_true (i g y m t)⟩⟩) ?_
  · simpa only [pow_one, Nat.cast_one] using this
  · cases b
    · exact PMF.coe_le_one ..
    · refine le_trans (le_of_eq ?_) (hb z)
      rw [← mean_ind_eq, mean_map]; simp
  · rw [mean_pure, Places.density, tsum_eq_single (fun _ => true) fun y n => by
      rw [ind_neg (p := y ∈ _) fun e => n (funext fun i => Subsingleton.elim i 0 ▸ e), mul_zero]]
    simp [ind]
theorem collisions : Collisions := by
  intro A G N RG _ _ E a zero B q d h tab c W
  have N0 : (0 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.card_pos
  let f (x : A × A) : Prog A (fun _ => N) ((A × A) × N × N) := do pure (x, ← call x.1, ← call x.2)
  let p := B >>= fun x => left (R' := RG) (f x)
  have cp : Counted (Sum.elim Qrom.all a) Sum.isLeft 1 q d (h + 2) p := c.bind fun x =>
    ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩
  have sup (g : A → N) : ∀ y ∈ (E.law (given g p)).support, y.2 = (g y.1.1, g y.1.2) := fun y m => by
    rw [law_then E g B (f := f) fun _ => by exact fun _ _ => trivial] at m
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    rfl
  have e : breaks E zero B = (beside (.random fun _ => unif N) E).Pr ((fun r => r.1.1 ≠ r.1.2 ∧ r.2.1 = r.2.2 ∨ r.2.1 = zero) <$> p) := by
    rw [breaks, _root_.map_bind]; rfl
  have one := rare (unif N) tab (bad := fun _ v => v = zero) (ε := 1 / Fintype.card N) (by positivity) (fun _ => by
    rw [mean_ind_eq, unif_apply]; simp [ENNReal.ofReal_inv_of_pos N0]) cp (test := fun r => r.2.1 = zero) (·.1.1)
    fun g y m t => by rw [sup g y m] at t; exact t
  have two : (beside (.random fun _ => unif N) E).Pr ((fun r => r.1.1 ≠ r.1.2 ∧ r.2.1 = r.2.2) <$> p) ≤ W ^ 2 * (1 / Fintype.card N) := by
    refine pr_passes _ E p _ (by positivity) ?_
    have := tuples Unit A G N _ (fun _ => N) RG (fun _ => unif N) (.pure ()) (fun _ => E) a Qrom.all 2
      ⟨fun _ _ => True, fun _ _ v => v, fun _ => unif N⟩ (fun _ => {y | y 0 = y 1}) (fun _ => p)
      (fun _ r => r.1.1 ≠ r.1.2 ∧ r.2.1 = r.2.2) (fun y => ![y.1.1, y.1.2]) q d (h + 2) (1 / Fintype.card N)
      (fun _ z _ => ⟨rfl, fun b => by rw [show (fun v : N => v) = id from rfl, PMF.map_id]⟩)
      (fun _ => ⟨tab, by rwa [isLeft_eq] at cp, fun g _ y m t => ⟨fun i j e => by
        fin_cases i <;> fin_cases j <;> first | rfl | exact absurd e t.1 | exact absurd e.symm t.1, fun _ => trivial,
        by have := t.2; rw [sup g y m] at this; exact this⟩⟩) ?_
    · simpa only [W, Nat.cast_add, Nat.cast_ofNat, add_assoc, show (2 : ℝ) + 1 = 3 by norm_num] using this
    · rw [mean_pure, Places.density, ← (finTwoArrowEquiv N).symm.tsum_eq, ENNReal.tsum_prod']
      simp only [unif_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin, finTwoArrowEquiv_symm_apply, Set.mem_setOf_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, ENNReal.tsum_mul_left]
      have (u : N) : ∑' v : N, ind (u = v) = 1 := by rw [tsum_eq_single u fun v n => ind_neg n.symm, ind_pos rfl]
      simp only [this, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_div, ENNReal.ofReal_inv_of_pos N0,
        ENNReal.ofReal_natCast]
      rw [sq, mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
  have main : breaks E zero B ≤ (W ^ 2 + W) / Fintype.card N := by
    rw [e]
    refine (Env.pr_le_add_of_imp _ p fun _ _ u => u).trans ((add_le_add two one).trans_eq ?_)
    simp only [W, Nat.cast_add, Nat.cast_ofNat, add_assoc, show (2 : ℝ) + 1 = 3 by norm_num]; ring
  refine ⟨main, fun n w => main.trans ?_⟩
  have w0 : 0 ≤ W := sq_nonneg _
  rw [n, Nat.cast_pow, Nat.cast_ofNat]
  calc _ ≤ ((2 ^ 127) ^ 2 + 2 ^ 127 : ℝ) / 2 ^ 256 := by gcongr
    _ ≤ _ := by norm_num
end Vrf.Transparency.Post
