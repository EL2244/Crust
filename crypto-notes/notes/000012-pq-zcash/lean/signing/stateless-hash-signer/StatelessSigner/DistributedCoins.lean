import StatelessSigner.AbstractForgeryBound
/-! forgery_sum_keys for a forger whose coins follow any finite distribution. -/
set_option linter.unusedSectionVars false
open Finset BigOperators Classical
namespace HashSigs.MarkingChances
open RandomFunctionGame (Ty)
section
variable {C P Tw Msg Val St K Y : Type} [Fintype C] [Fintype P] [Fintype Tw] [Fintype Val] [Fintype K] [Fintype Y]
  (Th : P → Tw → Msg → Val) (emb : Val → Msg)
/-- The differences of chances inside PRF, UD and DSPR. -/
noncomputable def prfS (F : K → Y) (D : C → Y → Prop) : ℝ :=
  pr (fun ω : C × K => D ω.1 (F ω.2)) - pr (fun ω : C × Y => D ω.1 ω.2)
noncomputable def udS (B : Two C P Tw Unit Msg Val St Prop) : ℝ :=
  pr (fun ω : (P × C) × (Tw → Val) => B.b2 ω.1.2 ω.1.1 ((B.b1 ω.1.2).eval
      (orc (fun τ _ => Th ω.1.1 τ (emb (ω.2 τ))) (Th ω.1.1)))) -
   pr (fun ω : (P × C) × (Tw → Val) => B.b2 ω.1.2 ω.1.1 ((B.b1 ω.1.2).eval
      (orc (fun τ _ => ω.2 τ) (Th ω.1.1))))
noncomputable def dsprS (B : Two C P Tw Msg Msg Val St ((Tw × Val) × Prop)) : ℝ :=
  let r := fun ω : P × C => B.b2 ω.2 ω.1 ((B.b1 ω.2).eval (orc (Th ω.1) (Th ω.1)))
  pr (fun ω => SP Th emb ω.1 (r ω).1.1 (r ω).1.2 ↔ (r ω).2) - pr fun ω => SP Th emb ω.1 (r ω).1.1 (r ω).1.2
theorem prfS_hop (F : K → Y) (D : C → Y → Prop) :
    pr (fun ω : C × K => D ω.1 (F ω.2)) ≤ prfS F D + pr (fun ω : C × Y => D ω.1 ω.2) := by
  unfold prfS; linarith
end
namespace Setup
variable {t : Ty} {Tw Γ Sig C : Type} (Z : Setup t Tw Γ Sig C) (u : t.U)
section
variable {D : Type} (G : Z.Play D) [Fintype t.P] [Fintype t.Ad] [Fintype t.Sec] [Fintype t.Val] [Fintype Tw]
  [Inhabited t.Val] [Fintype D] (Y : Skip Z.X)
theorem ud_hopS (q : ℕ) (hq : q < Z.X.w) : Z.hp G Y (q + 1) ≤ Z.hp G Y q + udS Z.Th Z.emb (Z.redUd G Y q) := by
  have := le_refl (Z.hp G Y (q + 1) - Z.hp G Y q)
  nth_rewrite 2 [← Z.mix_real G Y (q + 1) q hq.le (by omega), ← Z.mix_rand G Y q hq] at this
  change _ ≤ udS Z.Th Z.emb (Z.redUd G Y q) at this
  linarith
theorem chain_leS (hw : 0 < Z.X.w) : pr (fun ω : t.P × C3 t D => Z.CE G ω.2.1 ω.1 (Z.tb ω.1 ω.2.2) ω.2.2) ≤
    ∑ q ∈ Ico 1 Z.X.w, udS Z.Th Z.emb (Z.redUd G Y q) + pre Z.Th Z.emb (Z.redPre G Y) := by
  have e : pr (fun ω : t.P × C3 t D => Z.CE G ω.2.1 ω.1 (Z.tb ω.1 ω.2.2) ω.2.2) = Z.hp G Y Z.X.w :=
    pr_congr fun ω => by
      rw [Z.CE_congr G _ _ (Z.hyb_pub (Z.hyb_tb _ _) (Z.hy_hyb Y _ _ _)) fun _ _ => rfl]
  have : ∀ q, 1 ≤ q → q ≤ Z.X.w → Z.hp G Y q ≤ ∑ q ∈ Ico 1 q, udS Z.Th Z.emb (Z.redUd G Y q) + Z.hp G Y 1 := by
    intro q h1 h2
    induction q, h1 using Nat.le_induction with
    | base => simp
    | succ q h ih => rw [sum_Ico_succ_top h]; linarith [Z.ud_hopS G Y q h2, ih (by omega)]
  linarith [this _ hw le_rfl, Z.pre_le G Y hw]
theorem leaf_leS : pr (fun ω : t.P × C3 t D => Z.LEq G ω) ≤
    dsprS Z.Th Z.emb (Z.redDspr G) + 2 * tcr Z.Th Z.domF (Z.redTcrF G) := by
  have a := Z.leaf_count G
  have b := Z.leafNe_le G
  have c := dspr_count (fun ω : t.P × C3 t D => Z.LEq G ω) fun ω =>
    SP Z.Th Z.emb ω.1 ((Z.redDspr G).b2 ω.2 ω.1 ω.2.2).1.1 ((Z.redDspr G).b2 ω.2 ω.1 ω.2.2).1.2
  have d := c.le
  have e : pr (fun ω : t.P × C3 t D => Z.LEq G ω ∧
      SP Z.Th Z.emb ω.1 ((Z.redDspr G).b2 ω.2 ω.1 ω.2.2).1.1 ((Z.redDspr G).b2 ω.2 ω.1 ω.2.2).1.2) ≤ _ :=
    le_trans (pr_mono fun ω h => ⟨h.1, by simpa only [redDspr, if_pos h.1] using h.2⟩) a
  change _ ≤ dsprS Z.Th Z.emb (Z.redDspr G) at d
  linarith
end
variable [Fintype t.U] [Fintype t.Seed] [Fintype t.K] [Fintype t.P] [Fintype t.O] [Fintype t.M]
  [Fintype t.R] [Fintype t.Ad] [Fintype t.Sec] [Fintype t.Val] [Fintype Tw] [Fintype C] [Inhabited t.Val]
  [Inhabited t.R] [Nonempty t.Seed] [Nonempty t.K] (Y : Skip Z.X)
/-- The terms of one key, with signs. -/
noncomputable def termsS : ℝ :=
  prfS Z.B11 (Z.D1 u) + prfS Z.B12 (Z.D2 u) + prfS Z.B9 (Z.D3 u) + itsr Z.G (Z.redItsr u)
    + tcr Z.ThS Z.fits (Z.redHit u) + ∑ q ∈ Ico 1 Z.X.w, udS Z.Th Z.emb (Z.redUd (Z.play u) Y q)
    + pre Z.Th Z.emb (Z.redPre (Z.play u) Y) + dsprS Z.Th Z.emb (Z.redDspr (Z.play u)) + 2 * tcr Z.Th Z.domF (Z.redTcrF (Z.play u))
theorem one_keyS (hw : 0 < Z.X.w) : pr (fun c : Co t C => Z.E1 u c (Z.key c u)) ≤ Z.termsS u Y := by
  have h0 := seed_out u (fun c s => Z.D1 u c (Z.B11 s)) fun c sd s => funext fun _ => Z.E1_update u _ _ _ _
  have h1 := prfS_hop Z.B11 (Z.D1 u)
  have h2 := pr_or (fun ω : Co t C × t.K × t.K × t.P => Z.Hit u ω.1 (Z.mat1 ω.2)) fun ω => Z.E2 u ω.1 (Z.mat1 ω.2)
  have h3 := pr_equiv (⟨fun ω => (ω.1.2.1, ω.1.2.2, ω.2, ω.1.1), fun ω => ((ω.2.2.2, ω.1, ω.2.1), ω.2.2.1),
    fun _ => rfl, fun _ => rfl⟩ : (t.P × Co t C × t.K) × t.K ≃ _) fun ω => Z.E2 u ω.1 (Z.mat1 ω.2)
  have h4 := prfS_hop Z.B12 (Z.D2 u)
  have h5 := pr_or (fun ω : (t.P × Co t C × t.K) × (t.O × t.M → t.R) =>
    Z.Cover u ω.1.2.1 (Z.mat ω.1.1 (Z.B9 ω.1.2.2) ω.2)) fun ω => Z.E3 u ω.1.2.1 (Z.mat ω.1.1 (Z.B9 ω.1.2.2) ω.2)
  have h6 := pr_equiv (⟨fun ω => ((ω.1.1, ω.1.2.1, ω.2), ω.1.2.2), fun ω => ((ω.1.1, ω.1.2.1, ω.2), ω.1.2.2),
    fun _ => rfl, fun _ => rfl⟩ : (t.P × Co t C × (t.O × t.M → t.R)) × t.K ≃ (t.P × Co t C × t.K) × _)
    fun ω => Z.E3 u ω.1.2.1 (Z.mat ω.1.1 (Z.B9 ω.1.2.2) ω.2)
  have h7 := prfS_hop Z.B9 (Z.D3 u)
  have h8 := pr_equiv (⟨fun ω => ((ω.1, ω.2.1), ω.2.2), fun ω => (ω.1.1, ω.1.2, ω.2),
    fun _ => rfl, fun _ => rfl⟩ : t.P × C3 t (Co t C × (t.O × t.M → t.R)) ≃ _) fun ω => Z.D3 u ω.1 ω.2
  have h9 := pr_or (fun ω : t.P × C3 t (Co t C × (t.O × t.M → t.R)) => Z.LEq (Z.play u) ω)
    fun ω => Z.CE (Z.play u) ω.2.1 ω.1 (Z.tb ω.1 ω.2.2) ω.2.2
  have a := h0.trans_le (h1.trans (add_le_add_right h2 _))
  have b := h3.symm.trans_le (h4.trans (add_le_add_right h5 _))
  have d := h6.symm.trans_le (h7.trans (add_le_add_right (h8.symm.trans_le h9) _))
  refine a.trans ?_
  unfold termsS
  linarith [Z.hit_le u, Z.cover_le u, Z.leaf_leS (Z.play u), Z.chain_leS (Z.play u) Y hw]
theorem forgery_bound_simple (hw : 0 < Z.X.w) : pr Z.Win ≤ cr Z.Htop Z.redCr + ∑ u, Z.termsS u Y := by
  refine (pr_mono fun c h => (Z.win_split c h).imp_right fun g =>
    (⟨_, g⟩ : ∃ u, Z.E1 u c (Z.key c u))).trans ((pr_or _ _).trans (add_le_add_right ?_ _))
  exact (pr_exists _).trans (sum_le_sum fun u _ => Z.one_keyS u Y hw)
/-- The forger with its coins fixed. -/
abbrev fix (c : C) : Setup t Tw Γ Sig Unit := { Z with adv := fun _ => Z.adv c, out := fun _ => Z.out c }
variable (μ : C → ℝ)
def mean (f : C → ℝ) : ℝ := ∑ c, μ c * f c
/-- Advantages of the reductions when they draw the forger's coins from μ. -/
noncomputable def termsM : ℝ :=
  |mean μ fun c => prfS Z.B11 ((Z.fix c).D1 u)| + |mean μ fun c => prfS Z.B12 ((Z.fix c).D2 u)|
    + |mean μ fun c => prfS Z.B9 ((Z.fix c).D3 u)| + (mean μ fun c => itsr Z.G ((Z.fix c).redItsr u))
    + (mean μ fun c => tcr Z.ThS Z.fits ((Z.fix c).redHit u))
    + ∑ q ∈ Ico 1 Z.X.w, |mean μ fun c => udS Z.Th Z.emb ((Z.fix c).redUd ((Z.fix c).play u) Y q)|
    + (mean μ fun c => pre Z.Th Z.emb ((Z.fix c).redPre ((Z.fix c).play u) Y))
    + max 0 (mean μ fun c => dsprS Z.Th Z.emb ((Z.fix c).redDspr ((Z.fix c).play u)))
    + 2 * mean μ fun c => tcr Z.Th Z.domF ((Z.fix c).redTcrF ((Z.fix c).play u))
theorem forgery_bound_dist (h0 : ∀ c, 0 ≤ μ c) (hw : 0 < Z.X.w) {Q : ℕ} (hQ : Z.Budget Q) :
    (mean μ fun c => pr (Z.fix c).Win) ≤ (mean μ fun c => cr Z.Htop (Z.fix c).redCr) + ∑ u, Z.termsM u Y μ ∧
      ∀ c, (Z.fix c).Rules Y Q := by
  refine ⟨?_, fun c => ((Z.fix c).forgery_sum_keys Y hw fun _ => hQ c).2⟩
  refine (sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ((Z.fix c).forgery_bound_simple Y hw) (h0 c)).trans ?_
  simp only [mul_add, sum_add_distrib, mul_sum]
  rw [sum_comm]
  refine add_le_add le_rfl (sum_le_sum fun u _ => ?_)
  simp only [termsS, mul_add, sum_add_distrib, mul_sum, mul_left_comm (μ _) 2]
  rw [sum_comm (t := Ico 1 Z.X.w), ← mul_sum]
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (le_abs_self _) (le_abs_self _)) (le_abs_self _)) le_rfl) le_rfl) (sum_le_sum fun _ _ => le_abs_self _))
    le_rfl) (le_max_right _ _)) le_rfl
end Setup
end HashSigs.MarkingChances
