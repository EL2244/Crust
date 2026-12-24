import StatelessSigner.ChainStep
/-! The forgery bound over the abstract signer: Top, the PRF hops, the sum over keys. -/
set_option linter.unusedSectionVars false
open Finset BigOperators Classical
namespace HashSigs.MarkingChances
open RandomFunctionGame (Ty)
theorem prf_hop {C K Y : Type} [Fintype C] [Fintype K] [Fintype Y] (F : K → Y) (D : C → Y → Prop) :
    pr (fun ω : C × K => D ω.1 (F ω.2)) ≤ prf F D + pr (fun ω : C × Y => D ω.1 ω.2) := by
  unfold prf; linarith [le_abs_self (pr (fun ω : C × K => D ω.1 (F ω.2)) - pr (fun ω : C × Y => D ω.1 ω.2))]
namespace Setup
variable {t : Ty} {Tw Γ Sig C : Type} (Z : Setup t Tw Γ Sig C) (u : t.U)
def key (c : Co t C) (u : t.U) : Mat t := Z.mat1 (Z.B11 (c.2 u))
/-- The collision finder: last input of Vf, top input of the key attacked. -/
noncomputable def redCr (c : Co t C) : (t.P × List t.Val) × t.P × List t.Val :=
  let f := Z.out c.1 (Z.hist c)
  let κ := Z.key c f.1
  ((Z.sp f.2.2, Z.last (Z.vk κ) f.2.1 f.2.2), κ.p, Z.msg κ.W κ.S Z.A.top)
def Htop (x : t.P × List t.Val) : t.Out := Z.H x.1 Z.A.top x.2
def E3 (c : Co t C) (κ : Mat t) : Prop := Z.LeafEq u c κ ∨ Z.ChainE u c κ
def E2 (c : Co t C) (κ : Mat t) : Prop := Z.Cover u c κ ∨ Z.E3 u c κ
def E1 (c : Co t C) (κ : Mat t) : Prop := Z.Hit u c κ ∨ Z.E2 u c κ
/-- The three distinguishers. -/
def D1 (c : Co t C) (k : t.K × t.K × t.P) : Prop := Z.E1 u c (Z.mat1 k)
def D2 (c : t.P × Co t C × t.K) (R : t.O × t.M → t.R) : Prop := Z.E2 u c.2.1 (Z.mat c.1 (Z.B9 c.2.2) R)
def D3 (c : t.P × Co t C × (t.O × t.M → t.R)) (S : t.Sec → t.Val) : Prop := Z.E3 u c.2.1 (Z.mat c.1 S c.2.2)
theorem hU_key (c : Co t C) (h : ¬ asked (Z.hist c) (.corrupt u)) : Z.hU u c (Z.key c u) = Z.hist c := by
  apply run_congr
  rintro (v | ⟨v, o, m⟩ | v) hq <;> simp only [ansU] <;> split_ifs with g <;> try rfl
  · subst g; rfl
  · subst g; rfl
  · subst g; exact absurd hq h
theorem win_split (c : Co t C) (h : Z.Win c) :
    ((Z.redCr c).1 ≠ (Z.redCr c).2 ∧ Z.Htop (Z.redCr c).1 = Z.Htop (Z.redCr c).2) ∨
    Z.E1 (Z.out c.1 (Z.hist c)).1 c (Z.key c (Z.out c.1 (Z.hist c)).1) := by
  obtain ⟨h1, h2, h3⟩ := h
  have e := Z.hU_key _ c h2
  unfold mat1 at h1; rw [vk_mat] at h1
  rcases Z.descent _ _ _ _ h1 with ⟨a, b⟩ | d
  · refine Or.inl ⟨fun g => a (congrArg Prod.fst g), ?_⟩
    rw [← Z.vk_mat _ _ (Z.B12 (Z.B11 (c.2 (Z.out c.1 (Z.hist c)).1)).2.1)] at b
    exact b
  · unfold key mat1 at e
    refine Or.inr (Z.split _ c _ _ _ ?_ ?_)
    · unfold fm; rw [e]; exact h3
    · unfold tr dg fm fs; rw [e, vk_mat]; exact d
theorem hU_update (c : C) (sd s κ) : Z.hU u (c, Function.update sd u s) κ = Z.hU u (c, sd) κ := by
  apply run_congr
  rintro (v | ⟨v, o, m⟩ | v) _ <;> simp only [ansU] <;> split_ifs with g <;> try rfl
  all_goals simp only [real, Function.update_of_ne g]
variable [Fintype t.U] [Fintype t.Seed] [Fintype t.K] [Fintype t.P] [Fintype t.O] [Fintype t.M]
  [Fintype t.R] [Fintype t.Ad] [Fintype t.Sec] [Fintype t.Val] [Fintype Tw] [Fintype C] [Inhabited t.Val]
  [Inhabited t.R] [Nonempty t.Seed] [Nonempty t.K] (Y : Skip Z.X)
theorem seed_out (E : Co t C → t.Seed → Prop)
    (hE : ∀ c sd s, E (c, Function.update sd u s) = E (c, sd)) :
    pr (fun c : Co t C => E c (c.2 u)) = pr fun ω : Co t C × t.Seed => E ω.1 ω.2 := by
  rw [← pr_fst (Ω' := t.Seed), ← pr_inj (fun ω : Co t C × t.Seed =>
    ((ω.1.1, Function.update ω.1.2 u ω.2), ω.1.2 u)) (Function.Involutive.injective fun ω => by simp)]
  exact pr_congr fun ω => by simp [hE]
theorem E1_update (c : C) (sd s κ) : Z.E1 u (c, Function.update sd u s) κ = Z.E1 u (c, sd) κ := by
  unfold E1 E2 E3 Hit Cover LeafEq ChainE opened tr fm fs
  rw [hU_update]
/-- The terms of one key. -/
noncomputable def terms : ℝ :=
  prf Z.B11 (Z.D1 u) + prf Z.B12 (Z.D2 u) + prf Z.B9 (Z.D3 u) + itsr Z.G (Z.redItsr u)
    + tcr Z.ThS Z.fits (Z.redHit u) + ∑ q ∈ Ico 1 Z.X.w, ud Z.Th Z.emb (Z.redUd (Z.play u) Y q)
    + pre Z.Th Z.emb (Z.redPre (Z.play u) Y) + dspr Z.Th Z.emb (Z.redDspr (Z.play u)) + 2 * tcr Z.Th Z.domF (Z.redTcrF (Z.play u))
theorem one_key (hw : 0 < Z.X.w) : pr (fun c : Co t C => Z.E1 u c (Z.key c u)) ≤ Z.terms u Y := by
  have h0 := seed_out u (fun c s => Z.D1 u c (Z.B11 s)) fun c sd s => funext fun _ => Z.E1_update u _ _ _ _
  have h1 := prf_hop Z.B11 (Z.D1 u)
  have h2 := pr_or (fun ω : Co t C × t.K × t.K × t.P => Z.Hit u ω.1 (Z.mat1 ω.2)) fun ω => Z.E2 u ω.1 (Z.mat1 ω.2)
  have h3 := pr_equiv (⟨fun ω => (ω.1.2.1, ω.1.2.2, ω.2, ω.1.1), fun ω => ((ω.2.2.2, ω.1, ω.2.1), ω.2.2.1),
    fun _ => rfl, fun _ => rfl⟩ : (t.P × Co t C × t.K) × t.K ≃ _) fun ω => Z.E2 u ω.1 (Z.mat1 ω.2)
  have h4 := prf_hop Z.B12 (Z.D2 u)
  have h5 := pr_or (fun ω : (t.P × Co t C × t.K) × (t.O × t.M → t.R) =>
    Z.Cover u ω.1.2.1 (Z.mat ω.1.1 (Z.B9 ω.1.2.2) ω.2)) fun ω => Z.E3 u ω.1.2.1 (Z.mat ω.1.1 (Z.B9 ω.1.2.2) ω.2)
  have h6 := pr_equiv (⟨fun ω => ((ω.1.1, ω.1.2.1, ω.2), ω.1.2.2), fun ω => ((ω.1.1, ω.1.2.1, ω.2), ω.1.2.2),
    fun _ => rfl, fun _ => rfl⟩ : (t.P × Co t C × (t.O × t.M → t.R)) × t.K ≃ (t.P × Co t C × t.K) × _)
    fun ω => Z.E3 u ω.1.2.1 (Z.mat ω.1.1 (Z.B9 ω.1.2.2) ω.2)
  have h7 := prf_hop Z.B9 (Z.D3 u)
  have h8 := pr_equiv (⟨fun ω => ((ω.1, ω.2.1), ω.2.2), fun ω => (ω.1.1, ω.1.2, ω.2),
    fun _ => rfl, fun _ => rfl⟩ : t.P × C3 t (Co t C × (t.O × t.M → t.R)) ≃ _) fun ω => Z.D3 u ω.1 ω.2
  have h9 := pr_or (fun ω : t.P × C3 t (Co t C × (t.O × t.M → t.R)) => Z.LEq (Z.play u) ω)
    fun ω => Z.CE (Z.play u) ω.2.1 ω.1 (Z.tb ω.1 ω.2.2) ω.2.2
  have a := h0.trans_le (h1.trans (add_le_add_right h2 _))
  have b := h3.symm.trans_le (h4.trans (add_le_add_right h5 _))
  have d := h6.symm.trans_le (h7.trans (add_le_add_right (h8.symm.trans_le h9) _))
  refine a.trans ?_
  unfold terms
  linarith [Z.hit_le u, Z.cover_le u, Z.leaf_le (Z.play u), Z.chain_le (Z.play u) Y hw]
/-- All reductions keep the rules of their games, with these numbers of first-stage queries. -/
def Rules (Q : ℕ) : Prop := ∀ u,
  itsrValid (Z.redItsr u) Q ∧ (Z.redHit u).Valid (Fintype.card Tw) ∧
  (∀ q, (Z.redUd (Z.play u) Y q).Valid (Fintype.card t.Ad)) ∧ (Z.redPre (Z.play u) Y).Valid (Fintype.card t.Ad) ∧
  (Z.redDspr (Z.play u)).Valid (Fintype.card t.Sec) ∧ (Z.redDspr (Z.play u)).Names Z.emb ∧
  (Z.redTcrF (Z.play u)).Valid (Fintype.card t.Sec) ∧
  -- the first stages of UD and PRE are askC: one query for each address not skipped by a search
  ∀ q b S o, ((Z.askC Y q b S).qs o).length ≤
    (univ.filter fun T => ¬ Y.skip (Z.V ((Z.askC Y q b S).eval o)) T).card
/-- The forgery bound over the abstract signer. -/
theorem forgery_sum_keys (hw : 0 < Z.X.w) {Q : ℕ} (hQ : Z.Budget Q) :
    pr Z.Win ≤ cr Z.Htop Z.redCr + ∑ u, Z.terms u Y ∧ Z.Rules Y Q := by
  refine ⟨?_, fun u => ⟨Z.redItsr_valid u hQ, Z.redHit_valid u, Z.redUd_valid (Z.play u) Y, Z.redPre_valid (Z.play u) Y,
    (Z.redDspr_valid (Z.play u)).1, (Z.redDspr_valid (Z.play u)).2, Z.redTcrF_valid (Z.play u), Z.askC_count Y⟩⟩
  refine (pr_mono fun c h => (Z.win_split c h).imp_right fun g =>
    (⟨_, g⟩ : ∃ u, Z.E1 u c (Z.key c u))).trans ((pr_or _ _).trans (add_le_add_right ?_ _))
  exact (pr_exists _).trans (sum_le_sum fun u _ => Z.one_key u Y hw)
end Setup
end HashSigs.MarkingChances
