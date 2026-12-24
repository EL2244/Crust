import StatelessSigner.RepeatedParameters
import StatelessSigner.StepWidthLeaves
/-! A setup value: hit_chance_std and win_bound for the collection with parameter ρ and tweak (P, T).
Only H, what calls it, and the adversary read ρ; the first stage draws the seeds and derives the keys itself. -/
set_option linter.unusedSectionVars false
open Finset BigOperators Classical
namespace HashSigs.MarkingChances
open RandomFunctionGame (Ty)
/-- SM-TCR; a challenge answer comes with its further bits, and the collision is judged on cut. -/
noncomputable def tcrW {C P Tw Msg Val St N : Type} [Fintype C] [Fintype P] (Th : P → Tw → Msg → Val)
    (cut : Val → N) (dom : Tw → Msg → Prop) (B : Two C P Tw Msg Msg Val St (Tw × Msg)) : ℝ :=
  pr fun ω : P × C =>
    let o := orc (Th ω.1) (Th ω.1)
    let r := B.b2 ω.2 ω.1 ((B.b1 ω.2).eval o)
    ∃ M, .chal r.1 M ∈ (B.b1 ω.2).qs o ∧ dom r.1 M ∧ dom r.1 r.2 ∧ r.2 ≠ M ∧
      cut (Th ω.1 r.1 r.2) = cut (Th ω.1 r.1 M)
variable {t : Ty} {Tw Γ Sig C Ρ Mk : Type}
/-- H, what calls it, and the adversary, as functions of the setup value. -/
structure WithParam (Z : Setup t Tw Γ Sig C) (Ρ : Type) where
  H : Ρ → t.P → t.Ad → List t.Val → t.Out
  H8 : Ρ → t.P × t.R × t.Out × t.M → t.Out
  vf : Ρ → t.Out → t.M → Sig → Prop
  trc : Ρ → t.Out → t.M → Sig → List (t.Ad × List t.Val)
  last : Ρ → t.Out → t.M → Sig → List t.Val
  descent : ∀ ρ p S m σ, vf ρ (Z.A.tab (H ρ p) S Z.A.top) m σ →
    (Z.sp σ ≠ p ∧ H ρ (Z.sp σ) Z.A.top (last ρ (Z.A.tab (H ρ p) S Z.A.top) m σ) = Z.A.tab (H ρ p) S Z.A.top) ∨
    Z.A.Desc (Z.A.tab (H ρ p) S) S
      (fun T M o => (T, M) ∈ trc ρ (Z.A.tab (H ρ p) S Z.A.top) m σ ∧ H ρ p T M = o)
      (H8 ρ (p, Z.sr σ, Z.A.tab (H ρ p) S Z.A.top, m))
  adv : Ρ → C → Hist t → Qry t
  out : Ρ → C → Hist t → t.U × t.M × Sig
open Setup
variable [Fintype t.U] [Fintype t.Seed] [Fintype t.K] [Fintype t.P] [Fintype t.O] [Fintype t.M]
  [Fintype t.R] [Fintype t.Ad] [Fintype t.Sec] [Fintype t.Val] [Fintype Tw] [Fintype C] [Inhabited t.Val]
  [Inhabited t.P] [Inhabited t.R] [Nonempty t.Seed] [Nonempty t.K] [Nonempty C] [Fintype Ρ] [Nonempty Ρ] [Fintype Mk]
namespace Setup
variable (Z : Setup t Tw Γ Sig C)
/-- The distinguisher that compares P of key u with earlier ones. -/
def Dp (u : t.U) (c : Co t C) (k : t.K × t.K × t.P) : Prop := ∃ v, before v u ∧ (Z.B11 (c.2 v)).2.2 = k.2.2
theorem rep_le : pr (fun c : Co t C => ¬ Function.Injective fun u => (Z.B11 (c.2 u)).2.2) ≤
    ∑ u, prf Z.B11 (Z.Dp u) + crd t.U ^ 2 / 2 / crd t.P := by
  refine le_trans (pr_mono fun c h => (rep_before (S := fun _ => True)
    (fun g => h (Set.injOn_univ.1 g))).imp fun _ g => g.2) ((pr_exists _).trans ?_)
  refine le_trans (sum_le_sum fun u _ => ?_) (sum_add_distrib.trans_le (add_le_add_right sum_before _))
  have h0 := seed_out u (fun c s => Z.Dp u c (Z.B11 s)) fun c sd s => funext fun _ =>
    propext (exists_congr fun v => and_congr_right fun g => by
      simp only [Function.update_of_ne (show v ≠ u by rintro rfl; exact lt_irrefl _ g)])
  refine h0.trans_le ((prf_hop Z.B11 (Z.Dp u)).trans (add_le_add_right ?_ _))
  rw [pr_prod]
  refine expect_le univ_nonempty fun c _ => le_trans (le_of_eq ?_) (pr_before u fun v => (Z.B11 (c.2 v)).2.2)
  rw [← pr_snd (Ω := t.K) (Ω' := t.P), ← pr_snd (Ω := t.K) (Ω' := t.K × t.P)]; rfl
end Setup
namespace WithParam
variable {Z : Setup t Tw Γ Sig C} (L : WithParam Z Ρ)
def run (ρ : Ρ) : Setup t Tw Γ Sig C :=
  { Z with H := L.H ρ, H8 := L.H8 ρ, vf := L.vf ρ, trc := L.trc ρ, last := L.last ρ,
           descent := L.descent ρ, adv := L.adv ρ, out := L.out ρ }
noncomputable def ThS (ρ : Ρ) (τ : t.P × Tw) := (L.run ρ).ThS τ.1 τ.2
def nm (p : t.U → t.P) (τ : t.U × Tw) : t.P × Tw := (p τ.1, τ.2)
theorem nm_inj {p : t.U → t.P} (h : Function.Injective p) : Function.Injective (nm (Tw := Tw) p) :=
  h.prodMap Function.injective_id
def par (Z : Setup t Tw Γ Sig C) (sd : t.U → t.Seed) (u : t.U) : t.P := (Z.B11 (sd u)).2.2
def st (Z : Setup t Tw Γ Sig C) (sd : t.U → t.Seed) (W : t.U × Tw → t.Val) (τ : t.U × Tw) :
    SQ (t.P × Tw) (List t.Val × Γ) (List t.Val × Γ) ⊕ t.Val :=
  .inl (.chal (nm (par Z sd) τ)
    (Z.msg (fun T => W (τ.1, Z.X.tw T)) (Z.B9 (Z.B11 (sd τ.1)).1) (Z.X.adr τ.2 Z.X.zero), Z.X.zero))
noncomputable def ask (Z : Setup t Tw Γ Sig C) (sd : t.U → t.Seed) :=
  fill (st Z sd) (ord fun τ => Z.X.rk (Z.X.adr τ.2 Z.X.zero)) fun _ => default
/-- The first stage draws the seeds, asks all tables bottom up, and stops if two P agree. -/
noncomputable def red : Two (Co t C) Ρ (t.P × Tw) (List t.Val × Γ) (List t.Val × Γ)
    t.Val (t.U × Tw → t.Val) ((t.P × Tw) × List t.Val × Γ) where
  b1 c := if Function.Injective (par Z c.2) then ask Z c.2 else .ret fun _ => default
  b2 c ρ _ := let u := (L.run ρ).tg c; let r := (L.run ρ).hitOut u c ((L.run ρ).key c u)
    ((par Z c.2 u, r.1), r.2)
theorem ask_spec (sd o) :
    (∀ τ, (ask Z sd).eval o τ = (st Z sd ((ask Z sd).eval o) τ).elim o id) ∧
    (ask Z sd).qs o = (ord fun τ : t.U × Tw => Z.X.rk (Z.X.adr τ.2 Z.X.zero)).filterMap
      fun τ => (st Z sd ((ask Z sd).eval o) τ).getLeft? := by
  have := fill_spec (st Z sd) o (fun τ => Z.X.rk (Z.X.adr τ.2 Z.X.zero)) (by
    intro W W' τ h; unfold st
    rw [Z.msg_congr' (W' := fun T => W' (τ.1, Z.X.tw T))]
    intro T' hT; apply h
    simp only [Z.adr_zero (Z.X.kid_not4 _ _ hT)]; exact Z.X.rk_kids _ _ hT)
    _ (ord_nodup _) (ord_sorted _) fun _ => default
  exact ⟨fun τ => this.2.1 τ (ord_mem _ _), this.2.2⟩
theorem red_valid : L.red.Valid (Fintype.card (t.U × Tw)) := fun c o => by
  simp only [red]; split_ifs with h
  · rw [(ask_spec c.2 o).2, ← ord_length fun τ : t.U × Tw => Z.X.rk (Z.X.adr τ.2 Z.X.zero)]
    refine valid_map _ (ord_nodup _) _ (nm (par Z c.2)) (fun i τ x e => ?_) (by simp [st])
    cases e; exact ⟨rfl, fun j _ e => nm_inj h e⟩
  · simp [valid, Prog.qs]
theorem ask_mem (ρ) (c : Co t C) (u τ co) : .chal (par Z c.2 u, τ)
    (Z.msg ((L.run ρ).key c u).W ((L.run ρ).key c u).S (Z.X.adr τ Z.X.zero), Z.X.zero) ∈
    (ask Z c.2).qs (orc (L.ThS ρ) co) := by
  obtain ⟨a, b⟩ := ask_spec (Z := Z) c.2 (orc (L.ThS ρ) co)
  set W := (ask Z c.2).eval (orc (L.ThS ρ) co)
  have e : ∀ T, Z.msg (fun T => (L.run ρ).th (par Z c.2 u) T (Z.msg (fun T => W (u, Z.X.tw T)) ((L.run ρ).key c u).S T))
      ((L.run ρ).key c u).S T = Z.msg (fun T => W (u, Z.X.tw T)) ((L.run ρ).key c u).S T := by
    intro T; apply Z.msg_congr'; intro T' hT
    have := Z.X.kid_not4 _ _ hT
    rw [a]; simp only [st]
    exact (congrArg (fun x => (L.run ρ).th _ x _) (Z.adr_zero this)).symm.trans (if_neg this).symm
  have : ((L.run ρ).key c u).W = _ := (L.run ρ).tb_unique fun T => (congrArg _ (e T)).symm
  rw [b, this, e, List.mem_filterMap]
  exact ⟨(u, τ), ord_mem _ _, rfl⟩
/-- Joint SM-TCR of the swapped collection with parameter ρ. -/
noncomputable def tcrR {N : Type} (cut : t.Val → N) (wf : Tw → List t.Val → Prop) : ℝ :=
  tcrW L.ThS cut (fun τ M => Z.fits τ.2 M ∧ wf τ.2 M.1) L.red
/-- The chance of a repeated P in the real game: N PRF terms and a birthday term. -/
noncomputable def rep (Z : Setup t Tw Γ Sig C) : ℝ := ∑ u, prf Z.B11 (Z.Dp u) + crd t.U ^ 2 / 2 / crd t.P
/-- The hit step. -/
theorem hit_le {N : Type} (cut : t.Val → N) {wf} (hw : ∀ ρ, (L.run ρ).Wf wf) :
    𝔼 ρ, pr (L.run ρ).HitT ≤ L.tcrR cut wf + rep Z := by
  rw [tcrR, tcrW, pr_prod, ← expect_const (univ_nonempty (α := Ρ)) (rep Z), ← expect_add_distrib]
  refine expect_le_expect fun ρ _ => le_trans ?_ (add_le_add_right Z.rep_le _)
  refine le_trans (pr_mono fun c h => ?_) (pr_or _ _)
  refine (Classical.em _).imp_left fun k : Function.Injective (par Z c.2) => ?_
  obtain ⟨a, b, d, e⟩ := (L.run ρ).hitOut_wins _ _ _ _ _ h.2
  simp only [red, if_pos k]
  refine ⟨_, L.ask_mem ρ c _ _ _, ⟨a, ?_⟩, ⟨b, ?_⟩, d, congrArg cut e⟩
  · have := (hw ρ).2 (Z.B11 (c.2 ((L.run ρ).tg c))) (Z.X.adr (L.red.b2 c ρ fun _ => default).1.2 Z.X.zero)
    erw [Z.X.tw_adr] at this; exact this
  · obtain ⟨x, hx⟩ := pick_some (h.2.imp fun _ g => And.intro g.1 g)
    simp only [hitOut, hx]
    exact (hw ρ).1 _ _ _ _ (pick_spec hx).1
variable {Raw N : Type} [Fintype Raw] [Nonempty Raw] (B9r : t.K → t.Sec → Raw) (cut : t.Val → N)
/-- win_bound with a setup value. -/
theorem win_bound (wd : ℕ → Raw → t.Val) (Y : Skip Z.X) (h0 : 0 < Z.X.w) (hf : Flat wd) {wf}
    (hw : ∀ ρ, (L.run ρ).Wf wf) (hB : ∀ k, Z.B9 k = sec (Z.msE wd) (B9r k)) :
    𝔼 ρ, pr (L.run ρ).Win ≤ (𝔼 ρ, cr (L.run ρ).Htop (L.run ρ).redCr) + 3 * (L.tcrR cut wf + rep Z)
      + 𝔼 ρ, ∑ u, (L.run ρ).termsE wd Y B9r u := by
  refine (expect_le_expect fun ρ _ => (L.run ρ).win_main wd Y B9r h0 hf hB).trans ?_
  rw [expect_add_distrib, expect_add_distrib, ← mul_expect]
  linarith [L.hit_le cut hw]

end WithParam
end HashSigs.MarkingChances
