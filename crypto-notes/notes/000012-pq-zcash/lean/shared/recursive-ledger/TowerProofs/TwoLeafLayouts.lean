import TowerProofs.ShakeLeafWeights
/-! Two leaf layouts whose tops hang at different places, in one world: weight 5/6 (even steps, odd steps, the rest). -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
namespace TowerProofs.FamilyFormats
open TowerField Rows BlakeCipher BlakeCompression
attribute [-instance] instDecidableEqD
variable (π : Par) (hJ : π.J + 1 ≤ 2 ^ 16) (C : Finset Rows.D) (h : ℕ)
@[reducible] def Par.alt : Par := ⟨π.kf, π.J, C, h⟩
def col3 (z : St) : Option (Fin 2) := if kind π z = 1 then some (Fin.ofNat 2 (jj π z)) else none
theorem chg2 (z) (e : St × Cell π) : #(chg π z e ∪ chg (π.alt C h) z e) ≤ 2 ∧ (col3 π e.1 = col3 π z → #(chg π z e ∪ chg (π.alt C h) z e) ≤ 1) := by
  have one : ∀ (π : Par) (e : St × Cell π), kind π z ≠ 1 → #(chg π z e) ≤ 1 := fun π e k => by rw [chg, if_neg fun s => k s.1.2, union_empty]; exact (wt π).hw _ e
  by_cases a : kind π e.1 = 1 ∧ kind π z ≠ 1
  · exact ⟨(card_union_le _ _).trans (add_le_add (one π e a.2) (one (π.alt C h) e a.2)), fun c => by rw [col3, col3, if_pos a.1, if_neg a.2] at c; cases c⟩
  have o : off (π.alt C h) e.1 (cl π z) = off π e.1 (cl π z) := if_congr Iff.rfl rfl ((if_neg fun x => a ⟨x.1, by have : kind π z = 2 ∨ kind π z = 3 := x.2; omega⟩).trans (if_neg fun x => a ⟨x.1, by have : kind π z = 2 ∨ kind π z = 3 := x.2; omega⟩).symm)
  have : chg (π.alt C h) z e = chg π z e := congrArg (· ∪ _) (congrArg (_ ∪ ·) (by
    show (sig (π.alt C h)).win e.1 (if Wf π z then .inl (cl π z) else .inr z) = (sig π).win e.1 (if Wf π z then .inl (cl π z) else .inr z)
    split; exacts [congrArg (fun o : Option ℕ => (o.map fun o => d4 e.1 (4 * o)).toFinset) o, rfl]))
  rw [this, union_self]; refine ⟨(chg_card π z e).1, fun c => (Classical.em (kind π z = 1)).elim (fun k => (chg_card π z e).2 ?_) (one π e)⟩
  rw [col3, col3, if_pos k] at c; split at c; exacts [Option.some.inj c, by cases c]
theorem fineCell (k : π.kf = false) {Bad Bad' : Log St (Cell π) → St × Cell π → Prop} {δ : ℝ} (he : 1 / 2 ^ 256 ≤ δ) (hB : ∀ B x, (#{y | Bad B (x, y)} : ℝ) ≤ δ * Fintype.card (Cell π)) (hB' : ∀ B x, (#{y | Bad' B (x, y)} : ℝ) ≤ δ * Fintype.card (Cell π))
    (hw : ∀ B e, Bad B e → Wf π e.1) (hw' : ∀ B e, Bad' B e → Wf π e.1) {D0} (h0 : ¬ ((sig π).Rb Bad D0 ∨ (sig (π.alt C h)).Rb Bad' D0)) {Q : ℕ} (q0 : #D0 + Q ≤ 2 ^ 130) {α} (A : OP (St ⊕ St) (St × Cell π) α) (hQ : ∀ ω, (A.calls ((ideal π hJ).ans ω)).length ≤ Q) :
    (ideal π hJ).PrC D0 (fun ω => (sig π).Rb Bad ((ideal π hJ).log ω A D0) ∨ (sig (π.alt C h)).Rb Bad' ((ideal π hJ).log ω A D0)) ≤ ρ ^ 2 * (Q * (δ + δ) + 5 / 6 * (#D0 + Q) ^ 2 / 2 ^ 256) := by
  have d0 : (0 : ℝ) ≤ δ := le_trans (by positivity) he
  replace he := he.trans (le_add_of_nonneg_right d0); have e0 := add_nonneg d0 d0
  refine ((two π hJ).hue (R := fun D => (sig π).Rb Bad D ∨ (sig (π.alt C h)).Rb Bad' D) (col3 π) (p := 1 / 2 ^ 256) rho1 e0 (by positivity) (Wf π) (fun q => ?_) (fun D z n f => ?_) (fun D z c j f r => ?_) h0 (by omega) A hQ).trans
    (le_of_eq (by rw [Fintype.card_option, Fintype.card_fin]; push_cast; ring))
  · rcases q with z | y
    · exact .inl ⟨(own π z).1, fun _ => rfl⟩
    · refine .inr fun D hD => ?_
      have := (bun π).inv_set (rho_ok π hJ).1 (rho_pow (rho_ok π hJ).1 (Nat.succ_pos _) (rho_ok π hJ).2 (zero_le_one.trans rho1)).2 e0 (Wf π) (k := none) rfl y
        (le_trans (Fmt.card_mono fun x h => h.2 k) ((d4_density true _).trans (mul_le_mul_of_nonneg_right he (by positivity)))) D hD
      have e : (pw π hJ).con D = (bun π).ideal.con D := by ext; rw [Pw.mem_con, Ideal.mem_con]
      rw [e]
      refine le_trans (Nat.cast_le.mpr (card_le_card fun ω m => ?_)) this
      obtain ⟨m, f, w⟩ := mf.mp m
      replace w : Wf π (own π ((ω none)⁻¹ y)).1 := w
      exact mf.mpr ⟨m, f, by rwa [own_wf π w] at w⟩
  · have s := add_le_add (hB ((sig π).Reach (· ∈ D) ((sig π).W z)) z) (hB' ((sig (π.alt C h)).Reach (· ∈ D) ((sig (π.alt C h)).W z)) z)
    rw [← add_mul, ← Nat.cast_add] at s
    convert hue_dens (by positivity) (wt π).hp (col3 π) _ (fun e _ => chg2 π C h z e) (Nw := fun y => Bad ((sig π).Reach (· ∈ D) ((sig π).W z)) (z, y) ∨ Bad' ((sig (π.alt C h)).Reach (· ∈ D) ((sig (π.alt C h)).W z)) (z, y))
      (le_trans (Nat.cast_le.mpr ((card_le_card fun y m => by simp only [mf, mem_univ, true_and, mem_union] at m ⊢; exact m).trans (card_union_le _ _))) s) fun c m => or_iff_not_imp_right.mpr fun g =>
      (Or.resolve_right (a := (sig π).Rb Bad (insert (z, c) D) ∨ (sig (π.alt C h)).Rb Bad' (insert (z, c) D)) m fun l => g (Exists.imp (fun _ x => And.imp_right (mem_union_left _) x) (late_chg π hJ (c := c) f l))).imp (fun r => ((Sig.flip (n := (z, c)) fun l => g ((L1_chg π l).imp fun _ x => ⟨x.1, mem_union_left _ x.2⟩)).mp r).resolve_left fun x => n (.inl x))
        fun r => ((Sig.flip (σ := sig (π.alt C h)) (n := (z, c)) fun l => g ((L1_chg (π.alt C h) l).imp fun _ x => ⟨x.1, mem_union_right _ x.2⟩)).mp r).resolve_left fun x => n (.inr x)
  · have s : ¬ Wf π z := j.elim id fun ⟨z', y, j⟩ w => by
      replace j : sq π z' y = .inl z := j
      unfold sq at j; split_ifs at j
      have := w.1.2; rw [← Sum.inl.inj j, (seed_spec π _ (by omega)).1] at this; omega
    exact r.imp (fun r => ((Sig.flip (n := (z, c)) (L1_none π s f)).mp r).resolve_right fun b => s (hw _ _ b)) fun r => ((Sig.flip (σ := sig (π.alt C h)) (n := (z, c)) (L1_none (π.alt C h) s f)).mp r).resolve_right fun b => s (hw' _ _ b)
variable {π C h} {N : KFm π} {N' : KFm (π.alt C h)} {α α' : Type} {p : N.X → IOP St (Cell0 π) (List K) α} {Φ} {p' : N'.X → IOP St (Cell0 π) (List K) α'} {Φ'} {ε : ℝ}
/-- both layouts decode, given set-up calls D0 of other kinds -/
theorem knowLayouts (k : π.kf = false) (s : ∀ f, (p f).Safe ε (Φ f) []) (s' : ∀ f, (p' f).Safe ε (Φ' f) []) (he : 1 / 2 ^ 256 ≤ ε) {D0 ω0} (g : ω0 ∈ (ideal π hJ).con D0) (o : ∀ e ∈ D0, ¬ Wf π e.1) {Q : ℕ} (q0 : #D0 + Q ≤ 2 ^ 130) {β}
    (A : OP (St ⊕ St) (St × Cell π) β) (hQ : ∀ ω, (A.calls ((ideal π hJ).ans ω)).length ≤ Q) :
    (ideal π hJ).PrC D0 (fun ω => ¬ (N.Know p Φ ((ideal π hJ).log ω A D0) ∧ N'.Know p' Φ' ((ideal π hJ).log ω A D0))) ≤ ρ ^ 2 * (Q * (ε + ε) + 5 / 6 * (#D0 + Q) ^ 2 / 2 ^ 256) := by
  have e0 : (0 : ℝ) ≤ ε := le_trans (by positivity) he
  have nc : ¬ (sig π).Col (· ∈ D0) := fun ⟨e, e', m, m', n, c, _⟩ => have u := Sum.inr.inj ((if_neg (o e m)).symm.trans (c.trans (if_neg (o e' m')))); have g := (Ideal.mem_con _).1 g; n (Prod.ext u ((g e m).symm.trans (u ▸ g e' m')))
  refine (Ideal.PrC_mono _ fun ω m c => by_contra fun n => c ?_).trans (fineCell π hJ C h k (Bad := N.fmt.Bad ε (fun f => up (p f)) Φ) (Bad' := N'.fmt.Bad ε (fun f => up (π := π.alt C h) (p' f)) Φ') he (fun B x => by convert N.fmt.bad_density _ Φ e0 B x)
    (fun B x => by convert N'.fmt.bad_density _ Φ' e0 B x) (fun _ _ ⟨_, _, _, c, _⟩ => (N.chain_w c).1) (fun _ _ ⟨_, _, _, c, _⟩ => (N'.chain_w c).1)
    (fun r => r.elim (·.elim nc fun ⟨e, m, _, _, _, c, _⟩ => o e m (N.chain_w c).1) (·.elim nc fun ⟨e, m, _, _, _, c, _⟩ => o e m (N'.chain_w c).1)) q0 A hQ)
  have l := law π hJ (Ideal.log_gr _ ω A _ ((Ideal.mem_con _).1 m))
  exact ⟨fun f a e => (e.acc hJ l).imp fun _ k => ⟨k, N.fmt.readout (ver := fun f => up (p f)) (fun _ _ => id) (fun x => n (.inl x)) (up_safe (s f)) k⟩,
    fun f a e => (e.acc (π := π.alt C h) hJ l).imp fun _ k => ⟨k, N'.fmt.readout (ver := fun f => up (π := π.alt C h) (p' f)) (fun _ _ => id) (fun x => n (.inr x)) (up_safe (π := π.alt C h) (s' f)) k⟩⟩
/-- The classical bound of this one step is below 1 at 1.022 x 2^128 (about 2^128.03) calls. -/
theorem bits2 : ρ ^ 2 * (1.022 * 2 ^ 128 * (1 / 2 ^ 132 + 1 / 2 ^ 132) + 5 / 6 * (2 ^ 40 + 1.022 * 2 ^ 128) ^ 2 / 2 ^ 256) < (1 : ℝ) := by simp only [BlakeCipher.ρ]; norm_num
#print axioms knowLayouts
end TowerProofs.FamilyFormats
