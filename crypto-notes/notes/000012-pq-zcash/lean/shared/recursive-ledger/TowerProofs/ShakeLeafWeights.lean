import TowerProofs.ColouredCount
import TowerProofs.PlainOracleStep
/-! The leaf in SHAKE mode at weight 3/4: a step forbids two values to a new step only if their numbers are consecutive. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
namespace TowerProofs.FamilyFormats
open TowerField Rows BlakeCipher BlakeCompression
attribute [-instance] instDecidableEqD
variable (π : Par) (hJ : π.J + 1 ≤ 2 ^ 16)
noncomputable def chg (z : St) (e : St × Cell π) : Finset Rows.D := (sig π).forb ((sig π).cls z) e ∪ if IsStep π z ∧ IsStep π e.1 then {(sig π).dg e} else ∅
theorem chg_card (z e) : #(chg π z e) ≤ 2 ∧ (Fin.ofNat 2 (jj π e.1) = Fin.ofNat 2 (jj π z) → #(chg π z e) ≤ 1) := by
  have a := (wt π).hw ((sig π).cls z) e
  unfold chg; split
  · next s =>
    refine ⟨(card_union_le _ _).trans (add_le_add a (card_singleton _).le), fun c => (card_le_card (union_subset (union_subset ?_ ?_) Subset.rfl)).trans (card_singleton _).le⟩
    · split <;> simp
    · have c : jj π e.1 % 2 = jj π z % 2 := congrArg Fin.val c
      have : off π e.1 (1, jj π z, 0) = none := by have := s.2.2; unfold off; simp only; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [cls_step s.1]; simp [this]
  · rw [union_empty]; exact ⟨by omega, fun _ => a⟩
theorem L1_chg {D z d} (m : d ∈ (sig π).L1 D z) : ∃ e ∈ D, d ∈ chg π z e := by
  rw [Sig.L1, win_own, empty_union] at m; exact (mem_biUnion.mp m).imp fun _ x => ⟨x.1, mem_union_left _ x.2⟩
theorem late_chg {D z c} (f : ∀ e ∈ D, e.1 ≠ z) (l : (two π hJ).Late D z c.1) : ∃ e ∈ D, (sig π).dg (z, c) ∈ chg π z e := by
  have l : sq π z c.1 = .inl z ∨ ∃ e ∈ D, sq π z c.1 = .inl e.1 ∨ sq π z c.1 = sq π e.1 e.2.1 := l
  have sd := fun d => seed_spec π d (j := 0) (by omega)
  unfold sq at l; split_ifs at l with s
  · rcases l with l | ⟨e, m, l | l⟩
    · have := (sd (dig π z (c.1 0))).1; rw [Sum.inl.inj l, s.2] at this; omega
    · refine ⟨e, m, mem_union_left _ (mem_union_right _ ?_)⟩
      rw [show (sig π).cls z = _ from if_pos s.1, ← Sum.inl.inj l]
      simp [off, cl, (sd _).1, s.2, (sd _).2.2.1]
    · split_ifs at l with t
      · exact ⟨e, m, mem_union_right _ (by rw [if_pos ⟨s, t⟩]; exact mem_singleton.mpr ((sd _).2.2.1.symm.trans ((congrArg (d4 · 0) (Sum.inl.inj l)).trans (sd _).2.2.1)))⟩
  · rcases l with l | ⟨e, m, l | l⟩
    · cases l
    · cases l
    · split_ifs at l; exact (f e m (Sum.inr.inj l).symm).elim
/-- forward and backward calls, from any set-up log D0 off the event -/
theorem fine (k : π.kf = false) {Bad : Log St (Cell π) → St × Cell π → Prop} {ε : ℝ} (he : 1 / 2 ^ 256 ≤ ε) (hB : ∀ B x, (#{y | Bad B (x, y)} : ℝ) ≤ ε * Fintype.card (Cell π)) (hw : ∀ B e, Bad B e → Wf π e.1)
    {D0} (h0 : ¬ (sig π).Rb Bad D0) {Q : ℕ} (q0 : #D0 + Q ≤ 2 ^ 130) {α} (A : OP (St ⊕ St) (St × Cell π) α) (hQ : ∀ ω, (A.calls ((ideal π hJ).ans ω)).length ≤ Q) :
    (ideal π hJ).PrC D0 (fun ω => (sig π).Rb Bad ((ideal π hJ).log ω A D0)) ≤ ρ ^ 2 * (Q * ε + 3 / 4 * (#D0 + Q) ^ 2 / 2 ^ 256) := by
  have e0 : (0 : ℝ) ≤ ε := le_trans (by positivity) he
  refine ((two π hJ).hue (fun z => Fin.ofNat 2 (jj π z)) (p := 1 / 2 ^ 256) rho1 e0 (by positivity) (Wf π) (fun q => ?_) (fun D z n f => ?_) (fun D z c j f h => ?_) h0 (by omega) A hQ).trans (le_of_eq (by rw [Fintype.card_fin]; ring))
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
  · convert hue_dens (by positivity) (wt π).hp (fun z => Fin.ofNat 2 (jj π z)) (chg π z) (fun e _ => chg_card π z e) (hB ((sig π).Reach (· ∈ D) ((sig π).W z)) z) fun c m => or_iff_not_imp_right.mpr fun g =>
      ((Sig.flip (n := (z, c)) fun l => g (L1_chg π l)).mp (Or.resolve_right m fun l => g (late_chg π hJ f l))).resolve_left n
  · have s : ¬ Wf π z := j.elim id fun ⟨z', y, j⟩ w => by
      replace j : sq π z' y = .inl z := j
      unfold sq at j; split_ifs at j
      have := w.1.2; rw [← Sum.inl.inj j, (seed_spec π _ (by omega)).1] at this; omega
    exact ((Sig.flip (n := (z, c)) (L1_none π s f)).mp h).resolve_right fun b => s (hw _ _ b)
variable {π} {N : KFm π} {α : Type} {p : N.X → IOP St (Cell0 π) (List K) α} {Φ : N.X → List (Tab (List K)) → α → Prop} {ε : ℝ}
/-- knowK at weight 3/4 -/
theorem KFm.knowK' (k : π.kf = false) (s : ∀ f, (p f).Safe ε (Φ f) []) (he : 1 / 2 ^ 256 ≤ ε) {β : Type} {Q : ℕ} (q0 : Q ≤ 2 ^ 129)
    (A : OP (St ⊕ St) (St × Cell π) β) (hQ : ∀ ω, (A.calls ((ideal π hJ).ans ω)).length ≤ Q) : (ideal π hJ).Pr (fun ω => ¬ N.Know p Φ ((ideal π hJ).log ω A ∅)) ≤ NF.b1 ε (3 / 4) Q := by
  have e0 : (0 : ℝ) ≤ ε := le_trans (by positivity) he
  have := fine π hJ k (Bad := N.fmt.Bad ε (fun f => up (p f)) Φ) he (fun B x => by convert N.fmt.bad_density _ Φ e0 B x) (fun _ _ ⟨_, _, _, c, _⟩ => (N.chain_w c).1) Sig.not_rb_empty (Q := Q) (by rw [card_empty]; omega) A hQ
  rw [Ideal.PrC_empty, card_empty, Nat.cast_zero, zero_add] at this
  refine (Ideal.Pr_mono _ fun ω c => by_contra fun n => c fun f a e => (e.acc hJ (law π hJ (Ideal.log_gr _ ω _ _ fun _ m => (notMem_empty _ m).elim))).imp fun _ k =>
      ⟨k, N.fmt.readout (ver := fun f => up (p f)) (fun _ _ => id) n (up_safe (s f)) k⟩).trans (this.trans ?_)
  have r0 := pow_nonneg (zero_le_one.trans rho1) 2
  unfold NF.b1; gcongr; exact le_add_of_nonneg_right (by positivity)
end TowerProofs.FamilyFormats
/-- The classical bound of one step at round error 2^-132. With weight 3/4 it is below 1/2 at 2^127.63 calls, below 0.813 at 2^128 and below 1 at 2^128.15. With weight 5/6 it is below 1/2 at 2^127.56, below 0.896 at 2^128 and below 1 at 2^128.08. -/
theorem TowerProofs.b1_fine : TowerProofs.BlakeCipher.NF.b1 (1 / 2 ^ 132) (3 / 4) (2 ^ 128) < 0.813 ∧ TowerProofs.BlakeCipher.NF.b1 (1 / 2 ^ 132) (3 / 4) (1.113 * 2 ^ 128) < 1 ∧ TowerProofs.BlakeCipher.NF.b1 (1 / 2 ^ 132) (5 / 6) (2 ^ 128) < 0.896 ∧ TowerProofs.BlakeCipher.NF.b1 (1 / 2 ^ 132) (5 / 6) (1.058 * 2 ^ 128) < 1 ∧
    TowerProofs.BlakeCipher.NF.b1 (1 / 2 ^ 132) (3 / 4) (0.775 * 2 ^ 128) < 1 / 2 ∧ TowerProofs.BlakeCipher.NF.b1 (1 / 2 ^ 132) (5 / 6) (0.738 * 2 ^ 128) < 1 / 2 := by
  simp only [TowerProofs.BlakeCipher.NF.b1, TowerProofs.BlakeCipher.ρ]; norm_num
#print axioms TowerProofs.FamilyFormats.KFm.knowK'
#print axioms TowerProofs.b1_fine
