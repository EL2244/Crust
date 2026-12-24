import TowerProofs.TwoLeafLayouts
import TowerProofs.QuantumSqueeze
/-! One live lane. Two leaf layouts with different cids, no tag: off a collision a step chains to one cid, so the bad coins of the lanes do not add. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
namespace TowerProofs.FamilyFormats
open TowerField Rows BlakeCipher BlakeCompression
attribute [-instance] instDecidableEqD
variable {π : Par} {C : Finset Rows.D} {h : ℕ}
theorem Tx.alt {B fd L z} (t : Tx (π.alt C h) B fd L z) : Tx π B fd L z := by
  induction t with
  | start a b c => exact .start a b c
  | more a b m c _ ih => exact .more a b m c ih
theorem bad_tx {N : KFm π} {α ε v Φ B P e} (b : N.fmt.Bad (α := α) ε v Φ ((sig π).Reach B P) e) : ∃ f L, Tx π B (N.cid f) L e.1 := have ⟨_, f, _, ⟨L, t, _⟩, _⟩ := b; ⟨f, L, t.mono fun _ r => r.mem⟩
variable (π C h) (Bad Bad' : Log St (Cell π) → St × Cell π → Prop)
def R2 (D : Finset (St × Cell π)) : Prop := (sig π).Rb Bad D ∨ (sig (π.alt C h)).Rb Bad' D
/-- what a new entry adds by its own coin -/
def N2 (B : Log St (Cell π)) (n : St × Cell π) : Prop := ¬ (sig π).Col B ∧ (Bad ((sig π).Reach B ((sig π).W n.1)) n ∨ Bad' ((sig (π.alt C h)).Reach B ((sig (π.alt C h)).W n.1)) n)
theorem evtAlt : Evt (sig π) (R2 π C h Bad Bad') (fun D => N2 π C h Bad Bad' (· ∈ D)) (fun D x => (sig π).L1 D x ∪ (sig (π.alt C h)).L1 D x) 2 0 where
  card D x := (card_union_le _ _).trans ((add_le_add (Sig.L1_card (wt π).hw (wt π).h0 D x) (Sig.L1_card (wt (π.alt C h)).hw (wt (π.alt C h)).h0 D x)).trans (by omega))
  into D n g r := or_iff_not_imp_left.2 fun u => ⟨fun c => u (.inl (.inl c)), r.imp (fun r => ((Sig.flip fun l => g (mem_union_left _ l)).1 r).resolve_left fun x => u (.inl x))
    fun r => ((Sig.flip (σ := sig (π.alt C h)) fun l => g (mem_union_right _ l)).1 r).resolve_left fun x => u (.inr x)⟩
  keep D n g r := r.imp (fun r => (Sig.flip fun l => g (mem_union_left _ l)).2 (.inl r)) fun r => (Sig.flip (σ := sig (π.alt C h)) fun l => g (mem_union_right _ l)).2 (.inl r)
variable {C h Bad Bad'} (hJ : π.J + 1 ≤ 2 ^ 16)
theorem fineCount (k : π.kf = false) {δ : ℝ} (he : 1 / 2 ^ 256 ≤ δ) (hB : ∀ B x, (#{y | N2 π C h Bad Bad' B (x, y)} : ℝ) ≤ δ * Fintype.card (Cell π))
    (hw : ∀ B e, Bad B e → Wf π e.1) (hw' : ∀ B e, Bad' B e → Wf π e.1) {D0} (h0 : ¬ R2 π C h Bad Bad' D0) {Q : ℕ} (q0 : #D0 + Q ≤ 2 ^ 130) {α} (A : OP (St ⊕ St) (St × Cell π) α) (hQ : ∀ ω, (A.calls ((ideal π hJ).ans ω)).length ≤ Q) :
    (ideal π hJ).PrC D0 (fun ω => R2 π C h Bad Bad' ((ideal π hJ).log ω A D0)) ≤ ρ ^ 2 * (Q * δ + 5 / 6 * (#D0 + Q) ^ 2 / 2 ^ 256) := by
  have e0 : (0 : ℝ) ≤ δ := le_trans (by positivity) he
  refine ((two π hJ).hue (R := R2 π C h Bad Bad') (col3 π) (p := 1 / 2 ^ 256) rho1 e0 (by positivity) (Wf π) (fun q => ?_) (fun D z n f => ?_) (fun D z c j f r => ?_) h0 (by omega) A hQ).trans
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
  · convert hue_dens (by positivity) (wt π).hp (col3 π) _ (fun e _ => chg2 π C h z e) (hB (· ∈ D) z) fun c m => or_iff_not_imp_right.mpr fun g =>
      ((evtAlt π C h Bad Bad').into D (z, c) (fun l => g ((mem_union.1 l).elim (fun l => (L1_chg π l).imp fun _ x => ⟨x.1, mem_union_left _ x.2⟩) fun l => (L1_chg (π.alt C h) l).imp fun _ x => ⟨x.1, mem_union_right _ x.2⟩))
        (Or.resolve_right (a := R2 π C h Bad Bad' (insert (z, c) D)) m fun l => g (Exists.imp (fun _ x => And.imp_right (mem_union_left _) x) (late_chg π hJ (c := c) f l)))).resolve_left n
  · have s : ¬ Wf π z := j.elim id fun ⟨z', y, j⟩ w => by
      replace j : sq π z' y = .inl z := j
      unfold sq at j; split_ifs at j
      have := w.1.2; rw [← Sum.inl.inj j, (seed_spec π _ (by omega)).1] at this; omega
    exact r.imp (fun r => ((Sig.flip (n := (z, c)) (L1_none π s f)).mp r).resolve_right fun b => s (hw _ _ b)) fun r => ((Sig.flip (σ := sig (π.alt C h)) (n := (z, c)) (L1_none (π.alt C h) s f)).mp r).resolve_right fun b => s (hw' _ _ b)
variable {π} {N : KFm π} {N' : KFm (π.alt C h)} {α α' : Type} {p : N.X → IOP St (Cell0 π) (List K) α} {Φ} {p' : N'.X → IOP St (Cell0 π) (List K) α'} {Φ'} {ε : ℝ} (ne : ∀ f f', N.cid f ≠ N'.cid f')
include ne
/-- The lemma: with distinct cids and off a collision, at most one of the two bad sets is not empty, so the cells that make a new entry bad in either lane number at most ε times the cells -/
theorem one_lane (e0 : 0 ≤ ε) {v v'} (B x) : (#{y | N2 π C h (N.fmt.Bad (α := α) ε v Φ) (N'.fmt.Bad (α := α') ε v' Φ') B (x, y)} : ℝ) ≤ ε * Fintype.card (Cell π) := by
  have d : ∀ B, (#{y | N.fmt.Bad ε v Φ B (x, y)} : ℝ) ≤ ε * Fintype.card (Cell π) := fun B => by convert N.fmt.bad_density v Φ e0 B x
  have d' : ∀ B, (#{y | N'.fmt.Bad ε v' Φ' B (x, y)} : ℝ) ≤ ε * Fintype.card (Cell π) := fun B => by convert N'.fmt.bad_density v' Φ' e0 B x
  by_cases a : ∃ y, N.fmt.Bad ε v Φ ((sig π).Reach B ((sig π).W x)) (x, y)
  · obtain ⟨_, a⟩ := a; obtain ⟨f, _, t⟩ := bad_tx a
    refine le_trans (Fmt.card_mono fun y m => m.2.resolve_right fun b => ?_) (d ((sig π).Reach B ((sig π).W x)))
    obtain ⟨f', _, t'⟩ := bad_tx (π := π.alt C h) (N := N') b
    exact ne f f' (Tx.uniq m.1 t (Tx.alt (π := π) (C := C) (h := h) t')).1
  · exact le_trans (Fmt.card_mono fun y m => m.2.resolve_left fun b => a ⟨y, b⟩) (d' ((sig (π.alt C h)).Reach B ((sig (π.alt C h)).W x)))
omit ne in
include hJ in
theorem know_of (s : ∀ f, (p f).Safe ε (Φ f) []) (s' : ∀ f, (p' f).Safe ε (Φ' f) []) {D} (l : Law π (· ∈ D)) (n : ¬ R2 π C h (N.fmt.Bad ε (fun f => up (p f)) Φ) (N'.fmt.Bad ε (fun f => up (π := π.alt C h) (p' f)) Φ') D) : N.Know p Φ D ∧ N'.Know p' Φ' D :=
  ⟨fun f a e => (e.acc hJ l).imp fun _ k => ⟨k, N.fmt.readout (ver := fun f => up (p f)) (fun _ _ => id) (fun x => n (.inl x)) (up_safe (s f)) k⟩,
    fun f a e => (e.acc (π := π.alt C h) hJ l).imp fun _ k => ⟨k, N'.fmt.readout (ver := fun f => up (π := π.alt C h) (p' f)) (fun _ _ => id) (fun x => n (.inr x)) (up_safe (π := π.alt C h) (s' f)) k⟩⟩
/-- knowLayouts without the factor 2 -/
theorem knowTight (k : π.kf = false) (s : ∀ f, (p f).Safe ε (Φ f) []) (s' : ∀ f, (p' f).Safe ε (Φ' f) []) (he : 1 / 2 ^ 256 ≤ ε) {D0 ω0} (g : ω0 ∈ (ideal π hJ).con D0) (o : ∀ e ∈ D0, ¬ Wf π e.1) {Q : ℕ} (q0 : #D0 + Q ≤ 2 ^ 130) {β}
    (A : OP (St ⊕ St) (St × Cell π) β) (hQ : ∀ ω, (A.calls ((ideal π hJ).ans ω)).length ≤ Q) :
    (ideal π hJ).PrC D0 (fun ω => ¬ (N.Know p Φ ((ideal π hJ).log ω A D0) ∧ N'.Know p' Φ' ((ideal π hJ).log ω A D0))) ≤ ρ ^ 2 * (Q * ε + 5 / 6 * (#D0 + Q) ^ 2 / 2 ^ 256) := by
  have nc : ¬ (sig π).Col (· ∈ D0) := fun ⟨e, e', m, m', n, c, _⟩ => have u := Sum.inr.inj ((if_neg (o e m)).symm.trans (c.trans (if_neg (o e' m')))); have g := (Ideal.mem_con _).1 g; n (Prod.ext u ((g e m).symm.trans (u ▸ g e' m')))
  exact (Ideal.PrC_mono _ fun ω m => mt (know_of hJ s s' (law π hJ (Ideal.log_gr _ ω A _ ((Ideal.mem_con _).1 m)))) |> fun u c => not_not.1 (u c)).trans (fineCount π hJ k he (one_lane ne (le_trans (by positivity) he))
    (fun _ _ ⟨_, _, _, c, _⟩ => (N.chain_w c).1) (fun _ _ ⟨_, _, _, c, _⟩ => (N'.chain_w c).1)
    (fun r => r.elim (·.elim nc fun ⟨e, m, _, _, _, c, _⟩ => o e m (N.chain_w c).1) (·.elim nc fun ⟨e, m, _, _, _, c, _⟩ => o e m (N'.chain_w c).1)) q0 A hQ)
#print axioms knowTight
end TowerProofs.FamilyFormats
