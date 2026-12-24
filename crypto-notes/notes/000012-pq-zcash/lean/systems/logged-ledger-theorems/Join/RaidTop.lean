import Join.Raid
import Join.MeanWorkFactors
/-! The tops: theft and freezing on the specified calls with the seal inside; all assumptions in the mean over the constants. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.Frame Prog Prover
section
variable {S : Sys} [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash] {F : Fmt S} {is : F.Is} {P : Par S.Hash}
/-- The parties t beside the devices of X, on calls, and the seal. X's own Gb, fl, Q, A are not read. -/
structure Raid (X : World is P) (G : Spec S) where
  Λ : Seals X.toReads G.A (1 / 2 ^ 133)
  em : Λ.V.W → G.W
  beside : G.calls.Beside Λ.V em
  t : ∀ Ys, Pw G (X.Pv Ys) (Out F P)
  (Q Fd : ℕ)
  costs : ∀ Ys, (t Ys).Costs Q Fd
  idle : X.o0.moves = []
namespace Raid
variable {X : World is P} {G : Spec S} (Y : Raid X G)
/-- The validator's moves: the tests of groups and trees, and V9, on the real table. -/
noncomputable def moves (tr : G.calls.Tab) (o : Out F P) : List (Op P) := (Y.Λ.v9 (tr ∘ Y.em) id o).moves.map fun m =>
  m.elim .undo fun b => .apply b.forms b.mints fun xs => decide (b.more = true ∧ X.Cov (G.V7 tr) b.ents xs)
/-- World.view, from the moves. -/
noncomputable def view (tr : G.calls.Tab) (o : Out F P) : View P :=
  let c := trail X.δ (Y.moves tr o)
  ⟨c.1.len, c.2.1.map fun z => (z.1, fun _ => X.port X.d0.2.2.1.2.1), c.2.2, o.lg, o.claims ++ o.named, o.files⟩
/-- The chance of E against real devices with real keys. -/
noncomputable def Pr (E : View P → (P.Yt → Prop) → Job P → Prop) : ℝ := X.μ0.E fun ω =>
  ((Y.t _).real (X.fin _) (X.coins ω) []).val (fun _ => G.μ) (fun tr o => ind (E (Y.view tr o) o.Hon o.job)) fun _ => none
variable (X) in
def Stolen (V : View P) (Hon : P.Yt → Prop) (_ : Job P) : Prop := (Tr V.ch ∧ V.Rng X.G) ∧ V.Thf Hon
variable (X) in
def Stuck (V : View P) (Hon : P.Yt → Prop) (j : Job P) : Prop := (Tr V.ch ∧ V.Rng X.G) ∧ (∀ g, ∀ y ∈ Par.F V.ch g, y ≤ P.top) ∧ j.Frz V Hon
variable (X) in
def Snag (V : View P) (_ : P.Yt → Prop) (j : Job P) : Prop := j.Repeat V ∨ Found (fun a => P.cut (S.h a))
  ((X.G.only (V.wide ++ j.wide V)).map X.enc) ∨ Found (fun a => P.bits (S.h a)) ((X.G.only (V.short ++ j.short V)).map X.enc)
noncomputable def vet (tr : G.calls.Tab) (o : Out F P) : Out F P :=
  {o with moves := (Y.Λ.v9 (tr ∘ Y.em) (Y.Λ.read (tr ∘ Y.em)) o).moves.map (Option.map fun b =>
    {b with more := b.more && decide (∀ z ∈ b.shown, G.V7 tr z.1)})}
/-- The world in which the assumptions are made. -/
noncomputable def world : World is P :=
  {X with Gb := Unit, finGb := inferInstance, fl := Calls.fl S, Q := Y.Q
          A := fun Ys => (Y.t Ys).flat Y.vet (fun _ => none) fun _ => none, asks := fun Ys => Pw.asks _ _ _ _ _ (Y.costs Ys)}
theorem lazy : Y.Λ.V.Lazy Y.Λ.Done Y.world.game.p (fun _ => none) Y.Q :=
  Y.world.lazy Y.Λ Y.idle fun Ys => Pw.lazy Y.beside (fun _ _ => Y.Λ.done _ _ _ _ rfl) _ _ _ _ _ (Y.costs Ys)
theorem real (E) : Y.Pr E ≤ X.μ0.E (fun ω => Y.world.Pr (fun tb o => E (Y.world.view tb o) o.Hon o.job)
    (Y.world.play _ ((X.Pv _).real (X.coins ω) false))) + Y.Q * ((Y.Fd + Y.Q : ℕ) / Fintype.card S.Link) := by
  refine (X.μ0.E_mono fun ω => Pw.lifted (fun _ _ => ind_le_one _) (fun _ _ => ind_nonneg _) (fun tr tm hs => le_of_eq ?_)
    (fun tr tm o hs ag => le_of_eq ?_) _ _ [] _ _ [] _ _ Calls.start (Y.costs _) (by simp)).trans_eq
    ((Law.E_add _ _ _).trans (congrArg _ (Law.E_const _ _)))
  · have : Y.moves tr (X.fin _ none hs) = X.ops tm (X.fin _ none hs) := by simp [moves, Reads.ops, Seals.v9, World.fin, Y.idle]
    unfold view; rw [this]; rfl
  · have : Y.moves tr (X.fin _ (some o) hs) = X.ops tm (X.fin _ (some (Y.vet tr o)) hs) := by
      refine List.map_map.trans ((List.map_congr_left ?_).trans (List.map_map.trans List.map_map).symm)
      rintro (_ | b) -
      · rfl
      have e : (b.ents.map (Y.Λ.read (tr ∘ Y.em))).map Ent.bare = (b.ents.map id).map Ent.bare := by simp [Y.Λ.read_bare]
      refine congrArg (Op.apply _ _) (funext fun xs => decide_eq_decide.mpr ⟨fun ⟨mo, c⟩ => ?_, fun ⟨mo, _, c⟩ => ?_⟩)
      · replace c := c.bare e.symm
        exact ⟨Bool.and_eq_true_iff.mpr ⟨mo, decide_eq_true c.1⟩, fun z hz => (c.1 z hz).accT ag, c.2⟩
      · exact ⟨(Bool.and_eq_true_iff.mp mo).1, Reads.Cov.bare e ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp mo).2, c⟩⟩
    unfold view; rw [this]; rfl
/-- **Freezing on calls**, short of provers and closers: theft, or a snag. -/
theorem stuck_case : Y.Pr (Stuck X) ≤ Y.Pr (Stolen X) + Y.Pr (Snag X) := by
  refine (X.μ0.E_mono fun ω => Wp.val_add _ (fun tr o => (ind_mono fun ⟨a, t, h⟩ => or_iff_not_imp_right.mpr fun n => ?_).trans
    (ind_or _ _)) _ _).trans_eq (Law.E_add _ _ _)
  exact ⟨a, (Fm.frz (by simp only [view, View.ch, List.map_map]; exact (trail_ok _ _).1) t a.2 _
    (X.back P.cut (not_not.mp fun c => n (.inr (.inl (found_iff.mpr c))))) (X.back P.bits (not_not.mp fun c =>
      n (.inr (.inr (found_iff.mpr c))))) (List.Subset.refl _) (List.Subset.refl _) _ h).resolve_right fun c => n (.inl c)⟩
end Raid
namespace World
variable (X : World is P)
/-- The advantages that theft assumes small: salts (prf), words (prp), stops. -/
noncomputable def salts : ℝ := X.μ0.E (fun ω => X.Pr X.Test (X.play _ ((X.Pv _).mid (X.coins ω) (X.Pv (P.Fk ∘ X.zs ω)).hashLeaf))) -
  X.μ0.E fun ω => X.Pr X.Test (X.play _ ((X.Pv _).mid (X.coins ω) fun _ => Law.uniform _))
noncomputable def words : ℝ := X.μ0.E (fun ω => X.Pr X.Test (X.play (P.Fk ∘ X.zs ω) (X.Pv _).sim)) -
  X.μ1.E fun ω => X.Pr X.Test (X.play (X.ys ω) (X.Pv _).sim)
noncomputable def stops : ℝ := X.Pr (fun _ o => o.stopped) X.last
end World
end
variable {C : Car} {B K4 K1 Cp : Type} [Field B] [Algebra NodeRounds.F2 B] [Algebra NodeRounds.F2 C.K] [Algebra B C.K] [IsScalarTower NodeRounds.F2 B C.K]
  [Fintype B] [Field K4] [Algebra B K4] [Algebra K4 C.K] [IsScalarTower B K4 C.K] [Fintype K4] [Field K1] [Algebra B K1]
  [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] [Fintype Cp] {Z : Sponge B C.K Cp} {r : NRow} {lv Ws N : ℝ} {π ap} {T : ℕ}
  {Ω Kd : Type} [Fintype Ω] [Fintype Kd] (ν : Law Ω) {R R0 : Ω → Kit C} {F : ∀ a, Fmt (R a).sys} {is : ∀ a, (F a).Is}
  {P : Ω → Par C.Hash} {Y : ∀ a, Bytes (R0 a).sys Z}
variable (r T N Ws) in
/-- ν draws the constants before the run. Budgets hold for each value; work factors and names in the mean (κ names the classes). -/
structure Mean (Γ : ∀ a, Game (is a) (P a)) (Wd : ∀ a, (F a).Kd → ℝ) (κ : ∀ a, Kd ≃ (F a).Kd) : Prop where
  fix : ∀ a, (Γ a).ledgerGame.use.Fix (Γ a).Q T N Ws (Wd a)
  work : ∀ f : Finder Kd, ν.E (fun a => (Γ a).ledgerGame.use.excess T N Ws (Wd a) (f.map (.map (κ a) id) (.map (κ a) id))) ≤ 0
  names : ν.E (fun a => (Γ a).M.law.P (Γ a).ledgerGame.ShortCol) ≤ r.ch * T / 2 ^ 127
variable {ν} {Wd : ∀ a, (F a).Kd → ℝ} {κ : ∀ a, Kd ≃ (F a).Kd} (row : r.Sealed lv) (built : ∀ a, (R a).Built K4 K1 (Y a) r π ap)
  (widths : ∀ a, (R a).Widths ((F a).heads (is a)) r Ws (Wd a)) (hT : (T : ℝ) ^ 10 ≤ 2 ^ r.bits) (hN : N ≤ 2 ^ 46)
include row built in
/-- The premises of the single-value theorems, for each value, give Mean. -/
theorem Mean.of {Γ : ∀ a, Game (is a) (P a)} (work : ∀ a, (Γ a).ledgerGame.use.Hyp (Γ a).Q T N Ws (Wd a))
    (names : ∀ a, (Γ a).M.law.P (Γ a).ledgerGame.ShortCol ≤ r.ch * T / 2 ^ 127) : Mean r Ws N T ν Γ Wd κ :=
  have h := fun a => (work a).excess _ ((built a).ok row.holds).sys
  ⟨fun a => (h a).1, fun _ => ν.E_le fun a => (h a).2 _, ν.E_le names⟩
include row built widths hT hN
theorem mean_block {Γ : ∀ a, Game (is a) (P a)} {A : Ω → Type} [∀ a, Fintype (A a)] (Λ : ∀ a, Seals (Γ a).toReads (A a) (1 / 2 ^ 133))
    (lab : ∀ a, 2 ^ 256 ≤ Fintype.card (Λ a).V.Lab) (lazy : ∀ a, (Λ a).V.Lazy (Λ a).Done (Γ a).p (fun _ => none) T)
    (h : Mean r Ws N T ν Γ Wd κ) : ν.E (fun a => (Γ a).M.law.P (Γ a).ledgerGame.use.Win) + (9 * (T + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 69) ≤ lv := by
  have k := row.holds
  have one : ∀ a, (Γ a).M.law.P (Γ a).ledgerGame.use.Win ≤ (Γ a).M.law.P (Γ a).ledgerGame.ShortCol + (r.goal + 2 * (T + 1) ^ 2 / 2 ^ 256) +
      ∑ f : Finder Kd, f.elim (fun _ => N * r.wb) (fun _ => 1) *
        (Γ a).ledgerGame.use.excess T N Ws (Wd a) (f.map (.map (κ a) id) (.map (κ a) id)) := fun a => by
    have ok := (built a).ok k
    have a1 : _ ≤ (Γ a).M.law.P (Γ a).ledgerGame.ShortCol + _ + _ + _ + _ :=
      (Γ a).ledgerGame.use.bound' ok.sys ok.weights (h.fix a) (k.max ok ((built a).sized k) (widths a) T.cast_nonneg hT)
    have a2 := Law.P_mono (Γ a).M.law (A := fun H => ¬ (Γ a).M.Clash H ∧ ¬ (Γ a).M.Read H) fun _ h => (Γ a).misread h.2
    have a3 := (Γ a).kappa (Λ a) (by positivity) k.T1.1 (lazy a)
    have a4 := k.flat ok ((built a).sized k) (widths a) T.cast_nonneg hT (Nat.cast_le.mpr (h.fix a).QT) le_rfl hN
    have lk : (2 : ℝ) ^ 256 ≤ Fintype.card (Λ a).V.Lab := by exact_mod_cast lab a
    have b1 : 2 * (T + 1 : ℝ) ^ 2 / Fintype.card (Λ a).V.Lab ≤ 2 * (T + 1) ^ 2 / 2 ^ 256 := by gcongr
    rw [max_eq_left row.m] at a3
    refine a1.trans (add_le_add (by linarith) (le_of_eq (Fintype.sum_equiv (κ := Finder ((F a).heads (is a)).Kd) (((κ a).sumCongr (.refl _)).sumCongr ((κ a).sumCongr (.refl _)))
      _ _ ?_).symm))
    rw [← (built a).wb.1]
    rintro (_ | _) <;> rfl
  have N0 : 0 ≤ N * r.wb := (ν.E_nonneg fun a => (h.fix a).Z0.le.trans_eq (congrArg _ (built a).wb.1)).trans_eq (ν.E_const _)
  have a := ν.E_mono one
  rw [Law.E_add, Law.E_add, Law.E_const, Law.E_sum] at a
  have b := sum_nonpos fun (f : Finder Kd) (_ : f ∈ univ) => (ν.E_mul _ _).trans_le (mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ f.elim (fun _ => N * r.wb) fun _ => 1 by cases f; exacts [N0, zero_le_one]) (h.work f))
  have le := k.le hT
  have b2 : r.ch * (T : ℝ) / 2 ^ 127 + 11 * (T + 1) ^ 2 / 2 ^ 256 ≤ r.ch * r.T1 / 2 ^ 127 + 11 * (r.T1 + 1) ^ 2 / 2 ^ 256 := by gcongr
  linarith [row.room, h.names]
omit row widths hT hN in
theorem lift_le (a : Ω) {Q Fd : ℕ} (q : Q ≤ T) (f : Fd ≤ 8 * T) : (Q : ℝ) * ((Fd + Q : ℕ) / Fintype.card C.Link) ≤ 9 * (T + 1) ^ 2 / 2 ^ 256 := by
  have q : (Q : ℝ) ≤ T + 1 := by exact_mod_cast (by omega : Q ≤ T + 1)
  have f : ((Fd + Q : ℕ) : ℝ) ≤ 9 * (T + 1) := by exact_mod_cast (by omega : Fd + Q ≤ 9 * (T + 1))
  have lk : (2 : ℝ) ^ 256 ≤ Fintype.card C.Link := by exact_mod_cast (built a).lk
  exact le_trans (by gcongr) (by ring : (T + 1 : ℝ) * (9 * (T + 1) / 2 ^ 256) = _).le
/-- sealed_calls in the mean. -/
theorem sealed_mean (X : ∀ a, Bare (is a) (P a)) (Λ : ∀ a, Seals (X a).toReads (X a).X.A (1 / 2 ^ 133)) {em : ∀ _a, _}
    (beside : ∀ a, (X a).X.Beside (Λ a).V (em a)) (lab : ∀ a, 2 ^ 256 ≤ Fintype.card (Λ a).V.Lab) (fields : ∀ a, (X a).Fd ≤ 8 * T)
    (h : Mean r Ws N T ν (fun a => ((X a).reading (Λ a) (em a)).game) Wd κ) : ν.E (fun a => (X a).p.val (X a).X.μ
      (fun tr o => ind ((X a).Broken tr ((Λ a).v9 (tr ∘ em a) id o))) fun _ => none) + 1 / 2 ^ 69 ≤ lv := by
  refine le_trans ?_ (mean_block row built widths hT hN Λ lab (fun a => ((X a).lazy _ _ (beside a)).mono (h.fix a).QT) h)
  rw [← add_assoc, ← ν.E_const (9 * _ / _), ← Law.E_add]
  refine add_le_add (ν.E_mono fun a => ?_) le_rfl
  have b := (Wp.val_track (X a).X.μ _ (fun tr o => ind ((X a).Broken tr o)) (X a).p _).ge.trans ((X a).reading (Λ a) (em a)).real
  simp only [Bare.broken_read] at b
  exact b.trans (add_le_add (((LedgerGame.of_win _ le_rfl).1.trans_eq (congrArg _ (Law.P_false _))).trans_eq (add_zero _))
    (lift_le built a (h.fix a).QT (fields a)))
/-- **Theft on the specified calls**: real devices, the validator's tests through V9 on the real table, no reader assumed, all in the mean. -/
theorem raid_mean [Fintype C.Salt] [Fintype C.Hash] [Nonempty C.Hash] {X : ∀ a, World (is a) (P a)} {G : ∀ a, Spec (R a).sys}
    (U : ∀ a, Raid (X a) (G a)) (lab : ∀ a, 2 ^ 256 ≤ Fintype.card (U a).Λ.V.Lab) (fields : ∀ a, (U a).Fd ≤ 8 * T)
    (h : Mean r Ws N T ν (fun a => (U a).world.game) Wd κ) : ν.E (fun a => (U a).Pr (Raid.Stolen (X a))) + 1 / 2 ^ 69 ≤
    lv + ν.E (fun a => (U a).world.salts) + ν.E (fun a => (U a).world.words) + ν.E (fun a => (U a).world.stops) +
      ν.E fun a => (X a).μ1.P fun ω => (X a).Loose ((X a).ys ω) := by
  have a := mean_block row built widths hT hN (fun a => (U a).Λ) lab (fun a => (U a).lazy.mono (h.fix a).QT) h
  have b := ν.E_mono fun a => ((U a).real (Raid.Stolen (X a))).trans (add_le_add ((U a).world.theft (prf := (U a).world.salts)
    (prp := (U a).world.words) (ζ := (U a).world.stops) (add_sub_cancel _ _).ge (add_sub_cancel _ _).ge le_rfl
    ((LedgerGame.of_win _ le_rfl).2.trans_eq (congrArg (· + _) ((congrArg _ (Law.P_false _)).trans (add_zero _)))))
    (lift_le built a (h.fix a).QT (fields a)))
  simp only [Law.E_add, Law.E_const] at b
  exact (add_le_add b le_rfl).trans (by
    change _ + ν.E (fun a => (X a).μ1.P fun ω => (X a).Loose ((X a).ys ω)) + _ + _ ≤ _
    linarith)
end LoggedLedger
