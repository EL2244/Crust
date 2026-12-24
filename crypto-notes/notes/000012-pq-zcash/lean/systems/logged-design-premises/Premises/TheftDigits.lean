import Premises.TheftOnApprovals
/-! Digits for the theft bound, on calls and bytes. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys TapeTheorems.CompiledLine.Main TapeTheorems.Space WitnessLedger WitnessLedger.Par Prog Prover
/-- A row with the approval's rounds and room for the one-run finder on first digests. -/
def CRow.Thief (r : CRow) : Prop := ({r with level := r.level - r.T1 / r.W 60} : CRow).Holds ∧ r.c = 11 ∧
  ∀ i ≤ 2, εA i + r.T1 / r.W 60 + r.T1 / r.W 62 * (if i = 0 then 1025 else 0) ≤ r.m
noncomputable def trows : List CRow := [⟨1, 60, 1142, 1.1487 * 2 ^ 114, 0.41 / 2 ^ 114, 11, 1 / 2⟩, ⟨1, 60, 1045, 1.4143 * 2 ^ 104, 0.504 / 2 ^ 124, 11, 1 / 2 ^ 20⟩,
  ⟨4, 60, 1132, 1.1487 * 2 ^ 113, 0.41 / 2 ^ 113, 11, 1 / 2⟩, ⟨4, 60, 1034, 1.3196 * 2 ^ 103, 0.938 / 2 ^ 124, 11, 1 / 2 ^ 20⟩]
set_option exponentiation.threshold 2000 in
theorem trows_hold : ∀ r ∈ trows, r.Thief := by
  simp only [trows, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, CRow.Thief, CRow.Holds, CRow.W, wf,
    Nat.forall_lt_succ_right, ← Nat.lt_succ_iff, Nat.not_lt_zero, bL, εL, εA]
  norm_num
theorem Wires.Lazy.outs {A Pos Col Str Q Md Ans Gb Out : Type} [Fintype A] [Inhabited Col] [Fintype Ans] [Fintype Gb] {V : Wires A Pos Col Str} {D : Out → Prop}
    {p : Prog Q Md Ans Gb Out} {ts n} (h : V.Lazy (fun _ => D) p ts n) : ∀ tb L o, p.Runs tb L o → D o := by
  induction h with
  | done x => exact fun _ _ _ r => r.2 ▸ x
  | coin _ ih => exact fun _ _ _ ⟨i, r⟩ => ih i _ _ _ r
  | ask _ _ ih => exact fun _ _ _ ⟨a, _, _, r, _⟩ => ih a _ _ _ r
  | peek _ ih => exact fun _ _ _ r => ih _ _ _ _ r
  | call _ _ _ _ ih => exact fun _ _ _ ⟨_, r⟩ => ih _ _ _ _ r
section
variable {S : Sys} [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash]
/-- Every output meets D. -/
def Pw.All {G : Spec S} {V : Prover S} {O : Type} (D : O → Prop) : Pw G V O → Prop
  | .done o => D o
  | .coin _ _ nx => ∀ i, (nx i).All D
  | .ask _ nx => ∀ a, (nx a).All D
  | .press _ nx => ∀ r, (nx r).All D
theorem Pw.lazy' {G : Spec S} {V : Prover S} {O O' Pos Col Str : Type} [Inhabited Col] {U : Wires G.A Pos Col Str} {em D E} {g : G.calls.Tab → O → O'}
    (b : G.calls.Beside U em) (d : ∀ tr o, E o → D (tr ∘ em) (g tr o)) (a : Pw G V O) :
    ∀ tr tm n m, a.All E → a.Costs n m → (a.flat g tr tm).Lazy U D (tr ∘ em) n := by
  induction a with
  | done => exact fun _ _ _ _ e _ => .done (d _ _ e)
  | coin _ _ _ ih => exact fun _ _ _ _ e h => .coin fun i => ih i _ _ _ _ (e i) (h i)
  | ask _ _ ih =>
    exact fun _ _ _ _ e h => b.via (κ := fun _ => 0) (fun a _ _ => ih a _ _ _ _ (e a) (h.2.2 a)) _ _ _ 1 0 _ ⟨one_pos, le_rfl, fun _ => trivial⟩
      (by have := h.1; omega)
  | press e _ ih =>
    rintro _ _ _ _ al ⟨n0, _, n', _, x, le, -, h⟩
    refine b.via (z := 2 * (S.last V.id + 1) + n') ?_ _ _ _ _ _ _ x (by omega)
    rintro (_ | k) _ _
    exacts [Calls.lazy_mono (X := G.calls) (ih _ _ _ _ _ (al _) (h _)) (Nat.le_add_left _ _), .press (by omega) fun r => b.via
      (fun _ _ _ => ih _ _ _ _ _ (al _) (h _)) _ _ _ _ _ _ (Calls.redo_costs _ _ _ _) le_rfl]
variable {F : Fmt S} {is : F.Is} {P : Par S.Hash} {X : World is P} {G : Spec S}
/-- If the parties mark only blocks with one stub an octet or approval, so does the last game. -/
theorem Raid.whole (Y : Raid X G) (h : ∀ Ys, (Y.t Ys).All X.Whole1) (H) : Y.world.game.Whole1 (Y.world.game.out H) := by
  have sh : ∀ e e' : Ent F, e.bare = e'.bare → e.shown.map (·.1.rc) = e'.shown.map (·.1.rc) := by
    rintro (⟨_, _ | _⟩ | _ | _) (⟨_, _ | _⟩ | _ | _) <;> simp_all [Ent.bare, Ent.shown]
  have : Y.Λ.V.Lazy (fun _ => X.Whole1) Y.world.game.p (fun _ => none) Y.Q := .coin fun _ => (Pw.lazy' (D := fun _ => X.Whole1) Y.beside
    (fun tr o e b m => by
      obtain ⟨b1, m1, rfl, t1⟩ := sealed_map rfl m
      obtain ⟨b2, m2, rfl, t2⟩ := sealed_map rfl (List.mem_filter.mpr ⟨m1, (Bool.and_eq_true_iff.mp t1).1⟩)
      have := e b2 (List.mem_filter.mpr ⟨m2, (Bool.and_eq_true_iff.mp t2).1⟩)
      simp only [Blk.shown, List.map_flatMap, List.flatMap_map, sh _ _ (Y.Λ.read_bare _ _)] at this ⊢
      exact this) _ _ _ _ _ (h _) (Y.costs _)).run (fun _ _ _ x => x) (fun _ _ b m => by simp [Out.sealed, World.fin, Raid.world, Y.idle] at m) _
  exact this.outs _ _ _ (runs _ _ _ H)
end
variable {C : Car} {B K4 K1 Cp : Type} [Field B] [Algebra NodeRounds.F2 B] [Algebra NodeRounds.F2 C.K] [Algebra B C.K] [IsScalarTower NodeRounds.F2 B C.K]
  [Fintype B] [Field K4] [Algebra B K4] [Algebra K4 C.K] [IsScalarTower B K4 C.K] [Fintype K4] [Field K1] [Algebra B K1]
  [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] [Fintype Cp] {Z : Sponge B C.K Cp}
theorem thief_block {R R0 : Kit C} {F : Fmt R.sys} {is : F.Is} {P : Par R.sys.Hash} {Y : Bytes R0.sys Z} (Γ : Game is P) (L : Γ.ledgerGame.use.Low)
    {A : Type} [Fintype A] (Λ : Seals Γ.toReads A (1 / 2 ^ 133)) (lab : 2 ^ 256 ≤ Fintype.card Λ.V.Lab) {r : NRow} (kit : r.Holds) {π ap}
    (built : R.Built K4 K1 Y r π ap) {c : CRow} (row : c.Thief) {T : ℕ} (hT : (T : ℝ) ^ 10 ≤ 2 ^ c.bits)
    (lazy : Λ.V.Lazy Λ.Done Γ.p (fun _ => none) T) (work : L.flat.Fix Γ.Q T (c.W 60) (c.W 62)) :
    Γ.M.law.P Γ.ledgerGame.use.Win + 11 * (T + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 69 ≤ c.level + (L.flat.excess T (c.W 60) (c.W 62) +
      (Γ.M.law.P Γ.ledgerGame.ShortCol - c.ch * T / 2 ^ 127) + (Γ.M.law.P L.Split - T / c.W 60)) := by
  obtain ⟨⟨-, t0, t1, m1, c0, mx, tot⟩, c11, ma⟩ := row
  change 0 ≤ c.T1 at t0; change 2 ^ c.bits ≤ c.T1 ^ 10 at t1; change _ ≤ c.m at m1
  change c.ch * c.T1 / 2 ^ 127 + c.T1 * c.m + c.T1 / c.W 60 + 2 * (c.T1 / c.W 62) + (3.5 + c.c) * (c.T1 + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 69 ≤ c.level - c.T1 / c.W 60 at tot
  have ok := (built.ok kit).sys
  have le : (T : ℝ) ≤ c.T1 := le_of_pow_le_pow_left₀ (by norm_num) t0 (hT.trans t1)
  have m0 : 0 ≤ c.m := le_trans (by positivity) m1
  have w1 := work.Wd0
  have w2 := work.Ws0
  have a : Γ.M.law.P Γ.ledgerGame.use.Win ≤ Γ.M.law.P (fun H => Γ.ledgerGame.ShortCol H ∨ L.Split H) + _ + _ + _ + _ := Flat.bound' ok work m0 fun id _ i l => by
    obtain ⟨-, -, z⟩ := (built.sized kit).leaves id (L.leaf id).1
    have e0 := ok.ε0 id i
    have := ind_nonneg (i = 0)
    by_cases x : ap id
    · rw [if_pos x] at z
      obtain ⟨-, z1 : _ = 2, z2 : _ ≤ 1, z3 : _ ≤ 1024, z⟩ := z
      obtain ⟨z4 : _ ≤ εA i, -⟩ := z i (l.trans z1.le)
      refine le_trans (mul_le_of_le_one_left (by unfold Flat.charge Flat.eps; positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
        (le_trans (add_le_add (add_le_add ?_ ?_) ?_) (ma i (l.trans z1.le)))
      · rw [Flat.eps]
        refine (mul_le_of_le_one_left e0 ?_).trans z4
        split_ifs; exacts [by exact_mod_cast z2, Nat.cast_one.le]
      · rw [mul_one]; gcongr
      · refine mul_le_mul (by gcongr) ?_ (by positivity) (by positivity)
        unfold ind; split_ifs; exacts [by rw [one_mul]; exact_mod_cast Nat.succ_le_succ z3, (zero_mul _).le]
    rw [if_neg x] at z
    obtain ⟨-, z1 : _ = 6, z2 : _ ≤ 8, z3 : _ ≤ 65536, z⟩ := z
    obtain ⟨z4 : _ ≤ εL i, z5 : bL i ≤ _⟩ := z i (l.trans z1.le)
    refine le_trans (mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) z5) (add_le_add (add_le_add ?_ ?_) ?_)
      (by unfold Flat.charge Flat.eps; positivity) (by positivity)) (mx i (l.trans z1.le))
    · rw [Flat.eps, z1]
      refine mul_le_mul ?_ z4 e0 (by positivity)
      split_ifs; exacts [by exact_mod_cast z2, Nat.cast_one.le]
    · rw [mul_one]; exact div_le_div_of_nonneg_right le w1.le
    · refine mul_le_mul (div_le_div_of_nonneg_right le w2.le) ?_ (by positivity) (div_nonneg t0 w2.le)
      unfold ind; split_ifs; exacts [by rw [one_mul]; exact_mod_cast Nat.succ_le_succ z3, (zero_mul _).le]
  have a1 := Γ.M.law.P_or Γ.ledgerGame.ShortCol L.Split
  have a2 := Law.P_mono Γ.M.law (A := fun H => ¬ Γ.M.Clash H ∧ ¬ Γ.M.Read H) fun _ h => Γ.misread h.2
  have a3 := Γ.kappa Λ (by positivity) m0 lazy
  have l1 : (2 : ℝ) ^ 256 ≤ Fintype.card Λ.V.Lab := by exact_mod_cast lab
  have l2 : (2 : ℝ) ^ 256 ≤ Fintype.card C.Link := by exact_mod_cast built.lk
  have q : (Γ.Q : ℝ) ≤ c.T1 + 1 := (Nat.cast_le.mpr work.QT).trans (by linarith)
  have b1 : 2 * (T + 1 : ℝ) ^ 2 / Fintype.card Λ.V.Lab ≤ 2 * (c.T1 + 1) ^ 2 / 2 ^ 256 := by gcongr
  have b2 : 1.5 * (Γ.Q : ℝ) * T / Fintype.card C.Link ≤ 1.5 * (c.T1 + 1) * (c.T1 + 1) / 2 ^ 256 := by gcongr; linarith
  have b3 : c.ch * (T : ℝ) / 2 ^ 127 + T * c.m + 2 * (T / c.W 60) + 2 * (T / c.W 62) + 11 * (T + 1) ^ 2 / 2 ^ 256 ≤
    c.ch * c.T1 / 2 ^ 127 + c.T1 * c.m + 2 * (c.T1 / c.W 60) + 2 * (c.T1 / c.W 62) + 11 * (c.T1 + 1) ^ 2 / 2 ^ 256 := by gcongr
  rw [max_eq_left m1] at a3
  rw [c11] at tot
  linarith
/-- **Theft on the calls**, in the mean: real devices, the real table, no node type, no cap on items. -/
theorem thief_mean [Fintype C.Salt] [Fintype C.Hash] [Nonempty C.Hash] {Ω : Type} [Fintype Ω] (ν : Law Ω) {R R0 : Ω → Kit C} {F : ∀ a, Fmt (R a).sys}
    {is : ∀ a, (F a).Is} {P : Ω → Par C.Hash} {Y : ∀ a, Bytes (R0 a).sys Z} {X : ∀ a, World (is a) (P a)} {G : ∀ a, Spec (R a).sys}
    (U : ∀ a, Raid (X a) (G a)) (lab : ∀ a, 2 ^ 256 ≤ Fintype.card (U a).Λ.V.Lab) {r : NRow} (kit : r.Holds) {π ap}
    (built : ∀ a, (R a).Built K4 K1 (Y a) r π ap) (L : ∀ a, (U a).world.game.ledgerGame.use.Low) {c : CRow} (row : c ∈ trows) {T : ℕ}
    (hT : (T : ℝ) ^ 10 ≤ 2 ^ c.bits) (fields : ∀ a, (U a).Fd ≤ 8 * T) (fix : ∀ a, (L a).flat.Fix (U a).Q T (c.W 60) (c.W 62))
    (work : ν.E (fun a => (L a).flat.excess T (c.W 60) (c.W 62)) ≤ 0)
    (names : ν.E (fun a => (U a).world.game.M.law.P (U a).world.game.ledgerGame.ShortCol) ≤ c.ch * T / 2 ^ 127)
    (split : ν.E (fun a => (U a).world.game.M.law.P (L a).Split) ≤ T / c.W 60) :
    ν.E (fun a => (U a).Pr (Raid.Stolen (X a))) + (2 * (T + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 69) ≤
    c.level + ν.E (fun a => (U a).world.salts) + ν.E (fun a => (U a).world.words) + ν.E (fun a => (U a).world.stops) +
      ν.E fun a => (X a).μ1.P fun ω => (X a).Loose ((X a).ys ω) := by
  have a := ν.E_mono fun a => thief_block (U a).world.game (L a) (U a).Λ (lab a) kit (built a) (trows_hold c row) hT
    ((U a).lazy.mono (fix a).QT) (fix a)
  have b := ν.E_mono fun a => ((U a).real (Raid.Stolen (X a))).trans (add_le_add ((U a).world.theft (prf := (U a).world.salts)
    (prp := (U a).world.words) (ζ := (U a).world.stops) (add_sub_cancel _ _).ge (add_sub_cancel _ _).ge le_rfl
    ((LedgerGame.of_win _ le_rfl).2.trans_eq (congrArg (· + _) ((congrArg _ (Law.P_false _)).trans (add_zero _)))))
    (lift_le built a (fix a).QT (fields a)))
  simp only [sub_eq_add_neg, Law.E_add, Law.E_const] at a b
  exact (add_le_add b le_rfl).trans (by
    change _ + ν.E (fun a => (X a).μ1.P fun ω => (X a).Loose ((X a).ys ω)) + _ + _ ≤ _
    linarith)
end LoggedLedger
#print axioms LoggedLedger.trows_hold
#print axioms LoggedLedger.Raid.whole
#print axioms LoggedLedger.thief_mean
