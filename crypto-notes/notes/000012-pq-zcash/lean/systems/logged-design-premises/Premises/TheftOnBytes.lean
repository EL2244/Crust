import Premises.TheftDigits
/-! Theft on bytes: no node type, digests of 60 bytes, the seal on the specified calls, M drawn in the game, at most 2^50 keys. -/
open Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger.Frame
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car ApprovalProof ApprovalProof.Plan WitnessLedger WitnessLedger.Real
variable {Bs Ks Kt Yy J Bk : Type} [Field Ks] [Fintype Ks] [Algebra Seal.F2 Ks] [Field Bs] [Fintype Bs] [Algebra Bs Ks] [Field Kt] [Fintype Kt]
  [Algebra Seal.F2 Kt] [CharP Kt 2] [Fintype Yy] [DecidableEq Yy] [Fintype J]
  {E B Gc Gs Cs Sp A K K' : Type} [Field E] [Field B] [Algebra (ZMod 2) B] [Algebra E B] [CharP B 2] [Fintype E] [Fintype B]
  [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup A] [Fintype A] {C : Car}
  [Algebra (ZMod 2) C.K] [Algebra B C.K] [IsScalarTower (ZMod 2) B C.K] [Algebra E C.K]
  {p : Plan E B C.K Gc Gs Cs Sp A rowP} {σ : Ser p} {Z : Circ E C.K (Cs × Bool) Gc 7} {P : Z.Block K (Fin 7)} {F : Z.Block K' (Fin 3)} {wit}
/-- raid_bytes at the design's own digits. Three finders: digests (rewound), columns and witnesses (rewound), first digests (one run). -/
theorem thief_bytes {K4 K1 Cp : Type} [Field K4] [Algebra B K4] [Algebra K4 C.K] [IsScalarTower B K4 C.K] [Fintype K4]
    [Field K1] [Algebra B K1] [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] [Fintype Cp]
    {Ω Us : Type} [Fintype Ω] [Fintype Us] {ν : Law Ω} {rd} {R R0 : Ω → Kit (bytes C)} {fill gap lM mid cgap lO lI lC lS dep plc nx g}
    {Q : Ω → p.Reading 4096 7 C.Hd (bytes C).Port Unit Unit C.Chal}
    {U : ∀ o, Press σ (Q o) (R o) (Wire.std C (fun _ => false) fill gap lM mid cgap lO lI lC lS dep plc nx g) P F wit}
    (V0 : Side C.K) (hm : Ω → Hm C.K) (T : ∀ o, Setup (U o) {V0 with hm := hm o} Us rd)
    (u : Unif ν hm) (hU : Fintype.card Us ≤ 2 ^ 50) (δ n m : Ω → ℕ)
    {Zs : Sponge B C.K Cp} {Ys : ∀ a, Bytes (R0 a).sys Zs} {r : NRow} (kit : r.Holds) (K0 : r.K = 0) {π ap}
    (built : ∀ a, (framed (R a) (Wire.std C (fun _ => false) fill gap lM mid cgap lO lI lC lS dep plc nx g)).Built K4 K1 (Ys a) r π ap)
    (G : ∀ a, Spec (framed (R a) (Wire.std C (fun _ => false) fill gap lM mid cgap lO lI lC lS dep plc nx g)).sys) (c : C.Cl)
    {w : CRow} (row : w ∈ trows) :
    ∀ (d0 : ∀ _o, _) (b0 : ∀ _o, _) (o0 : ∀ _o, _),
    let X := fun o => (T o).world (Calls.fl _) 0 (δ o) (d0 o) (b0 o) (o0 o) (fun _ => .done (o0 o)) fun _ => trivial
    ∀ (Θ : ∀ o, Closer Bs Ks Kt Yy J (X o).toReads (G o) Bk) (t : ∀ o Ys, Pw (G o) ((X o).Pv Ys) _)
      (costs : ∀ o Ys, Pw.Costs (t o Ys) (n o) (m o)) (idle : ∀ _o, _) (whole : ∀ o Ys, (t o Ys).All (X o).Whole1),
    let W := fun o => (Θ o).raid (t o) (costs o) (idle o)
    let L := fun o => (W o).world.game.low false (fun id => ⟨no_node ((built o).sized kit) K0 id, rfl⟩) ((W o).whole (whole o))
    let d := (Wire.std C (fun _ => false) fill gap lM mid cgap lO lI lC lS dep plc nx g).width false
    ∀ (Tm : ℕ) (prf prp key : ℝ), (Tm : ℝ) ^ 10 ≤ 2 ^ w.bits → (∀ a, m a ≤ 8 * Tm) →
    (∀ a, (L a).flat.Fix (n a) Tm (w.W d) (w.W 62)) → ν.E (fun a => (L a).flat.excess Tm (w.W d) (w.W 62)) ≤ 0 →
    ν.E (fun a => (W a).world.game.M.law.P (W a).world.game.ledgerGame.ShortCol) ≤ w.ch * Tm / 2 ^ 127 →
    ν.E (fun a => (W a).world.game.M.law.P (L a).Split) ≤ Tm / w.W d →
    ν.E (fun a => (W a).world.salts) ≤ prf → ν.E (fun a => (W a).world.words) ≤ prp →
    ν.E (fun a => (W a).world.Hit (fun Ys => ((W a).world.Pv Ys).kl) fun Ys => ((W a).world.Pv Ys).first) ≤
      ν.E (fun a => (W a).world.Hit (fun _ => Law.uniform (Wd 60)) fun Ys e _ => ((T a).on Ys).qf c e) + key →
    ν.E (fun a => (W a).Pr (Raid.Stolen (X a))) ≤ w.level + prf + prp + 2 * key := by
  intro d0 b0 o0 X Θ t costs idle whole W L d Tm prf prp key hT fields fix work names split salts words keyed
  have a := thief_mean (C := bytes C) ν W (fun a => (built a).lk) kit built L row hT fields fix work names split
  have b : ν.E (fun a => (X a).μ1.P fun ω => (X a).Loose ((X a).ys ω)) ≤ Fintype.card Us / 2 ^ 119 :=
    loose_real T (fun _ => ⟨rfl, rfl⟩) u (hU.trans (by norm_num)) _ _ _ _ _ _ _ _
  have b' : (Fintype.card Us : ℝ) / 2 ^ 119 ≤ 1 / 2 ^ 69 := by
    have : (Fintype.card Us : ℝ) ≤ 2 ^ 50 := by exact_mod_cast hU
    exact (div_le_div_of_nonneg_right this (by positivity)).trans (by norm_num)
  have s : ν.E (fun a => (W a).world.stops) ≤ 2 * (Tm ^ 2 / 2 ^ 480 + key) + Tm ^ 2 / 2 ^ 256 := by
    rw [← sub_le_iff_le_add', ← Law.E_sub] at keyed
    refine (ν.E_mono fun a => ((T a).stale _ (Calls.fl _) _ _ _ _ _ (W a).world.A (W a).world.asks c (add_sub_cancel _ _).ge).trans
      (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (?_ : _ ≤ (Tm : ℝ) ^ 2 / 2 ^ 480) le_rfl) zero_le_two) (?_ : _ ≤ (Tm : ℝ) ^ 2 / 2 ^ 256))).trans ?_
    · have : ((W a).world.Q : ℝ) ≤ Tm := Nat.cast_le.2 (fix a).QT
      rw [sq, mul_div_assoc]; gcongr
    · have : ((W a).world.Q : ℝ) ≤ Tm := Nat.cast_le.2 (fix a).QT
      have : (2 : ℝ) ^ 256 ≤ Fintype.card C.Link := by exact_mod_cast (built a).lk
      rw [sq, mul_div_assoc]; gcongr
    · simp only [Law.E_add, Law.E_mul, Law.E_const]
      exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl keyed) zero_le_two) le_rfl
  have e1 : (Tm : ℝ) ^ 2 / 2 ^ 480 ≤ (Tm + 1) ^ 2 / 2 ^ 257 := by gcongr <;> norm_num
  have e2 : (Tm : ℝ) ^ 2 / 2 ^ 256 ≤ (Tm + 1) ^ 2 / 2 ^ 256 := by gcongr; norm_num
  have e3 : 2 * ((Tm + 1 : ℝ) ^ 2 / 2 ^ 257) = (Tm + 1) ^ 2 / 2 ^ 256 := by rw [pow_succ (2 : ℝ) 256]; field_simp
  have e4 : 2 * (Tm + 1 : ℝ) ^ 2 / 2 ^ 256 = 2 * ((Tm + 1) ^ 2 / 2 ^ 256) := mul_div_assoc _ _ _
  generalize (Tm : ℝ) ^ 2 / 2 ^ 480 = x1 at *
  generalize (Tm : ℝ) ^ 2 / 2 ^ 256 = x2 at *
  generalize (Tm + 1 : ℝ) ^ 2 / 2 ^ 257 = x3 at *
  rw [e4] at a
  generalize (Tm + 1 : ℝ) ^ 2 / 2 ^ 256 = x4 at *
  linarith
theorem trows_values : trows.map (fun r => (r.ch, r.cap, r.bits)) = [(1, 60, 1142), (1, 60, 1045), (4, 60, 1132), (4, 60, 1034)] ∧
    trows.map (·.level) = [1 / 2, 1 / 2 ^ 20, 1 / 2, 1 / 2 ^ 20] := ⟨rfl, rfl⟩
end LoggedLedger.Frame
#print axioms LoggedLedger.Frame.thief_bytes
