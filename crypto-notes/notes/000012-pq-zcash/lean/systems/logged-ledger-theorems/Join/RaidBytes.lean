import Join.RaidTop
import Join.SaltAndKey
/-! Theft on bytes and on the specified calls, with the seal inside and hm drawn in the game. -/
open Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car ApprovalProof ApprovalProof.Plan WitnessLedger WitnessLedger.Real
variable {Bs Ks Kt Yy J Bk : Type} [Field Ks] [Fintype Ks] [Algebra Seal.F2 Ks] [Field Bs] [Fintype Bs] [Algebra Bs Ks] [Field Kt] [Fintype Kt]
  [Algebra Seal.F2 Kt] [CharP Kt 2] [Fintype Yy] [DecidableEq Yy] [Fintype J]
noncomputable def Closer.raid {S : Sys} [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash] {F : Fmt S} {is : F.Is} {P : Par S.Hash}
    {X : World is P} {G} (Θ : Closer Bs Ks Kt Yy J X.toReads G Bk) (t : ∀ Ys, Pw G (X.Pv Ys) (Out F P)) {n m} (costs : ∀ Ys, (t Ys).Costs n m)
    (idle : X.o0.moves = []) : Raid X G := ⟨Θ.seals, Θ.call, Θ.beside, t, n, m, costs, idle⟩
/-- sealed_spec with the ledger's constants drawn in the game. -/
theorem spec_mean {C : Car} {B K4 K1 Cp L Ω : Type} [Field B] [Algebra NodeRounds.F2 B] [Algebra NodeRounds.F2 C.K] [Algebra B C.K] [IsScalarTower NodeRounds.F2 B C.K]
    [Fintype B] [Field K4] [Algebra B K4] [Algebra K4 C.K] [IsScalarTower B K4 C.K] [Fintype K4] [Field K1] [Algebra B K1]
    [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] [Fintype Cp] {Z : Sponge B C.K Cp} [Field L] [Fintype Ω] {ν : Law Ω}
    (R : Ω → Kit (Frame.bytes C)) (V : Ω → Side L) {R0 : Ω → Kit (Frame.bytes C)} {Y : ∀ a, Bytes (R0 a).sys Z}
    {node fill gap lM mid cgap lO lI lC lS dep plc nx g} (hn : ∀ a id, node id = false ↔ (R a).leaf id) :
    let w := Frame.Wire.std C node fill gap lM mid cgap lO lI lC lS dep plc nx g
    ∀ (G : ∀ _a, _) (X : ∀ a, Told (Frame.framed_is (R a) w) (V a).par (G a)) (Θ : ∀ a, Closer Bs Ks Kt Yy J (X a).toReads (G a) Bk)
      (r : NRow) (π ap) (N : ℝ) (T : ℕ), r ∈ srows → (∀ a, (Frame.framed (R a) w).Built K4 K1 (Y a) r π ap) → (T : ℝ) ^ 10 ≤ 2 ^ r.bits →
    N ≤ 2 ^ 46 → (∀ a, (X a).Fd ≤ 8 * T) → Mean (C := Frame.bytes C) (R := fun a => Frame.framed (R a) w) r (r.W r.cm) N T ν
      (fun a => ((X a).bare.reading (Θ a).seals (Θ a).call).game) (fun _ (k : Bool) => bif k then r.W 64 else r.W r.dg) (fun _ => .refl Bool) →
    ν.E (fun a => (X a).p.val (fun _ => (G a).μ) (fun tr o => ind ((X a).bare.Broken tr ((Θ a).seals.v9 (tr ∘ (Θ a).call) id o)))
      fun _ => none) + 1 / 2 ^ 69 ≤ r.level :=
  fun _ X Θ r _ _ _ _ row built hT hN => have k := srows_sealed r row
    sealed_mean (C := Frame.bytes C) k built (fun a => Frame.std_widths (R a) (hn a) r le_rfl ⟨k.holds.W0 _, k.holds.W0 _⟩) hT hN
      (fun a => (X a).bare) (fun a => (Θ a).seals) (fun a => (Θ a).beside) fun a => (built a).lk
namespace Frame
variable {E B Gc Gs Cs Sp A K K' : Type} [Field E] [Field B] [Algebra (ZMod 2) B] [Algebra E B] [CharP B 2] [Fintype E] [Fintype B]
  [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup A] [Fintype A] {C : Car}
  [Algebra (ZMod 2) C.K] [Algebra B C.K] [IsScalarTower (ZMod 2) B C.K] [Algebra E C.K]
  {p : Plan E B C.K Gc Gs Cs Sp A rowP} {σ : Ser p} {Z : Circ E C.K (Cs × Bool) Gc 7} {P : Z.Block K (Fin 7)} {F : Z.Block K' (Fin 3)} {wit}
/-- Theft on the byte format, on calls. n counts all calls to G and G', a press's rounds twice; m their fields. Assumed in the mean over ν:
work factors and names (Mean), salts (prf), words (prp), first digests under the hidden key (key). -/
theorem raid_bytes {K4 K1 Cp : Type} [Field K4] [Algebra B K4] [Algebra K4 C.K] [IsScalarTower B K4 C.K] [Fintype K4]
    [Field K1] [Algebra B K1] [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] [Fintype Cp]
    {Ω Us Kd : Type} [Fintype Ω] [Fintype Us] [Fintype Kd] {ν : Law Ω} {rd} {R R0 : Ω → Kit (bytes C)}
    {Y : Ω → Wire (bytes C)} {Q : Ω → p.Reading 4096 7 C.Hd (bytes C).Port Unit Unit C.Chal}
    {U : ∀ o, Press σ (Q o) (R o) (Y o) P F wit} (V0 : Side C.K) (hm : Ω → Hm C.K) (T : ∀ o, Setup (U o) {V0 with hm := hm o} Us rd)
    (u : Unif ν hm) (hU : Fintype.card Us ≤ 2 ^ 254) (δ n m : Ω → ℕ)
    {Zs : Sponge B C.K Cp} {Ys : ∀ a, Bytes (R0 a).sys Zs} {r : NRow} (row : r ∈ srows) {π ap}
    (built : ∀ a, (framed (R a) (Y a)).Built K4 K1 (Ys a) r π ap) (G : ∀ a, Spec (framed (R a) (Y a)).sys) (c : C.Cl) :
    ∀ (d0 : ∀ _o, _) (b0 : ∀ _o, _) (o0 : ∀ _o, _),
    let X := fun o => (T o).world (Calls.fl _) 0 (δ o) (d0 o) (b0 o) (o0 o) (fun _ => .done (o0 o)) fun _ => trivial
    ∀ (Θ : ∀ o, Closer Bs Ks Kt Yy J (X o).toReads (G o) Bk) (t : ∀ o Ys, Pw (G o) ((X o).Pv Ys) _)
      (costs : ∀ o Ys, Pw.Costs (t o Ys) (n o) (m o)) (idle : ∀ _o, _),
    let W := fun o => (Θ o).raid (t o) (costs o) (idle o)
    ∀ (Ws N : ℝ) (Wf : ∀ _a, _) (κ : ∀ a, Kd ≃ (Y a).Kd) (Tm : ℕ) (prf prp key : ℝ),
    (∀ a, (framed (R a) (Y a)).Widths ((fm (R a) (Y a)).heads (framed_is (R a) (Y a))) r Ws (Wf a)) →
    (Tm : ℝ) ^ 10 ≤ 2 ^ r.bits → N ≤ 2 ^ 46 → (∀ a, m a ≤ 8 * Tm) →
    Mean (C := bytes C) (R := fun a => framed (R a) (Y a)) r Ws N Tm ν (fun a => (W a).world.game) Wf κ →
    ν.E (fun a => (W a).world.salts) ≤ prf → ν.E (fun a => (W a).world.words) ≤ prp →
    ν.E (fun a => (W a).world.Hit (fun Ys => ((W a).world.Pv Ys).kl) fun Ys => ((W a).world.Pv Ys).first) ≤
      ν.E (fun a => (W a).world.Hit (fun _ => Law.uniform (Wd 60)) fun Ys e _ => ((T a).on Ys).qf c e) + key →
    ν.E (fun a => (W a).Pr (Raid.Stolen (X a))) + 1 / 2 ^ 69 ≤
      r.level + prf + prp + (2 * (Tm ^ 2 / 2 ^ 480 + key) + Tm ^ 2 / 2 ^ 256) + Fintype.card Us / 2 ^ 119 := by
  intro d0 b0 o0 X Θ t costs idle W Ws N Wf κ Tm prf prp key widths hT hN fields h salts words keyed
  refine (raid_mean (C := bytes C) (R := fun a => framed (R a) (Y a)) (srows_sealed r row) built widths hT hN W (fun a => (built a).lk)
    fields h).trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl salts) words) ?_)
    (loose_real T (fun _ => ⟨rfl, rfl⟩) u hU _ _ _ _ _ _ _ _))
  rw [← sub_le_iff_le_add', ← Law.E_sub] at keyed
  refine (ν.E_mono fun a => ((T a).stale _ (Calls.fl _) _ _ _ _ _ (W a).world.A (W a).world.asks c (add_sub_cancel _ _).ge).trans
    (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (?_ : _ ≤ (Tm : ℝ) ^ 2 / 2 ^ 480) le_rfl) zero_le_two) (?_ : _ ≤ (Tm : ℝ) ^ 2 / 2 ^ 256))).trans ?_
  · have : ((W a).world.Q : ℝ) ≤ Tm := Nat.cast_le.2 (h.fix a).QT
    rw [sq, mul_div_assoc]; gcongr
  · have : ((W a).world.Q : ℝ) ≤ Tm := Nat.cast_le.2 (h.fix a).QT
    have : (2 : ℝ) ^ 256 ≤ Fintype.card C.Link := by exact_mod_cast (built a).lk
    rw [sq, mul_div_assoc]; gcongr
  · simp only [Law.E_add, Law.E_mul, Law.E_const]
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl keyed) zero_le_two) le_rfl
end Frame
end LoggedLedger
