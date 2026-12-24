import Join.TiedBounds
import Games.N000012.Ledger
/-! Note 000012, logged ledger: the bounds on supply against the oracle of note 000005. -/
open Sylvanite LoggedLedger TapeTheorems
open scoped Classical
namespace Games.N000012.Ledger
open TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame ApprovalProof WitnessLedger WitnessLedger.Real

/-- The setting `X` with the program `d` and its budgets in the place of its own. The program is attacker, honest parties and validator
together. -/
noncomputable def told {S : CompiledLine.Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash} {G : Spec S} (X : Told is P G)
    (d : Dice G.W (fun _ => G.A) (Out F P)) {n m : ℕ}
    (hn : (dice d).QBound n) (hm : (dice d).Cost (fun w => (G.flds w).length) m) : Told is P G :=
  { X with p := back d, Q := n, Fd := m, costs := (costs_iff ..).2 (up_back d ▸ ⟨hn, hm⟩) }

/-- So the bounds below, taken at `told X d hn hm`, are bounds for every program with dice. -/
theorem up_told {S : CompiledLine.Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash} {G : Spec S} (X : Told is P G)
    (d : Dice G.W (fun _ => G.A) (Out F P)) {n m : ℕ} (hn hm) :
    up (told X d (n := n) (m := m) hn hm).p = dice d ∧ (told X d hn hm).toReads = X.toReads ∧ (told X d hn hm).Q = n ∧ (told X d hn hm).Fd = m :=
  ⟨up_back d, rfl, rfl, rfl⟩

variable {Bs Ks Kt Yy J L Bk : Type} [Field Ks] [Fintype Ks] [Algebra Seal.F2 Ks] [Field Bs] [Fintype Bs] [Algebra Bs Ks] [Field Kt] [Fintype Kt]
  [Algebra Seal.F2 Kt] [CharP Kt 2] [Fintype Yy] [DecidableEq Yy] [Fintype J] [Field L]

/-- The bound on supply for the first stage, as a chance against the oracle of note 000005. -/
theorem stage1 {C : Car} {B K4 K1 Cp : Type} [Field B] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [IsScalarTower F2 B C.K]
    [Fintype B] [Field K4] [Algebra B K4] [Algebra K4 C.K] [IsScalarTower B K4 C.K] [Fintype K4] [Field K1] [Algebra B K1]
    [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] [Fintype Cp] {Z : Sponge B C.K Cp} (R : Kit (bytes C)) (V : Side L)
    {R0 : Kit (bytes C)} {Y : Bytes R0.sys Z} {fill gap lM mid cgap lO lI lC lS dep plc nx g} :
    let w := Wire.std C (fun _ => false) fill gap lM mid cgap lO lI lC lS dep plc nx g
    ∀ {G} (X : Told (framed_is R w) V.par G) (Θ : Closer Bs Ks Kt Yy J X.toReads G Bk) (ρ : Θ.Reader) {r : NRow} (kit : r.Holds) (K0 : r.K = 0) {π ap}
    (built : (framed R w).Built K4 K1 Y r π ap), (∀ id b l, X.typed id b l → ¬ ap id) → ∀ c ∈ crows, ∀ T : ℕ, (T : ℝ) ^ 10 ≤ 2 ^ c.bits → X.Fd ≤ 8 * T →
    let Γ := (X.bare.whole.reading ρ.seals Θ.call).game
    (X.bare.stage1 ρ.seals Θ.call (k := false) (no_node (built.sized kit) K0) fun _ _ _ _ => rfl).flat.Hyp X.Q T (c.W (w.width false)) (c.W (cutBytes V)) →
    Γ.M.law.P Γ.ShortCol ≤ c.ch * T / 2 ^ 127 →
    chance G.μ (up X.p) (fun tr o => X.bare.Broken tr (Θ.seals.v9 (tr ∘ Θ.call) id (X.toReads.whole o))) ≤ ENNReal.ofReal (c.level - 1 / 2 ^ 69) := by
  intro w G X Θ ρ r kit K0 π ap built pay c row T hT fields Γ work short
  exact chance_le (stage1_tied R V X Θ ρ kit K0 built pay c row T hT fields work short)

open WideNodeRig WideNodeRig.Rig
variable {B K' K1 ι E Gc Gs Cs Sp Tg : Type} {C : Car} [Field B] [Field K'] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [Algebra B K']
  [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Fintype B] [Fintype K'] [Fintype ι] [Field K1] [Algebra B K1]
  [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] [Field E] [Algebra E B] [Algebra E C.K] [CharP B 2] [Fintype E] [Fintype Gc]
  [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] {T : Rig B K' C.K ι} {x : Fin (4 * 31 + 3) ↪ C.K}
  {D : Std C} {R0 S : Kit (bytes C)} {hR : R0.h = hB T.sy T.P.p} {r0 : (bytes C).Rec} {p : Plan E B C.K Gc Gs Cs Sp Tg rowP} {k2 kind emb π ap slice}

/-- The bound on supply for the second stage, as a chance against the oracle of note 000005. -/
theorem both {r} (row : r ∈ srows) (h : Both K1 T x D hR r0 p (framed (sizes S k2 kind emb S.slice) D.w) k2 kind emb r π ap)
    (hn : ∀ id, D.node id = false ↔ (kind id).isLeft) (u : Parsed K1 T x D hR r0 p (framed (sizes S k2 kind emb S.slice) D.w) k2 kind emb slice)
    (V : Side L) (G) (X : Told (framed_is (sizes S k2 kind emb slice) D.w) V.par G) (Θ : Closer Bs Ks Kt Yy J X.toReads G Bk) (ρ : Θ.Reader) (N : ℝ) (n : ℕ) :
    (n : ℝ) ^ 10 ≤ 2 ^ r.bits → N ≤ 2 ^ 46 → X.Fd ≤ 8 * n → let Γ := (X.bare.reading ρ.seals Θ.call).game
    (Γ.ledgerGame.use.Hyp X.Q n N (r.W (cutBytes V)) fun k => r.W (D.w.width k)) → Γ.M.law.P Γ.ledgerGame.ShortCol ≤ r.ch * n / 2 ^ 127 →
    chance G.μ (up X.p) (fun tr o => X.bare.Broken tr (Θ.seals.v9 (tr ∘ Θ.call) id o)) ≤ ENNReal.ofReal (r.level - 1 / 2 ^ 69) := by
  intro hT hN fields Γ work short
  exact chance_le (both_tied row h hn u V G X Θ ρ N n hT hN fields work short)

end Games.N000012.Ledger
