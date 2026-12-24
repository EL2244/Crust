import Join.MixedNodeSizes
import Join.SheafStubBound
import Join.NoSizeCap
import MainLines.Variants
/-! The two bounds on supply with collisions priced at the widths that the finders compare, for any reader of block proofs that is sound round by round. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame ApprovalProof WitnessLedger WitnessLedger.Real
/-- The number of bytes on which the ledger's wide calls are compared. -/
noncomputable def cutBytes {L : Type} [Field L] (V : Side L) : ℕ := (V.par.cut ⟨zero 64, zero_len _⟩).1.length
theorem cutBytes_eq {L : Type} [Field L] (V : Side L) : cutBytes V = 62 := wd_len _
variable {Bs Ks Kt Yy J L Bk : Type} [Field Ks] [Fintype Ks] [Algebra Seal.F2 Ks] [Field Bs] [Fintype Bs] [Algebra Bs Ks] [Field Kt] [Fintype Kt]
  [Algebra Seal.F2 Kt] [CharP Kt 2] [Fintype Yy] [DecidableEq Yy] [Fintype J] [Field L]
section
variable {S : CompiledLine.Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash} {Z : Reads (F.heads is) P} {G : Spec S} (Θ : Closer Bs Ks Kt Yy J Z G Bk)
/-- A reader for the verifier of Θ: outside bad sets of density 2^-133 after grinding, what it returns for an accepted proof passes. It may fail elsewhere. -/
structure Closer.Reader where
  rd : Θ.seals.O → List (Θ.seals.Pos → Θ.seals.Col) → Shown S → Data F
  safe : Safe Θ.seals.V.ν (1 / 2 ^ 133) (fun o => ∀ y, Θ.seals.has o.1 y → Z.Passes (y.fill (rd o.1 o.2 y))) Θ.seals.π Θ.seals.fmt []
/-- The reader that takes the one table that the first tree names. -/
noncomputable def Closer.table : Θ.Reader := ⟨Θ.seals.rd, Θ.seals.safe⟩
noncomputable abbrev Closer.Reader.seals {Θ : Closer Bs Ks Kt Yy J Z G Bk} (ρ : Θ.Reader) : Seals Z G.A (1 / 2 ^ 133) := {Θ.seals with rd := ρ.rd, safe := ρ.safe}
end
/-- **The first stage.** -/
theorem stage1_tied {C : Car} {B K4 K1 Cp : Type} [Field B] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [IsScalarTower F2 B C.K]
    [Fintype B] [Field K4] [Algebra B K4] [Algebra K4 C.K] [IsScalarTower B K4 C.K] [Fintype K4] [Field K1] [Algebra B K1]
    [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] [Fintype Cp] {Z : Sponge B C.K Cp} (R : Kit (bytes C)) (V : Side L)
    {R0 : Kit (bytes C)} {Y : Bytes R0.sys Z} {fill gap lM mid cgap lO lI lC lS dep plc nx g} :
    let w := Wire.std C (fun _ => false) fill gap lM mid cgap lO lI lC lS dep plc nx g
    ∀ {G} (X : Told (framed_is R w) V.par G) (Θ : Closer Bs Ks Kt Yy J X.toReads G Bk) (ρ : Θ.Reader) {r : NRow} (kit : r.Holds) (K0 : r.K = 0) {π ap}
    (built : (framed R w).Built K4 K1 Y r π ap), (∀ id b l, X.typed id b l → ¬ ap id) → ∀ c ∈ crows, ∀ T : ℕ, (T : ℝ) ^ 10 ≤ 2 ^ c.bits → X.Fd ≤ 8 * T →
    let Γ := (X.bare.whole.reading ρ.seals Θ.call).game
    (X.bare.stage1 ρ.seals Θ.call (k := false) (no_node (built.sized kit) K0) fun _ _ _ _ => rfl).flat.Hyp X.Q T (c.W (w.width false)) (c.W (cutBytes V)) →
    Γ.M.law.P Γ.ShortCol ≤ c.ch * T / 2 ^ 127 →
    X.p.val (fun _ => G.μ) (fun tr o => ind (X.bare.Broken tr (Θ.seals.v9 (tr ∘ Θ.call) id (X.toReads.whole o)))) (fun _ => none) + 1 / 2 ^ 69 ≤ c.level := by
  intro w G X Θ ρ r kit K0 π ap built pay c row T hT fields Γ work
  exact stage1_calls X.bare ρ.seals Θ.beside built.lk kit K0 built pay (fun _ _ _ _ => rfl) row hT fields (cutBytes_eq V ▸ work)
namespace WideNodeRig.Rig
variable {B K' K1 ι E Gc Gs Cs Sp Tg : Type} {C : Car} [Field B] [Field K'] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [Algebra B K']
  [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Fintype B] [Fintype K'] [Fintype ι] [Field K1] [Algebra B K1]
  [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] [Field E] [Algebra E B] [Algebra E C.K] [CharP B 2] [Fintype E] [Fintype Gc]
  [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] {T : Rig B K' C.K ι} {x : Fin (4 * 31 + 3) ↪ C.K}
  {D : Std C} {R0 S : Kit (bytes C)} {hR : R0.h = hB T.sy T.P.p} {r0 : (bytes C).Rec} {p : Plan E B C.K Gc Gs Cs Sp Tg rowP} {k2 kind emb π ap slice}
theorem tied (V : Side L) {r} (row : r ∈ srows) : r.W (cutBytes V) = r.W r.cm ∧ (fun k => r.W (D.w.width k)) = fun k : Bool => bif k then r.W 64 else r.W r.dg := by
  obtain ⟨a, b⟩ := (by decide : ∀ r ∈ srows, r.dg = 60 ∧ r.cm = 62) r row
  rw [cutBytes_eq, a, b]
  exact ⟨rfl, funext fun | true => rfl | false => rfl⟩
/-- **The second stage.** -/
theorem both_tied {r} (row : r ∈ srows) (h : Both K1 T x D hR r0 p (framed (sizes S k2 kind emb S.slice) D.w) k2 kind emb r π ap)
    (hn : ∀ id, D.node id = false ↔ (kind id).isLeft) (u : Parsed K1 T x D hR r0 p (framed (sizes S k2 kind emb S.slice) D.w) k2 kind emb slice)
    (V : Side L) (G) (X : Told (framed_is (sizes S k2 kind emb slice) D.w) V.par G) (Θ : Closer Bs Ks Kt Yy J X.toReads G Bk) (ρ : Θ.Reader) (N : ℝ) (n : ℕ) :
    (n : ℝ) ^ 10 ≤ 2 ^ r.bits → N ≤ 2 ^ 46 → X.Fd ≤ 8 * n → let Γ := (X.bare.reading ρ.seals Θ.call).game
    (Γ.ledgerGame.use.Hyp X.Q n N (r.W (cutBytes V)) fun k => r.W (D.w.width k)) → Γ.M.law.P Γ.ledgerGame.ShortCol ≤ r.ch * n / 2 ^ 127 →
    X.p.val (fun _ => G.μ) (fun tr o => ind (X.bare.Broken tr (Θ.seals.v9 (tr ∘ Θ.call) id o))) (fun _ => none) + 1 / 2 ^ 69 ≤ r.level := by
  intro hT hN fields Γ w
  have b := h.built_of (bytesB T.sy T.P.p D R0 hR) u
  exact sealed_calls X.bare ρ.seals Θ.beside b.lk (srows_sealed r row) b
    (std_widths _ hn r le_rfl ⟨(srows_sealed r row).holds.W0 _, (srows_sealed r row).holds.W0 _⟩) hT hN fields
    ((congrArg₂ (Γ.ledgerGame.use.Hyp X.Q n N) (tied (D := D) V row).1 (tied (D := D) V row).2).mp w)
/-- **The second stage at 2^111 with no bound on the number of items**: at most 8 are needed for each query. -/
theorem both_unsized (h : Both K1 T x D hR r0 p (framed (sizes S k2 kind emb S.slice) D.w) k2 kind emb s35_60_1a π ap)
    (hn : ∀ id, D.node id = false ↔ (kind id).isLeft) (u : Parsed K1 T x D hR r0 p (framed (sizes S k2 kind emb S.slice) D.w) k2 kind emb slice)
    (V : Side L) (G) (X : Told (framed_is (sizes S k2 kind emb slice) D.w) V.par G) (Θ : Closer Bs Ks Kt Yy J X.toReads G Bk) (ρ : Θ.Reader) (n : ℕ) :
    n ≤ 2 ^ 111 → X.Q ≤ n → X.Fd ≤ 8 * n → let Γ := (X.bare.reading ρ.seals Θ.call).game
    ((∀ H, (#(Γ.M.Need H) : ℝ) ≤ 8 * n) → Γ.ledgerGame.use.Hyp X.Q n (8 * n) (s35_60_1a.W (cutBytes V)) fun k => s35_60_1a.W (D.w.width k)) →
    Γ.M.law.P Γ.ledgerGame.ShortCol ≤ n / 2 ^ 127 →
    X.p.val (fun _ => G.μ) (fun tr o => ind (X.bare.Broken tr (Θ.seals.v9 (tr ∘ Θ.call) id o))) (fun _ => none) + 1 / 2 ^ 69 ≤ 1 / 2 := by
  intro hT QT fields Γ work names
  have row : s35_60_1a ∈ srows := .head _
  have k := (srows_sealed _ row).holds
  have b := h.built_of (bytesB T.sy T.P.p D R0 hR) u
  have s8 : ∀ id, #((framed (sizes S k2 kind emb slice) D.w).slots id) ≤ 8 := fun id => by
    rcases b.types id with ⟨-, _, _, q⟩ | ⟨-, _, q⟩ | ⟨_, q⟩ | ⟨_, q⟩
    exacts [q.par.2.2.2, q.par.2.2.trans (by decide), q.par.2.2.2.trans (by decide), q.par.2.2.2.trans (by decide)]
  have w := (congrArg₂ (Γ.ledgerGame.use.Hyp X.Q n (8 * n)) (tied (D := D) V row).1 (tied (D := D) V row).2).mp
    (work fun H => by exact_mod_cast (Γ.M.need_card Γ.run.budget s8 H).trans (Nat.mul_le_mul_left 8 QT))
  have a := sealed_uncapped Γ ρ.seals b.lk b (std_widths _ hn _ le_rfl ⟨k.W0 _, k.W0 _⟩) hT
    (by have : (n : ℝ) ≤ 2 ^ 111 := by exact_mod_cast hT
        linarith) ((X.bare.lazy ρ.seals Θ.call Θ.beside).mono QT) w names
  have c : _ ≤ _ + (X.Q : ℝ) * ((X.Fd + X.Q : ℕ) / Fintype.card C.Link) :=
    (Wp.val_track X.bare.X.μ _ (fun tr o => ind (X.bare.Broken tr o)) X.p _).ge.trans (X.bare.reading ρ.seals Θ.call).real
  simp only [X.bare.broken_read ρ.seals] at c
  have e : Γ.M.law.P (fun H => Γ.ledgerGame.Acc H ∧ Γ.ledgerGame.Three H) ≤ Γ.M.law.P Γ.ledgerGame.use.Win :=
    Law.P_mono _ fun _ y => ⟨y.1, id, .inl y.2⟩
  have q : (X.Q : ℝ) ≤ n + 1 := by exact_mod_cast (by omega : X.Q ≤ n + 1)
  have f : ((X.Fd + X.Q : ℕ) : ℝ) ≤ 9 * (n + 1) := by exact_mod_cast (by omega : X.Fd + X.Q ≤ 9 * (n + 1))
  have lk : (2 : ℝ) ^ 256 ≤ Fintype.card C.Link := by exact_mod_cast b.lk
  have d : (X.Q : ℝ) * ((X.Fd + X.Q : ℕ) / Fintype.card C.Link) ≤ (n + 1) * (9 * (n + 1) / 2 ^ 256) := by gcongr
  exact le_trans (add_le_add (c.trans (add_le_add e d)) le_rfl) (by
    linarith [show (n + 1 : ℝ) * (9 * (n + 1) / 2 ^ 256) = 9 * (n + 1) ^ 2 / 2 ^ 256 by ring])
end WideNodeRig.Rig
end LoggedLedger
