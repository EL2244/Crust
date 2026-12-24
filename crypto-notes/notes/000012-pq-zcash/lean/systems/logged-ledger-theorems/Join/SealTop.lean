import Join.SealList
import Join.SealFormatCalls
import Join.SealRows
import Join.SealPress
/-! sealed_told and sealed_spec with the seal inside: the seal test on the calls of the seal's formats; no premise on readers. -/
open Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine WitnessLedger WitnessLedger.Real LoggedLedger.Frame
variable {Bs Ks K' Yy J : Type} [Field Ks] [Fintype Ks] [Algebra Seal.F2 Ks] [Field Bs] [Fintype Bs] [Algebra Bs Ks] [Field K'] [Fintype K']
  [Algebra Seal.F2 K'] [CharP K' 2] [Fintype Yy] [DecidableEq Yy] [Fintype J]
section
variable {S : Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash}
variable (Bs Ks K' Yy J) in
/-- The seal on the oracle of the specified calls: types; step 0 as any one-to-one nested term of the list; its calls among those that the validator's tests
never make; any parsers; coins with their ground bits. Columns are lists of blocks Bk, messages lists of words Wd. -/
structure Closer (Z : Reads (F.heads is) P) (G : Spec S) (Bk : Type) extends Types Ks Bs K' Yy J ℕ (List Bk) Z where
  (Lb Wd : Type)
  d0 : Data F
  tm : toTypes.Sh → Tm3 Lb
  it : Function.Injective tm
  role : Sq Lb Wd Bk S.Link ↪ G.Lb
  fmt : (toTypes.lists d0).ver.Format (Option toTypes.Sh × List Wd) G.A
  grinds : ∀ x, Grinds G.μ _ (fmt.2 x) ((toTypes.lists d0).bits x)
namespace Closer
variable {Z : Reads (F.heads is) P} {G : Spec S} {Bk : Type} (Θ : Closer Bs Ks K' Yy J Z G Bk)
noncomputable def seals : Seals Z G.A (1 / 2 ^ 133) := (Θ.lists Θ.d0).seals
  (Sq.wires Θ.Wd Bk Θ.it G.μ G.lk fun k => ((G.unif fun x => ind (x = k)).trans (Law.P_uniform_eq k)).le) Θ.fmt Θ.grinds
def call (w : Θ.seals.V.W) : G.W := .other (Θ.role w)
theorem beside : G.calls.Beside Θ.seals.V Θ.call := ⟨fun _ _ e => Θ.role.injective (Wq.other.inj e), fun _ => rfl, nofun⟩
end Closer
end
variable {C : Car} {B K4 K1 Cp : Type} [Field B] [Algebra NodeRounds.F2 B] [Algebra NodeRounds.F2 C.K] [Algebra B C.K] [IsScalarTower NodeRounds.F2 B C.K]
  [Fintype B] [Field K4] [Algebra B K4] [Algebra K4 C.K] [IsScalarTower B K4 C.K] [Fintype K4] [Field K1] [Algebra B K1]
  [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] [Fintype Cp] {Z : Sponge B C.K Cp}
/-- Any format of digests and ledger parameters. X.Q ≤ T (in work) counts ALL calls, to G and to G'. -/
theorem sealed_told {R R0 : Kit C} {F : Fmt R.sys} {is : F.Is} {P : Par R.sys.Hash} {Y : Bytes R0.sys Z} {G} (X : Told is P G)
    {Bk} (Θ : Closer Bs Ks K' Yy J X.toReads G Bk) {r : NRow} (row : r ∈ srows) {π ap} (built : R.Built K4 K1 Y r π ap)
    {Ws N : ℝ} {Wd} (widths : R.Widths (F.heads is) r Ws Wd) {T : ℕ} (hT : (T : ℝ) ^ 10 ≤ 2 ^ r.bits) (hN : N ≤ 2 ^ 46)
    (fields : X.Fd ≤ 8 * T) : let Γ := (X.bare.reading Θ.seals Θ.call).game
    Γ.ledgerGame.use.Hyp X.Q T N Ws Wd → Γ.M.law.P Γ.ledgerGame.ShortCol ≤ r.ch * T / 2 ^ 127 →
    X.p.val (fun _ => G.μ) (fun tr o => ind (X.bare.Broken tr (Θ.seals.v9 (tr ∘ Θ.call) id o))) (fun _ => none) + 1 / 2 ^ 69 ≤ r.level :=
  sealed_calls X.bare Θ.seals Θ.beside built.lk (srows_sealed r row) built widths hT hN fields
variable {L : Type} [Field L] (R : Kit (bytes C)) (V : Side L) {R0 : Kit (bytes C)} {Y : Bytes R0.sys Z}
/-- On bytes: the byte format of digests, the ledger on bytes, cuts 60, 64, 62. -/
theorem sealed_spec {node fill gap lM mid cgap lO lI lC lS dep plc nx g} (hn : ∀ id, node id = false ↔ R.leaf id)
    {G} (X : Told (framed_is R (Wire.std C node fill gap lM mid cgap lO lI lC lS dep plc nx g)) V.par G)
    {Bk} (Θ : Closer Bs Ks K' Yy J X.toReads G Bk) {r : NRow} (row : r ∈ srows) {π ap}
    (built : (framed R (Wire.std C node fill gap lM mid cgap lO lI lC lS dep plc nx g)).Built K4 K1 Y r π ap)
    {N : ℝ} {T : ℕ} (hT : (T : ℝ) ^ 10 ≤ 2 ^ r.bits) (hN : N ≤ 2 ^ 46) (fields : X.Fd ≤ 8 * T) :
    let Γ := (X.bare.reading Θ.seals Θ.call).game
    (Γ.ledgerGame.use.Hyp X.Q T N (r.W r.cm) fun k : Bool => bif k then r.W 64 else r.W r.dg) → Γ.M.law.P Γ.ledgerGame.ShortCol ≤ r.ch * T / 2 ^ 127 →
    X.p.val (fun _ => G.μ) (fun tr o => ind (X.bare.Broken tr (Θ.seals.v9 (tr ∘ Θ.call) id o))) (fun _ => none) + 1 / 2 ^ 69 ≤ r.level :=
  sealed_told X Θ row built (std_widths R hn r le_rfl ⟨(srows_sealed r row).holds.W0 _, (srows_sealed r row).holds.W0 _⟩) hT hN fields
end LoggedLedger
