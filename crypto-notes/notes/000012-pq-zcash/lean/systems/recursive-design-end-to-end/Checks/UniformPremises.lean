import WalkPrivacy.JoinedInstance
import WalkPrivacy.JoinedUniform
import NodeHiding.SetupInstance
/-! The hypotheses of privacy_joined_uniform hold together, on a toy instance. -/
open Classical
noncomputable section
namespace PremiseChecks
open Reproofs Law MaskedHiding NodeHiding NodeHiding.HidingResults WalkPrivacy WalkPrivacy.WalkResults World
open PrunedLedger (pairsStop tbl Form Nm)
variable {K F Zd Tau Td : Type} [Field K] [Finite K] [Field F] [CharP F 2] [Finite F] [Algebra K F] (Su : Setup K F)
  (b : Module.Basis (Fin 3) K F) (R₀ : Reg K F Bool K F ((K × K) × Option Td) Zd 8) (hn : R₀.n false ≤ R₀.n true)
  (h : Bool → Hsh (Fin 8 → K) (Option (Vw K F)) (Coin F) (Fin n0) K Zd 55 8) (Fn : Td → Tau) (stm : Form → ℕ → K)
  {Wd Dg Seed Sd Tb Key : Type} [Finite Zd] [Finite Tau] [Nonempty Tau] [Finite Td] [Nonempty Td]
  [Finite Wd] [Nonempty Wd] [Finite Dg] [Finite Seed] [Nonempty Seed] [Finite Sd] [Nonempty Sd] [Finite Tb]
  [Finite Key] [Nonempty Key] (N : ℕ) [NeZero N] (H) (R : Rows (Tau × K) Unit Wd Dg Seed Sd Unit Tb Key _ _ 8)
theorem uniform_instance (hZ : Nat.card Zd = 2 ^ 256) (h1 : Nat.card Td = 2 ^ 256) (h2 : Nat.card Tau = 2 ^ 512) :
    let P := PrunedLedger.ToySizeRuns.P; let S := PrunedLedger.ToySizeRuns.S; let Z := PrunedLedger.cZ 99999 90
    let w := {WalkPrivacy.WalkResults.toyW Su b R₀ hn h Fn stm with chk := fun τ m _ => Sound P S H Fn τ m}
    ∃ (x : Bool → Ext 2 _ Tau Td Unit Unit Empty) (prf col prg e₁ e₂ e e' : ℝ),
      w.Terms P S N H (tbl Z).atom R (stray P) prf col prg 0 1 ∧
      (∀ s, w.Priced (N := N) P S H R (tbl Z).atom (stray P) s (x s) 0 0 e₁ e₂) ∧
      w.LedgerU P S N H 8 (PrunedLedger.cQ 90) Z e e' := by
  intro P S Z w
  obtain ⟨-, x, prf, col, prg, e₁, e₂, e, e', t, p, L, -⟩ := joined_instance Su b R₀ hn h Fn stm N H R hZ h1 h2
  have c : ∀ td i D, w.B 8 td i D = pairsStop := fun td i D => prog_lift w (fun _ => .inl ⟨td, rfl⟩) _ _ 5 0 movesCaps le_rfl
  have L' : WalkPrivacy.WalkResults.Ledger P S N H pairsStop (PrunedLedger.cQ 90) Z e e' :=
    c (Classical.arbitrary _) (fun _ => ([], 0, none)) (Classical.arbitrary _) ▸ L _ _ _
  refine ⟨x, prf, col, prg, e₁, e₂, e, (max e' 0 : ℚ), t, p, WalkPrivacy.WalkResults.uniform_of_one P S N H w c
    ⟨L'.1, L'.2.1, fun o s => ?_⟩ (le_max_right _ _)⟩
  obtain ⟨u, a1, a2, a3, a4, a5⟩ := L'.2.2 o s
  exact ⟨u, a1, a2, a3, a4, fun j l => (a5 j l).trans (le_max_left _ _)⟩

/-- strings of 256 and of 512 bits -/
abbrev W4 := Fin 4 → K64
abbrev W8 := Fin 8 → K64
/-- The toy world at |K| = 2^64 and |F| = 2^192, with digests and trapdoors of 256 bits and constants of 512: all hypotheses of
privacy, privacy_uniform, privacy_joined and privacy_joined_uniform hold, for any N, H, 𝖥 and seeding.
No term for the hash or the signer is shown small. -/
theorem closed_instance (n : ℕ) (H : PrunedLedger.Hash ℕ) (Fn : W4 → W8) (stm : Form → ℕ → K64)
    (R : Rows (W8 × K64) Unit W4 W4 W4 W4 Unit W4 W4 (Pads K64 F192 8) (Dr (Mask K64 F192) (Fin n0) K64 55 8) 8) :
    let P := PrunedLedger.ToySizeRuns.P; let S := PrunedLedger.ToySizeRuns.S; let Z := PrunedLedger.cZ 99999 90
    ∃ (Su : Setup K64 F192) (b : _) (R₀ : Reg K64 F192 Bool K64 F192 ((K64 × K64) × Option W4) W4 8) (hn : _) (h : _),
      let Nd := Toy.nodeB b R₀ hn h Fn
      let w := {WalkPrivacy.WalkResults.toyW Su b R₀ hn h Fn stm with chk := fun τ m _ => Sound P S H Fn τ m}
      (P.Ok ∧ S.Correct ∧ 2 ≤ Z + 1 ∧ Nat.card W4 = 2 ^ 256 ∧ Nat.card W8 = 2 ^ 512) ∧
      (w.T = fun τ => at' ((Nd τ).node Su).two true) ∧ (∀ τ, (Nd τ).R.app = branch Toy.app w.Fn τ ∧ (Nd τ).ZSC Su) ∧
      (∀ td i, (w.base td).w (some i) ≠ 0 → ∃ x r, (Nd (w.Fn td)).R.Valid (true, r) x ∧ i = fun _ => simIn td x) ∧
      ∃ (x : Bool → Ext 2 _ W8 W4 Unit Unit Empty) (prf col prg e₁ e₂ : ℝ) (e e' : ℚ) (u u' : ℝ),
        w.Terms P S (n + 1) H (tbl Z).atom R (stray P) prf col prg 0 0 ∧
        w.Terms P S (n + 1) H (tbl Z).atom R (stray P) prf col prg 0 1 ∧
        (∀ s, w.Priced (N := n + 1) P S H R (tbl Z).atom (stray P) s (x s) 0 0 e₁ e₂) ∧
        (∀ td i D, WalkPrivacy.WalkResults.Ledger P S (n + 1) H (w.B 8 td i D) (PrunedLedger.cQ 90) Z e e') ∧
        w.LedgerU P S (n + 1) H 8 (PrunedLedger.cQ 90) Z u u' := by
  intro P S Z
  obtain ⟨Su⟩ := setup_exists
  have : Module.Finite K64 F192 := Module.Finite.of_finite
  have c4 : Nat.card W4 = 2 ^ 256 := by rw [Nat.card_fun, card64, Nat.card_fin, ← pow_mul]
  have c8 : Nat.card W8 = 2 ^ 512 := by rw [Nat.card_fun, card64, Nat.card_fin, ← pow_mul]
  let b := Module.finBasisOfFinrankEq _ _ rank3
  let R₀ : Reg K64 F192 Bool K64 F192 ((K64 × K64) × Option W4) W4 8 :=
    ⟨0, fun _ => [], fun _ => True, fun i => if i then 54 else 42, fun _ => 1, 0, 0, 0, 0, fun _ _ _ _ => True,
      fun _ _ _ _ => True, 0, Prod.fst, 0, by decide, by simp, fun _ p => p, pos_first _⟩
  have hn : R₀.n false ≤ R₀.n true := by decide
  let h : Bool → Hsh (Fin 8 → K64) (Option (Vw K64 F192)) (Coin F192) (Fin n0) K64 W4 55 8 :=
    fun _ => ⟨0, fun _ _ _ _ => ⟨0, 0, none⟩⟩
  obtain ⟨a, c, ⟨_, _, _, t₀⟩, -⟩ := WalkPrivacy.WalkResults.privacy_instance Su b R₀ hn h Fn stm (n + 1) H R
  obtain ⟨q, x, prf, col, prg, e₁, e₂, e, e', t, p, L, -⟩ := joined_instance Su b R₀ hn h Fn stm (n + 1) H R c4 c4 c8
  obtain ⟨-, -, -, -, -, -, u, u', -, -, U⟩ := uniform_instance Su b R₀ hn h Fn stm (n + 1) H R c4 c4 c8
  exact ⟨Su, b, R₀, hn, h, ⟨PrunedLedger.ToySizeRuns.P_ok, PrunedLedger.ToySizeRuns.S_ok,
    by norm_num [Z, PrunedLedger.cZ, PrunedLedger.cB, PrunedLedger.cQ], c4, c8⟩, rfl, a, c, x, prf, col, prg, e₁, e₂, e, e', u, u',
    ⟨t.prf, t.col, t.prg, t.stop, fun s => (q ..).trans_le (t₀.star s)⟩, t, p, L, U⟩
end PremiseChecks
#print axioms PremiseChecks.uniform_instance
#print axioms PremiseChecks.closed_instance
