import WalkPrivacy.PrivacyJoined
import WalkPrivacy.PrivacyInstance
import WalkPrivacy.WitnessByteChecks
/-! privacy with stray_forms: an instance of all premises together, with a sound Check. -/
open Classical
noncomputable section
namespace WalkPrivacy.WalkResults
open Reproofs Law MaskedHiding NodeHiding NodeHiding.HidingResults WalkPrivacy World
open PrunedLedger (pairsStop tbl Form Nm)

/-- released forms have witnesses, so a sound Check need not refuse them -/
theorem released_wits {U P S s} {E : PrunedLedger.Env U ℕ} {R h} (hP : P.Ok) (hS : S.Correct)
    (hk : ∀ a, (E.K a).avk = S.pub (PrunedLedger.sigKey E.H (E.sk a))) (r : Reach P S s E R h) :
    ∀ y ∈ R.rels, ∃ W : PrunedLedger.WForm, W.toForm = y.2 ∧ Wits P S E.H W := fun _ => rel_wits hP hS hk (r.iv hP)

variable {K F Zd Tau Td : Type} [Field K] [Finite K] [Field F] [CharP F 2] [Finite F] [Algebra K F] (Su : Setup K F)
  (b : Module.Basis (Fin 3) K F) (R₀ : Reg K F Bool K F ((K × K) × Option Td) Zd 8) (hn : R₀.n false ≤ R₀.n true)
  (h : Bool → Hsh (Fin 8 → K) (Option (Vw K F)) (Coin F) (Fin n0) K Zd 55 8) (Fn : Td → Tau) (stm : Form → ℕ → K)
  {Wd Dg Seed Sd Tb Key : Type} [Finite Zd] [Finite Tau] [Nonempty Tau] [Finite Td] [Nonempty Td]
  [Finite Wd] [Nonempty Wd] [Finite Dg] [Finite Seed] [Nonempty Seed] [Finite Sd] [Nonempty Sd] [Finite Tb]
  [Finite Key] [Nonempty Key] (N : ℕ) [NeZero N] (H) (R : Rows (Tau × K) Unit Wd Dg Seed Sd Unit Tb Key _ _ 8)

/-- The toy world of privacy_instance, with `Sound` as its Check.  It refuses no pair of this adversary, all premises hold with
P_stop, failure and break 0, and privacy_joined applies.  No other term is shown small, and dec has no time bound. -/
theorem joined_instance (hZ : Nat.card Zd = 2 ^ 256) (h1 : Nat.card Td = 2 ^ 256) (h2 : Nat.card Tau = 2 ^ 512) :
    let P := PrunedLedger.ToySizeRuns.P; let S := PrunedLedger.ToySizeRuns.S; let Z := PrunedLedger.cZ 99999 90
    let w₀ := toyW Su b R₀ hn h Fn stm
    let w := {w₀ with chk := fun τ m _ => Sound P S H Fn τ m}
    let p := fun s => w.pr0 P S N H (tbl Z).atom R False none' s (End.is true)
    (∀ hv g s v, w.pr0 P S N H (tbl Z).atom R hv g s v = w₀.pr0 P S N H (tbl Z).atom R hv g s v) ∧
    ∃ (x : Bool → Ext 2 _ Tau Td Unit Unit Empty) (prf col prg e₁ e₂ : ℝ) (e e' : ℚ),
      w.Terms P S N H (tbl Z).atom R (stray P) prf col prg 0 1 ∧
      (∀ s, w.Priced (N := N) P S H R (tbl Z).atom (stray P) s (x s) 0 0 e₁ e₂) ∧
      (∀ td i D, Ledger P S N H (w.B 8 td i D) (PrunedLedger.cQ 90) Z e e') ∧
      |p false - p true| ≤ 2 * Z * (e + e' + 3 * PrunedLedger.cQ 90 / N) + 2 * (prf + col + prg + ε 40 + δ + 2 * (e₁ + e₂)) := by
  intro P S Z w₀ w p
  obtain ⟨a, c, ⟨prf, col, prg, t⟩, -, e, e', L⟩ := privacy_instance Su b R₀ hn h Fn stm N H R
  have sd : ∀ μ hv g s v, w.side P S N H (tbl Z).atom 8 μ hv g s v = w₀.side P S N H (tbl Z).atom 8 μ hv g s v :=
    side_chk w₀ PrunedLedger.ToySizeRuns.P_ok PrunedLedger.ToySizeRuns.S_ok (fun _ _ => trivial) pairsStop (fun _ => rfl) onlyCaps
  have q : ∀ hv g s v, w.pr0 P S N H (tbl Z).atom R hv g s v = w₀.pr0 P S N H (tbl Z).atom R hv g s v :=
    fun hv g s v => by rw [pr0, sd]; rfl
  have hU : 2 ≤ Z + 1 := by norm_num [Z, PrunedLedger.cZ, PrunedLedger.cB, PrunedLedger.cQ]
  have t' : w.Terms P S N H (tbl Z).atom R (stray P) prf col prg 0 1 :=
    ⟨fun s b => by rw [sd]; exact t.prf s b, fun s b => by rw [sd]; exact t.col s b,
      fun s b => by simp only [sd]; exact t.prg s b, fun s => by rw [q]; exact t.stop s,
      fun s => by rw [q]; exact (t.star s).trans zero_le_one⟩
  choose x xr xf using fun s => ext_sound (N := N) (g := stray P) P S H w R (tbl Z).atom s PrunedLedger.ToySizeRuns.P_ok fun _ _ _ => id
  obtain ⟨e₁, b1⟩ := Finite.exists_le fun y : Bool × Fin 2 => w.euf P S H R (tbl Z).atom (stray P) y.1 (x y.1) y.2
  obtain ⟨e₂, b2⟩ := Finite.exists_le fun y : Bool × Fin 2 => w.kprf P S H R (tbl Z).atom (stray P) y.1 (x y.1) y.2
  have pr : ∀ s, w.Priced (N := N) P S H R (tbl Z).atom (stray P) s (x s) 0 0 e₁ e₂ := fun s => by
    refine ⟨xr s, by simp only [chance, avgC, Pr, xf, if_false, E_const, le_refl], ?_, fun i => b1 (s, i), fun i => b2 (s, i)⟩
    refine le_trans ?_ ((machine_is_game P S H w R _ s PrunedLedger.ToySizeRuns.P_ok (seeds_apart hU) _).ge.trans ((q ..).trans_le (t.star s)))
    refine E_mono _ fun ω => E_mono _ fun κ => Pr_le _ fun sk ⟨y, u, _⟩ => ?_
    show (w.ends P S H R (tbl Z).atom (stray P) s (ω, κ) sk).1.isFound = true
    revert u
    generalize (w.ends P S H R (tbl Z).atom (stray P) s (ω, κ) sk).1 = z
    intro u
    cases z <;> first | rfl | cases u
  have L' : ∀ td i D, Ledger P S N H (w.B 8 td i D) (PrunedLedger.cQ 90) Z e e' := fun td i D => by
    rw [show w.B 8 td i D = pairsStop from prog_lift w (fun _ => .inl ⟨td, rfl⟩) _ _ 5 0 movesCaps le_rfl]; exact L
  refine ⟨q, x, prf, col, prg, e₁, e₂, e, e', t', pr, L', (privacy_joined P S N H PrunedLedger.ToySizeRuns.P_ok hU h1 h2 x PrunedLedger.ToySizeRuns.S_ok Su hZ
    _ true w rfl (fun _ => Toy.app) (fun τ => (a τ).1) (fun td => (a _).2) c R t' pr (fun _ _ _ => e) (fun _ _ _ => e')
    fun td i D _ => L' td i D).trans (le_of_eq ?_)⟩
  simp only [World.mean, w, w₀, toyW, E_ret, Option.elim_some, E_const, add_zero, zero_add]
  norm_num
  ring
end WalkPrivacy.WalkResults
