import NodeHiding.ByteGameHops
import NodeHiding.NodeBounds
import Ledger.FixedHashStatements
/-! ledger_priv.  The ledger facts come from fixed_hash_full, for chains in which each form is recorded or is no splice. -/
open Classical
noncomputable section
namespace NodeHiding.HidingResults
open Reproofs Law MaskedHiding NodeHiding World
open PrunedLedger (Params Scheme Hash Adv2 Nm tbl)
variable {U Q : ℕ} (P : Params) (S : Scheme ℕ) (N : ℕ) (H : Hash ℕ)

open PrunedLedger KeyedHops Hide in
/-- the premises of fixed_hash_full for the program A: counts, PRF and preimage bounds -/
def Ledger (A : Adv2 U) (Q Z : ℕ) (e e' : ℚ) : Prop := 0 ≤ e ∧ ∃ used : Nm Z → Bool,
  (keyList Z).countP used ≤ Z ∧ (∀ s, A.Keeps Past.Admitted s ⟨[], [], [], false⟩) ∧
  (∀ s, (gameOne H (play' P S (A.side P s)) .init [] []).Cap Z []) ∧
  (∀ s K, (gameG P S H Z (A.side P s)).Count K Q Z (2 * Q * Z)) ∧
  (∀ s b K T, K :: T <:+ keyList Z →
    if used K then redAdv N H keyPos T K (vacant K.1) ((gameG P S H Z (A.side P s)).pg b) ≤ e
    else (((gameG P S H Z (A.side P s)).pg b).q H keyPos T K).NoUse) ∧
  ∀ s, ∀ j < Z, avg N (fun y => (gameG P S H Z (A.side P s)).find H N y (some j)) ≤ e'

/-- Y halts at splices, on 𝒢 or on 𝒢₁; X at unrecorded forms, on 𝒢; the weakest forms; Y beside mints -/
inductive Premise : Halt U → Halt U → Prop
  | Y : Premise splice never | Y₁ : Premise never splice | X : Premise (unrec P) never
  | YX : Premise (both P) never | YX₁ : Premise never (both P)
  | YM : Premise spliceM never | YM₁ : Premise never spliceM

/-- each premise halts at every unrecorded splice -/
theorem Premise.covers {g₀ g₁ : Halt U} (y : Premise P g₀ g₁) : (g₀.or g₁).Covers P := fun _ _ _ _ h => by
  cases y; exacts [.inl h.1, .inr h.1, .inl h.2, .inl h, .inr h, .inl ⟨h.1, fun c => h.2 (.inr c)⟩,
      .inr ⟨h.1, fun c => h.2 (.inr c)⟩]

/-- Agree asks of a chain only the public rules -/
theorem agree_rules (R : PrunedLedger.Rec U) (cm) (l : List PrunedLedger.Chain) (h : ∀ ch ∈ l, PrunedLedger.RulesM P ch) :
    ∃ B, ∀ ch ∈ l, PrunedLedger.Mined P R cm B ch := by
  let f := fun Y : PrunedLedger.Form => ⟨0, 0, 0, Y.cms, 0, [], none, none⟩ :: (List.range Y.eff.c).map (Y.inst P 0)
  refine ⟨⟨l.flatMap fun ch => (PrunedLedger.forms ch).flatMap fun x => f x.2, []⟩, fun ch m => ⟨h ch m, fun x hx => .inl ?_⟩⟩
  have k : ∀ i ∈ f x.2, i ∈ l.flatMap fun ch => (PrunedLedger.forms ch).flatMap fun x => f x.2 := fun i hi =>
    List.mem_flatMap.2 ⟨ch, m, List.mem_flatMap.2 ⟨x, hx, hi⟩⟩
  by_cases c : x.2.pairs = []
  · exact .inr ⟨c, _, k _ (.head _), rfl⟩
  · exact .inl ⟨c, fun j hj => ⟨_, k _ (.tail _ (List.mem_map_of_mem (List.mem_range.2 hj))), rfl⟩⟩

variable [NeZero N] {Tau Td Ξ Bk St X Str Os Wd Dg Seed Sd Tb Key : Type}
  [Finite Tau] [Nonempty Tau] [Finite Td] [Nonempty Td] [Finite St] [Finite X] [Finite Str] [Finite Wd] [Nonempty Wd]
  [Finite Dg] [Finite Seed] [Nonempty Seed] [Finite Sd] [Nonempty Sd] [Finite Os] [Finite Tb] [Finite Key] [Nonempty Key]
  {g₀ g₁ : Halt U} {prf col prg stop star : ℝ} {Q' Z : ℕ}
section
variable {cap : ℕ} {In D₁ D₂ Pt Rc Ob : Type} [Finite D₁] [Nonempty D₁] [Finite D₂] [Nonempty D₂]
  (w : World U Q Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob) (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap)

/-- in Terms.star one summand is 0; and 𝒢 ends with a bit -/
theorem never_halts (atom : ℕ → Nm Z) (s) : w.pr0 P S N H atom R never s none = 0 ∧
    w.pr1 P S N H atom cap never s none = 0 ∧
    w.pr0 P S N H atom R never s (some false) = 1 - w.pr0 P S N H atom R never s (some true) :=
  ⟨(w.never_zero P S N H atom R s).1, (w.never_zero P S N H atom R s).2, w.pr0_not P S N H atom R s⟩

/-- under Premise.X: ε* is δ plus the chance of a halt while τ has no preimage (ℰ fails, or its derivation is short) -/
theorem ledger_priv_split (h1 : Nat.card Td = 2 ^ 256) (h2 : Nat.card Tau = 2 ^ 512) (atom : ℕ → Nm Z) (g s) :
    w.pr0 P S N H atom R g s none ≤ δ + (unif Tau).E fun τ => if ∃ td, w.Fn td = τ then 0
      else ((w.side P S N H atom cap (ret τ) g s none).real R w.att).w true := by
  have e : (w.side P S N H atom cap (unif Tau) g s none).real R w.att
      = (unif Tau).bind fun τ => (w.side P S N H atom cap (ret τ) g s none).real R w.att := ext_E fun f => by
    simp only [Side.real, side, draw, E_bind, E_ret, E_map]; exact E_comm ..
  rw [pr0, e, w_bind]
  refine le_trans ?_ (add_le_add (sim_branch_range w.Fn h1 h2) le_rfl)
  rw [Pr, ← E_add]
  refine E_mono _ fun τ => ?_
  split_ifs
  · rw [add_zero, w_eq]; exact E_le _ fun a => by split_ifs <;> norm_num
  · rw [zero_add]

/-- for any provers with the two levels; e, e' may depend on ℬ's coins -/
theorem ledger_priv_generic (hP : P.Ok) (hS : S.Correct) {δ₁ δ₂ : ℝ} (h₁ : 0 ≤ δ₁) (h₂ : 0 ≤ δ₂) (hid : w.Hides δ₁ δ₂)
    (y : Premise P g₀ g₁) (t : w.Terms P S N H (tbl Z).atom R g₀ g₁ prf col prg stop star) (e e' : _ → _ → _ → ℚ)
    (L : ∀ td i F, (w.base td).w (some i) ≠ 0 → Ledger P S N H (w.B cap td i F) Q' Z (e td i F) (e' td i F)) :
    |w.pr0 P S N H (tbl Z).atom R never false (some true) - w.pr0 P S N H (tbl Z).atom R never true (some true)|
      ≤ w.mean cap (fun td i F => 2 * Z * (e td i F + e' td i F + 3 * Q' / N))
        + 2 * (prf + col + prg + √(2 * ((Q * cap : ℕ) * (δ₁ + δ₂))) + stop + star) := by
  refine w.ledger_privacy P S N H _ R h₁ h₂ hid (y.covers P) t _ fun td i F h => ?_
  · obtain ⟨a, u, b, c, d, f, g, k⟩ := L td i F h
    refine (Rat.cast_le.mpr (PrunedLedger.LedgerResults.fixed_hash_full hP hS (NeZero.pos N) H _ a u b c d f g k)).trans (le_of_eq ?_)
    push_cast; rfl
end

/-- the steps of one id -/
def at' {Id Rt In D₁ D₂ Pt Rc Ob : Type} (T : Two (Id × Rt) In D₁ D₂ Pt Rc Ob) (i : Id) : Two Rt In D₁ D₂ Pt Rc Ob :=
  ⟨fun r => T.Valid (i, r), fun r => T.pt (i, r), fun r => T.att (i, r), fun r => T.res (i, r)⟩

variable {K F Id Pf Dt Zd As : Type} [Field K] [Finite K] [Finite Zd] [Field F] [CharP F 2] [Finite F] [Algebra K F]
/-- ledger_priv, for nodes that prove with the IOP; Q releases, 8 Q attempts -/
theorem ledger_priv (hP : P.Ok) (hS : S.Correct) (Su : Setup K F) (hZ : Nat.card Zd = 2 ^ 256)
    (Nd : Tau → NodeFormat K F Id St Pf (Dt × Option Td) Zd As 8) (rl : Id)
    (w : World U Q Tau Td Ξ Bk St _ X Str Os _ _ _ _ _) (hT : w.T = fun τ => at' ((Nd τ).node Su).two rl)
    (app : Tau → _) (hR : ∀ τ, (Nd τ).R.app = branch (app τ) w.Fn τ) (zsc : ∀ td, (Nd (w.Fn td)).ZSC Su)
    (hb : ∀ td i, (w.base td).w (some i) ≠ 0 → ∃ b r, (Nd (w.Fn td)).R.Valid (rl, r) b ∧ i = fun _ => simIn td b)
    (R : Rows X Str Wd Dg Seed Sd Os Tb Key _ _ 8) (y : Premise P g₀ g₁)
    (t : w.Terms P S N H (tbl Z).atom R g₀ g₁ prf col prg stop star) (e e' : _ → _ → _ → ℚ)
    (L : ∀ td i F, (w.base td).w (some i) ≠ 0 → Ledger P S N H (w.B 8 td i F) Q' Z (e td i F) (e' td i F)) :
    |w.pr0 P S N H (tbl Z).atom R never false (some true) - w.pr0 P S N H (tbl Z).atom R never true (some true)|
      ≤ w.mean 8 (fun td i F => 2 * Z * (e td i F + e' td i F + 3 * Q' / N))
        + 2 * (prf + col + prg + ε (8 * Q) + stop + star) := by
  have d : 0 ≤ δ := by unfold δ; positivity
  refine (ledger_priv_generic P S N H w R hP hS d (δ₂ := n0 * δ) (by positivity) ⟨fun td => ?_, fun td i h r => ?_⟩
    y t e e' L).trans (le_of_eq ?_)
  · obtain ⟨L, o⟩ := wi_two_levels (words_card Su) hZ (Nat.card_fin _) _ (node_premises Su (zsc td))
    rw [hT]
    exact ⟨_, _, fun r => o.point (rl, r), fun r => o.proof (rl, r)⟩
  · obtain ⟨b, r', v, rfl⟩ := hb td i h
    rw [hT]
    exact sim_valid w.Fn (hR _) (ids := {rl}) (base := fun _ => b) (fun _ m => ⟨r', m ▸ v⟩) rfl r
  · rw [ε, show 2 * (((Q * 8 : ℕ) : ℝ) * (δ + n0 * δ)) = 2 * (8 * Q) * (n0 + 1) * δ by push_cast; ring]
end NodeHiding.HidingResults
