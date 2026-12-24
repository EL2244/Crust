import NodeHiding.FamilyFoldBounds
import NodeHiding.IdenticalUntilBad
/-! unlink_requests and sim_branch for any family of proofs with Hid'. -/
open Finset Classical
noncomputable section
namespace NodeHiding.HidingResults
open Reproofs Law NodeHiding
variable {K F Id Rt Pf Dt Z As W Ω Msg C J : Type} [Field K] [Finite K] [Finite Z] [Field F] [CharP F 2] [Finite F]
  [Fintype J] [Finite Ω] [Nonempty Ω] (hK : Nat.card K = 2 ^ 64) (hZ : Nat.card Z = 2 ^ 256) (hJ : Nat.card J = n0) {a : ℕ}

section
variable (N : Node K F Id Rt Pf Dt Z As W Ω Msg C J a 8) (h : N.Prem)
include hK hZ hJ h
/-- st q: id and root computed from list and anchor; op b q: the operation on side b -/
theorem unlink_requests {Req Ob Ans : Type} (A : Adversary Req Ans) (st : Req → Id × Rt)
    (op : Bool → Req → Op Ob (Inp Id Rt F Pf Dt)) (ok : ∀ b q, (op b q).Ok (N.R.Valid (st q)))
    (bad : Bool → Req → Law Ans) (rel) (cap n Q : ℕ) :
    let g := fun b => releases A (fun q => (op b q).run) (bad b) (fun q => N.two.one (st q))
      (fun q => N.two.res (st q)) rel cap n Q
    let P := fun b => (g b).Pr fun o => o.2.2 = true
    adv ((g false).map Prod.fst) ((g true).map Prod.fst) ≤ ε Q + P false + P true := by
  intro g P
  obtain ⟨D, hD⟩ := wi_step_law hK hZ hJ N h
  have s := fun b => releases_side A (fun q => (op b q).run) (bad b) (fun q => N.two.one (st q))
    (fun q => N.two.res (st q)) rel (fun q => D (st q)) (by unfold δ; positivity)
    (fun q i e => (hD _ _ ((op b q).run_ok (ok b q) i e)).dv) cap n Q
  refine (adv_tri _ _ _).trans ((add_le_add (s false) (s true)).trans (le_of_eq ?_))
  rw [show ε Q = √(2 * (Q * ((n0 + 1) * δ))) by unfold ε; ring_nf, ← two_sqrt]
  ring

/-- the input holds the child; ν is any joint law of its maker's coins and history -/
theorem unlink_remask : ∃ D : Id × Rt → Law _, ∀ {H : Type} (ν : Law H) (inp : H → _) st,
    (∀ x, N.R.Valid st (inp x)) → KLle (ν.bind fun x => (N.two.step 8 st (inp x)).map fun o => (x, o.2))
      (ν.bind fun x => (D st).map fun o => (x, o)) (8 * (n0 + 1) * δ) := by
  obtain ⟨D, hD⟩ := wi_step_law hK hZ hJ N h
  refine ⟨fun st => (retry (D st) (N.two.res st) 8).map Prod.snd, fun ν inp st v => DV.kl ?_⟩
  simp only [Reproofs.map_map]
  refine (DV.bindR ν fun x _ => ((retry_dv (hD st _ (v x)).dv (N.two.res st) 8).mono
    (mul_le_mul_of_nonneg_right (retry_len _ _ _) (hD st _ (v x)).dv.nonneg)).map _).mono (le_of_eq ?_)
  rw [E_const]; push_cast; ring
end

variable {Td Tau : Type} (Fn : Td → Tau)
theorem sim_branch_range [Finite Td] [Finite Tau] [Nonempty Tau] (h1 : Nat.card Td = 2 ^ 256) (h2 : Nat.card Tau = 2 ^ 512) :
    ((unif Tau).Pr fun τ => ∃ td, Fn td = τ) ≤ δ := by
  refine (range_le Fn).trans (le_of_eq ?_)
  rw [h1, h2, δ]
  set_option exponentiation.threshold 600 in norm_num

/-- requests: a valid input for an id that has a base -/
abbrev Ask {e : ℕ} (R : Reg K F Id Rt Pf Dt Z e) (ids : Set Id) :=
  {q : (Id × Rt) × Inp Id Rt F Pf Dt // R.Valid q.1 q.2 ∧ q.1.1 ∈ ids}
def Bases {e : ℕ} (R : Reg K F Id Rt Pf Dt Z e) (ids : Set Id) (base : Id → Inp Id Rt F Pf Dt) : Prop :=
  ∀ i ∈ ids, ∃ r, R.Valid (i, r) (base i)

omit [Finite K] [Finite Z] [CharP F 2] [Finite F] in
/-- the base input with td is valid for every root -/
theorem sim_valid {e : ℕ} {R : Reg K F Id Rt Pf (Dt × Option Td) Z e} {app td} (hR : R.app = branch app Fn (Fn td))
    {ids base} (hb : Bases R ids base) {i} (hi : i ∈ ids) (r) : R.Valid (i, r) (simIn td (base i)) := by
  obtain ⟨r', v⟩ := hb i hi
  refine ⟨v.1, v.2.1, ?_⟩
  have := v.2.2
  rw [hR] at this ⊢
  refine ⟨rfl, ?_⟩
  unfold branch at this
  rcases e : (base i).2.2 with _ | s <;> rw [e] at this
  exacts [⟨_, this⟩, this.2]

variable (N : Tau → Node K F Id Rt Pf (Dt × Option Td) Z As W Ω Msg C J a 8) (app : Tau → _)
  (hR : ∀ τ, (N τ).R.app = branch (app τ) Fn τ) (ids : Set Id) (cap n Q : ℕ)

/-- steps on the inputs asked, and Sim, which reads id and root only -/
def realG (τ) (A : Adversary (Ask (N τ).R ids) _) :=
  stepG A (fun q => (N τ).two.one q.1.1 q.1.2) (fun q => (N τ).two.res q.1.1) cap n Q
def simG (td) (base : Id → _) (A : Adversary (Ask (N (Fn td)).R ids) _) :=
  stepG A (fun q => (N (Fn td)).two.one q.1.1 (simIn td (base q.1.1.1))) (fun q => (N (Fn td)).two.res q.1.1) cap n Q

include hK hZ hJ hR
theorem sim_branch_steps (td) (h : (N (Fn td)).Prem) (base) (hb : Bases (N (Fn td)).R ids base) (A) :
    adv (realG N ids cap n Q (Fn td) A) (simG Fn N ids cap n Q td base A) ≤ ε Q := by
  obtain ⟨D, hD⟩ := wi_step_law hK hZ hJ _ h
  have p : 0 ≤ (n0 + 1) * δ := by unfold δ; positivity
  exact (adv_two (stepG_dv A (att' := fun q => D q.1.1) p (fun q => (hD _ _ q.2.1).dv) _ cap n Q)
    (stepG_dv A p (fun q => (hD _ _ (sim_valid Fn (hR _) hb q.2.2 _)).dv) _ cap n Q)).trans
    (le_of_eq (by unfold ε; ring_nf))

/-- mk td makes the bases (none: it fails, and the game ends in any way) -/
theorem sim_branch_bases [Finite Td] [Nonempty Td] [Finite Tau] [Nonempty Tau] (h : ∀ td, (N (Fn td)).Prem)
    (mk : Td → Law (Option _)) (hb : ∀ td base, (mk td).w (some base) ≠ 0 → Bases (N (Fn td)).R ids base)
    (junk : Td → Law Bool) (A : ∀ τ, Adversary (Ask (N τ).R ids) _) :
    let B := fun τ => realG N ids cap n Q τ (A τ)
    adv ((unif Tau).bind B)
        ((unif Td).bind fun td => (mk td).bind fun o => o.elim (junk td) fun base => simG Fn N ids cap n Q td base (A _))
      ≤ prg Fn B + ε Q + ((unif Td).bind mk).w none := by
  intro B
  refine (abs_sub_le _ (((unif Td).bind fun td => B (Fn td)).w true) _).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ((adv_bind _ _ _).trans ?_)
  rw [w_bind, ← E_const (unif Td) (ε Q), ← E_add]
  refine E_mono _ fun td => ?_
  rw [← bind_const (mk td) (B _), w_eq, ← E_const (mk td) (ε Q), ← E_add]
  refine (adv_bind _ _ _).trans (E_mono' _ fun o ho => ?_)
  have e0 : 0 ≤ ε Q := Real.sqrt_nonneg _
  cases o with
  | none =>
    have l : ∀ p : Law Bool, p.w true ≤ 1 := fun p => by rw [w_eq]; exact E_le _ fun _ => by split_ifs <;> norm_num
    have := l (B (Fn td)); have := l (junk td); have := (B (Fn td)).nonneg true; have := (junk td).nonneg true
    simp only [Option.elim_none, if_true, adv, abs_le]
    constructor <;> linarith
  | some base => simpa using sim_branch_steps hK hZ hJ Fn N app hR ids cap n Q td (h td) base (hb td base ho) (A _)
omit hK hZ hJ hR

omit [Finite Z] [CharP F 2] in
/-- for every input, so for Sim's: an output has the id and root asked and passes Check -/
theorem sim_output_checks {e : ℕ} (N : Node K F Id Rt Pf Dt Z As W Ω Msg C J a e) (st inp l o)
    (h : (N.two.step cap st inp).w (l, some (some o)) ≠ 0) : N.R.Check o ∧ (o.id, o.root) = st := by
  rcases retry_res _ _ _ _ h with e | ⟨rc, -, e⟩
  · cases e
  · obtain ⟨π, -, e⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨e, c⟩ := Option.filter_eq_some_iff.mp e
    cases e
    exact ⟨by simpa using c, rfl⟩
end NodeHiding.HidingResults
