import Ledger.Statements
/-! Toy instances of the hypotheses of each theorem on a clean list, for a hash of finite range. -/
namespace PrunedLedger.CheckInstances
open PrunedLedger PrunedLedger.ToySizeRuns
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 100000
-- a joint bundle: cell 0 by A (spend 5, pay 5), cell 1 by B (spend 25, change 25)
def b25 := outOf (rn 1001 q1 2) 25
def rhoJ := H .rho [501, (A.full H 0 n5).cm H]
def oN : Note Nat := ⟨addr B 1, 5, H .pad [rhoJ, 503], 504⟩
def d0 : DCell Nat := ⟨[⟨true, n5, 505⟩, ⟨false, oN, 506⟩], [A.β 0, 507], 508, rhoJ, 999, 0, 9, none⟩
def d1 : DCell Nat := ⟨[⟨true, b25, 515⟩], [B.β 0, 517], 518, rhoJ, 999, 0, 8, some ⟨addr B 2, 519, 25, 3⟩⟩
def e0 : Eff Nat := ⟨0, 0, 0, [], [], []⟩
def op0 := Run.opening P H ⟨A.avk, e0, 0, 1, []⟩ d0
def op1 := Run.opening P H ⟨B.avk, e0, 1, 2, []⟩ d1
def effJ : Eff Nat := ⟨3, 0, 0, [], [1], [op0.desc H, op1.desc H]⟩
def RA : Run Nat := ⟨A.avk, effJ, 0, 1, [d0]⟩
def RB : Run Nat := ⟨B.avk, effJ, 1, 2, [d1]⟩
def cJ0 : Cell Nat := ⟨op1, H .rng [508, 0, 1], rhoJ, 501, (A.full H 0 n5).cm H,
  [.spend (A.full H 0 n5) 505, .out (H .ak [A.avk, 507]) 5 506 (H .own [504, addr B 1]) 503], [], 9, true, true, 0, 0, 0⟩
def cJ1 : Cell Nat := ⟨op0, H .rng [518, 1, 2], rhoJ, 0, 0,
  [.spend (B.full H 0 b25) 515], [H .ak [B.avk, 517]], 8, false, false, H .own [519, addr B 2], 25, 3⟩
def pJ : Plan Nat := ⟨[], [cJ0, cJ1], RA, fun _ =>
  [⟨A.avk, cJ0.γ, op0.rest H, d0.β, 0, 1, S.sign (sigKey H 1001) (RA.msg H)⟩,
   ⟨B.avk, cJ1.γ, op1.rest H, d1.β, 1, 2, S.sign (sigKey H 1002) (RB.msg H)⟩]⟩
def YJ := build P H pJ 0 c2.pub 2
def c3 : WChain := c2 ++ [[YJ]]
theorem joint : Good c3 ∧ On P H RA YJ ∧ On P H RB YJ ∧ Ring P H (anchor P H c2.pub) YJ := by kernel_run
theorem joint_signed : NoForgery H S [RA, RB] A.avk YJ ∧ NoForgery H S [RA, RB] B.avk YJ ∧ ¬ NoForgery H S [RA] B.avk YJ := by kernel_run
theorem joint_clean : Clean H (calls P H c3 ++ RA.calls P H ++ RB.calls P H) := by kernel_run
-- another plan on one input meets the chain
def Y2 := pf 1001 q2 5 c1 6 0
theorem second_plan : AtAnchor P H c2 6 Y2 ∧ (∃ w ∈ Y1.toForm.shows, w ∈ Y2.toForm.shows) ∧ Clean H (callsV P H c2 ++ Y2.callsV P H) := by kernel_run
-- a re-proved deposit shares psi and id
theorem second_proof : AtAnchor P H c2 6 (pf 1001 q0 1 c1 6 2) ∧ Clean H (callsV P H c2 ++ (pf 1001 q0 1 c1 6 2).callsV P H) := by kernel_run
-- a fork, place after another form, one epoch later
def Ys := pf 1001 (sweep P 0 n5 (addr A 0) 7) 3 (c1 ++ [[]]) 7 0
def cf : WChain := c1 ++ [[]]
theorem fork : Wd P H (cf ++ [[Ys]]) ∧ cf.pub.take 6 = c1.pub.take 6 ∧ cf.length < (ep P 6 + 2) * P.E ∧
  (∀ x ∈ q1.ins, Credited P H (cf ++ [[Ys]] : WChain).pub (A.full H x.1 x.2)) ∧ Passes P H S cf.pub [Ys.toForm] Y1 := by kernel_run
theorem fork_clean : Clean H (callsV P H c1 ++ planCalls P H A q1 2 [9] (psig P H S A (sigKey H 1001) q1 2 [9]) c1.pub 6 1 ++
  callsV P H (cf ++ [[Ys]]) ++ q1.ins.flatMap fun x => A.calls H x.1 x.2 (epochs P (cf ++ [[Ys]]))) := by kernel_run
-- at the age cap it passes, one epoch later it is refused
def cK (k : Nat) : WChain := c2 ++ List.replicate k []
def swp (k : Nat) := pform P H S A (sigKey H 1001) (sweep P 0 n5 (addr A 0) (cK k).length) 3 [] (cK k).pub (cK k).length 0
theorem age_cap : Wd P H (cK 4 ++ [[swp 4]]) ∧ ¬ Wd P H (cK (4 + P.E) ++ [[swp (4 + P.E)]]) := by kernel_run
theorem age_cap_clean : Clean H (callsV P H (cK 4) ++ planCalls P H A (sweep P 0 n5 (addr A 0) 11) 3 [] (psig P H S A (sigKey H 1001) (sweep P 0 n5 (addr A 0) 11) 3 []) (cK 4).pub 11 0) := by kernel_run
-- a foreign form: B spends 25, pays 10 to A (held), keeps 12, withdraws 2, fee 1
def qF : Req Nat := ⟨[(0, b25)], [(addr A 5, 10)], addr B 3, 13, 2, 2, 0, [], 9, [9]⟩
def YF := pf 1002 qF 7 c2 7 1
def c4 : WChain := c2 ++ [[YF]]
def osF : List Own := os ++ [(A.full H 5 (outOf (rn 1002 qF 7) 10), A.avk, A.β 5)]
theorem hF : Honest P H S c4 runs osF := by unfold Honest Full.Of; decide +kernel
theorem foreign : (∀ R ∈ runs, R.lo = 0 ∧ R.hi = R.eff.c) ∧ (∀ R ∈ runs, R.eff.tx H ≠ YF.eff.tx H) ∧ ∀ N ∈ Y1.ins, N ∈ osF.map (·.1) := by kernel_run
theorem foreign_clean : Clean H (calls P H c4 ++ runs.flatMap (·.calls P H) ++ osF.flatMap (·.calls H (epochs P c4))) := by kernel_run
-- the claims are false without the clean list: an H that reads only the first two words on one tag gives a false claim and a break
def Hc : Hash Nat := fun t a => if t = .link then H t (a.take 2) else H t a
def Ac := keys Hc S 1001
def qc : Req Nat := ⟨[], [(5, 30)], 6, 5, 3, -1, 77, [4], 9, [9]⟩
def Yc := pform P Hc S Ac (sigKey Hc 1001) qc 1 [9] [] 0 1
theorem unclean_false : Wd P Hc [[Yc]] ∧ pool (WChain.pub [[Yc]]) = 0 ∧ val (·.v) (unspent Hc [[Yc]]) = 34 ∧ (finder Hc (callsV P Hc [[Yc]]).dedup).isSome := by kernel_run
-- the finder speaks if a tag is collapsed
theorem collapsed : (finder (fun t a => if t = .nf then 5 else H t a) (calls P H c2).dedup).isSome := by kernel_run
-- a ring with two sources of nonces is accepted
def rho2 := H .rho [601, (B.full H 0 b25).cm H]
def op1' := Run.opening P H ⟨B.avk, e0, 1, 2, []⟩ { d1 with ρ := rho2 }
def pJ' : Plan Nat := ⟨[], [{ cJ0 with prev := op1' }, { cJ1 with ρ := rho2, τ := 601, g := (B.full H 0 b25).cm H, new := true, clear := true }],
  { RA with eff := { effJ with A := [op0.desc H, op1'.desc H] } }, fun _ => []⟩
theorem two_sources : Wd P H (c2 ++ [[build P H pJ' 0 c2.pub 2]]) ∧ Clean H (callsV P H (c2 ++ [[build P H pJ' 0 c2.pub 2]])) := by kernel_run
/-- with an empty log every witnessed form counts as forged under its own key -/
theorem empty_log_forged (P H S) (Y : WForm) (h : Y.WitS P H S) (c : 0 < Y.eff.c) : ¬ NoForgery H S [] (Y.s 0).avk Y :=
  fun n => by simpa using n 0 c rfl (h 0 c).2.2
/-- a hash on words extends so that every break lies among calls on words -/
theorem words_only (H : Hash Nat) (hr : ∀ t a, H t a < 2 ^ 256) : ∃ G : Hash Nat,
    (∀ t a, (∀ x ∈ a, x < 2 ^ 256) → G t a = H t a) ∧ ∀ b, Break G b → (∀ x ∈ b.1.2, x < 2 ^ 256) ∧ Break H b := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat Call
  refine ⟨fun t a => if ∀ x ∈ a, x < 2 ^ 256 then H t a else 2 ^ 256 + e (t, a), fun t a h => if_pos h, ?_⟩
  rintro ⟨⟨t, a⟩, ⟨t', a'⟩⟩ hb
  have h1 := hr t a; have h2 := hr t' a'
  by_cases p : ∀ x ∈ a, x < 2 ^ 256 <;> by_cases q : ∀ x ∈ a', x < 2 ^ 256 <;>
    simp only [Break, Call.val] at hb ⊢
  · rw [if_pos p, if_pos q] at hb; exact ⟨p, hb⟩
  · rw [if_pos p, if_neg q] at hb; exact ⟨p, hb.elim (fun h => by omega) .inr⟩
  · rw [if_neg p, if_pos q] at hb; omega
  · rw [if_neg p, if_neg q] at hb
    rcases hb with ⟨n, h⟩ | h
    · exact absurd (he (by omega)) n
    · omega
end PrunedLedger.CheckInstances
