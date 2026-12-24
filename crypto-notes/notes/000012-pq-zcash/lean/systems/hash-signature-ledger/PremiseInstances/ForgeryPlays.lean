import PremiseInstances.WeakerPremiseInstances
/-! What the forgery games allow: their rules move by move, a signer that leaks its key, and a win of the joined game. -/
namespace PrunedLedger.CheckInstances
open PrunedLedger Forge
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 100000
section
variable (P : Params) (H : Hash Nat) (S : Scheme Nat) {U n : Nat} (sk : Fin U → Fin n) (a : Fin U)
/-- A device signs exactly the requests for its key that pass D1 and D2, and these are logged. -/
theorem request_rule (R : Run Nat) (k kY kG log runs cor) : let r := sigKey H (sk a); let σ := S.sign r (R.msg H)
    if R.avk = S.pub r ∧ R.D1 P H ∧ R.D2 then
      forges P H S sk (.ask a R k) log cor = forges P H S sk (k (some σ)) ((a, R.msg H) :: log) cor ∧
      forgesY P H S sk (.ask a R kY) runs cor = forgesY P H S sk (kY (some σ)) (R :: runs) cor ∧
      winsG P H S sk (.ask a R kG) runs cor = winsG P H S sk (kG (some σ)) (R :: runs) cor
    else forges P H S sk (.ask a R k) log cor = forges P H S sk (k none) log cor ∧
      forgesY P H S sk (.ask a R kY) runs cor = forgesY P H S sk (kY none) runs cor ∧
      winsG P H S sk (.ask a R kG) runs cor = winsG P H S sk (kG none) runs cor := by
  intro r σ; split <;> rename_i h <;> simp only [forges, forgesY, winsG, toSign]
  · rw [if_pos h]; exact ⟨rfl, rfl, rfl⟩
  · rw [if_neg h]; exact ⟨rfl, rfl, rfl⟩
/-- Corruption shows the seed, and costs only that account. -/
theorem corrupt_rule (k kY kG log runs cor) :
    forges P H S sk (.corrupt a k) log cor = forges P H S sk (k (sk a)) log (a :: cor) ∧
    forgesY P H S sk (.corrupt a kY) runs cor = forgesY P H S sk (kY (sk a)) runs (a :: cor) ∧
    winsG P H S sk (.corrupt a kG) runs cor = winsG P H S sk (kG (sk a)) runs (a :: cor) := ⟨rfl, rfl, rfl⟩
/-- What counts as a win. -/
theorem win_rule (m s) (Y : WForm) (o : Out) (log runs cor) : let avk := S.pub (sigKey H (sk a))
    (forges P H S sk (.out a m s) log cor ↔ a ∉ cor ∧ (a, m) ∉ log ∧ S.ver avk m s) ∧
    (forgesY P H S sk (.out a Y) runs cor ↔ a ∉ cor ∧ ¬ NoForgery H S runs avk Y) ∧
    (winsG P H S sk (.out a o) runs cor ↔ a ∉ cor ∧ o.runs = runs ∧ o.o.2.1 = avk ∧ o.Legal P H S ∧ o.Wins P H S ∧
      Clean H (o.calls P H S)) := by
  simp only [forges, forgesY, winsG, finder_none, Bool.and_eq_true, decide_eq_true_eq, and_assoc, and_self]
/-- a correct signer whose signature is its key -/
def leaky (pub : Nat → Nat) : Scheme Nat := ⟨pub, fun r _ => r, fun avk _ s => pub s == avk⟩
/-- one request, for a deposit made from the host's keys; then the answer on another message -/
def reuse (k : Fin U → Nat × Nat) : Adv U :=
  let R := (plan P H ⟨(k a).1, 0, id, id⟩ ⟨[], [(0, 0)], 0, 0, 0, 0, 1, [], 0, []⟩ 0 id []).run
  .ask a R fun | some s => .out a (R.msg H + 1) s | none => .out a 0 0
theorem leaky_loses (hP : P.Ok) (h : 1 ≤ P.nmax) (pub) [NeZero n] : (leaky pub).Correct ∧
    (pr fun sk : Fin U → Fin n => forges P H (leaky pub) sk (reuse P H a fun b => hostKeys H (leaky pub) (sk b)) [] []) = 1 := by
  refine ⟨fun _ _ => by simp [leaky], ?_⟩
  have : ∀ sk : Fin U → Fin n, forges P H (leaky pub) sk (reuse P H a fun b => hostKeys H (leaky pub) (sk b)) [] [] := fun sk => by
    rw [reuse, forges, toSign, if_pos ⟨rfl, plan_device hP (by simp [Req.Ok, Req.n, h])⟩]
    simp [forges, leaky]
  simp [pr, this]
end

open ToySizeRuns
/-- In the joined game, with the toy signer (which anyone can forge), a win after one answered request. -/
theorem joined_win : winsG P H S (fun _ : Fin 1 => (1001 : Fin 1002))
    (.ask 0 (rn 1001 q0 1) fun | some _ => .out 0 { oW with runs := [rn 1001 q0 1] } | none => .out 0 oW) [] [] := by
  rw [((if_pos (show _ ∧ _ by decide +kernel)).mp (request_rule P H S _ 0 _ (fun _ => .out 0 0 0) (fun _ => .out 0 Y1) _ [] [] [])).2.2]
  refine (win_rule P H S _ 0 0 0 Y1 _ [] _ _).2.2.2 ⟨nofun, rfl, rfl, ?_, .unsigned (by decide +kernel) (by decide +kernel), by kernel_run⟩
  unfold Out.Legal Full.Of; decide +kernel

end PrunedLedger.CheckInstances
