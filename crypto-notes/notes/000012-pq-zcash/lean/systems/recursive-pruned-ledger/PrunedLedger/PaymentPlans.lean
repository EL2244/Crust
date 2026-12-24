import PrunedLedger.InputlessSweep
import PrunedLedger.NamedRegroup
/-! Spendability: devices accept plans, the evidence passes the mode, and a named derivation proves the stamp. -/
namespace PrunedLedger.LedgerResults
open M
variable {T : Table} (hT : T.Ok) (hs : T.Sound) (H : Hash Nat) {S : Scheme Nat} {G : Tokens} (hS : S.Correct)
  (Q : Kem)
set_option synthInstance.maxSize 8000 in
theorem spend_host_example (f) : (ToyQuorumPay.T f).Sound ∧ (ToyQuorumPay.Sh f).Ok (ToyQuorumPay.T f) ToySizeRuns.H ToySizeRuns.S ToyQuorumPay.Q ∧
    ((ToyQuorumPay.Sh f).job (ToyQuorumPay.T f) ToySizeRuns.H ToyQuorumPay.Q).Due (ToyQuorumPay.T f) ToySizeRuns.H ToyQuorumPay.ch [] 4 1 := by
  cases f <;> exact ⟨⟨by decide, by decide⟩, by constructor <;> decide +kernel, by constructor <;> decide +kernel⟩
include hT hs hS
/-- no inputs: every device of B passes its checks, the host's evidence passes, and the form passes where due -/
theorem spend_host_accepts (O : Deposit) (k : O.Ok T H S Q) (hG : (O.job T H Q).Answered T H G) (ch : WChain) (b ℓ fee dc) : let J := O.job T H Q
    ((∀ key, (O.press T H Q key).Seen T H ∧ (O.press T H Q key).acct H = O.a H) ∧
      (O.Few T H Q ∨ O.ps.length ≤ 3 → D5 H Q (O.a H) O.r (J.plan T H).run O.ps) ∧
      LinkedOwners.Files T H S G (J.eff T H) (J.ev T H S G)) ∧
    UpTo H (J.calls T H ch b ℓ fee) (M.Wd T H (ch ++ [b]) → Sized T ch.pub → J.Due T H ch b ℓ fee →
      M.Passes T H J ch b ℓ fee ∧ ∀ cached : Bool, (if cached then O.r.C ≤ 2 ^ dc else J.Young T H ch.pub ℓ) →
        J.Proved T H S G dc cached ch.pub ℓ fee) :=
  have j := k.job hT hs _
  ⟨⟨fun key => ⟨k.seen hT hs key, rfl⟩, fun f => k.d5 hT (f.elim id (Deposit.few (hT.par _ k.row) k.req)), j.fit.files hT hS hG⟩,
    upTo_iff.2 fun c W s d => have p := passes hT c W s j d; ⟨p, fun _ => p.named hT j hS hG s d.n2.1⟩⟩
/-- the devices of the signers pass their checks, the evidence passes, and the form passes where due -/
theorem spend_order_sound (O : Order) (k : O.Ok T H S Q) (hG : (O.job T H Q).Answered T H G) (ch : WChain) (b ℓ fee dc) : let J := O.job T H Q
    ((∀ n, (J.press T H S n).Ok T H ∧ J.who n ∈ O.sg) ∧
      (O.Few T H Q ∨ O.ps.length ≤ 3 → D5 H Q (O.a H) O.r (J.plan T H).run O.ps) ∧
      LinkedOwners.Files T H S G (J.eff T H) (J.ev T H S G)) ∧
    UpTo H (J.calls T H ch b ℓ fee) (M.Wd T H (ch ++ [b]) → Sized T ch.pub → J.Due T H ch b ℓ fee →
      M.Passes T H J ch b ℓ fee ∧ ∀ cached : Bool, (if cached then O.r.C ≤ 2 ^ dc else J.Young T H ch.pub ℓ) →
        J.Proved T H S G dc cached ch.pub ℓ fee) :=
  have j := k.job hT hs _
  ⟨⟨fun n => ⟨j.press hT n, (List.mem_insertionSort _).1 j.fit.who⟩,
    fun f => k.d5 hT (f.elim id (Order.few (hT.par _ k.row) k.req)), j.fit.files hT hS hG⟩,
    upTo_iff.2 fun c W s d => have p := passes hT c W s j d; ⟨p, fun _ => p.named hT j hS hG s d.n2.1⟩⟩
theorem spend_sweep_sound (O : Order) (ch : WChain) (k N dc cached) (hG : ((O.sweep T ch.length k N).job T H Q).Answered T H G) :
    UpTo H (((O.sweep T ch.length k N).job T H Q).calls T H ch [] ch.length 0) (SweepSpends T H S G Q dc cached O ch k N) :=
  upTo_iff.2 (M.sweep hT hs hS hG)
end PrunedLedger.LedgerResults
