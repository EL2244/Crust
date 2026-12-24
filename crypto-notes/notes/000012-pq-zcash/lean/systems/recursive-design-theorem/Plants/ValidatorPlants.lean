import Plants.SignatureBinding
import Plants.FalseFoldItem
import Plants.SampleChains
import Validator.Validator
/-! Plants on the validator mkR. -/
open Classical
namespace ReadStatement.Planted
variable (pk : W)
theorem reads_run (V : Validator) (r f C z) : ∀ ds, Reads {V with run := r} f C z ds = Reads V f C z ds
  | [] => rfl
  | _ :: ds => by funext l v; simp only [Reads, reads_run V r f C z ds]
/-- PASSES: refusing more chains. -/
theorem filter_meets {V} (d : MainClaim V) (p : Cfg → List ByteArray → ByteArray → List (List Str) → Bool) : MainClaim {V with run := fun c fl ad bs => if p c fl ad bs then V.run c fl ad bs else none} :=
  have k : ∀ {c fl ad bs r}, r ∈ (if p c fl ad bs then V.run c fl ad bs else none) → r ∈ V.run c fl ad bs := fun m => by split at m; exacts [m, nomatch m]
  ⟨d.1, ⟨fun c fl ad bs r m => d.2.1.1 c fl ad bs r (k m), d.2.1.2⟩, d.2.2.1, d.2.2.2.1, fun P Q => by simp only [reads_run]; exact d.2.2.2.2.1 P Q,
    fun c fl ad bs r m => (d.2.2.2.2.2 c fl ad bs r (k m)).imp_right (.imp fun _ => .imp_right fun h L N n e => h L N n (ext_run e))⟩
theorem none_R (d : MainClaim theR) : MainClaim {theR with run := fun _ _ _ _ => none} := filter_meets d fun _ _ _ _ => false
/-- acc takes one more item y unchecked; run takes one more chain, on files of the right cut, with no proof owed. -/
def waive (y : Item) (z : Shown) : Validator := {mkR pk with acc := fun f κ fl x => if x = y then some z else (mkR pk).acc f κ fl x}
def skip (b : List (List Str)) : Validator := {mkR pk with run := fun c fl ad bs => if bs = b ∧ cutB fl then some ([], [], []) else (mkR pk).run c fl ad bs}
/-- FAIL: a proof waived; a fold waived that is false on some files; four losses taken. -/
theorem waive_fails {y z} (h : z.ds ≠ [] ∨ ∃ fl, ¬ (mkR pk).sat fl ⟨y, z.kind, []⟩) : ¬ MainClaim (waive pk y z) := fun d =>
  have k := fun fl => free_item (fl := .empty :: fl) d.2.2.2.2.1 d.2.2.2.1 fun _ _ => ite_eq_left (rfl : y = y); h.elim (· (k []).1) fun ⟨fl, n⟩ => n (k fl).2
theorem skip_fails : ∀ x ∈ [bB, bC, bD, bE], ¬ End (skip pk x) := by
  obtain ⟨fl, t⟩ := premises; have r : ∀ x, (skip pk x).run c0 fl .empty x = some ([], [], []) := fun _ => ite_eq_left ⟨rfl, decide_eq_true t⟩
  simp only [List.forall_mem_cons]; exact ⟨inflate fB (r _), twice fC (r _), steal fD (r _), overcap fE (r _), nofun⟩
/-- lane0, the pool rule that block runs, takes a deposit without fee under any id that is nonzero and new. Another rule caps each amount. -/
theorem deposit_free (P) {ids : List ℕ} {n : ℤ} {id} (v : ℕ) (l m : LedgerRules.ChainCircuits.W4) (a : id ≠ 0 ∧ id ∉ ids) (b : 0 ≤ n) :
    (LedgerRules.ChainCircuits.lane0 P).step (ids, n) id (-v) 0 l m = .ok (id :: ids, n + v) := by
  have : -(v : ℤ) ≤ n := by omega
  simp [LedgerRules.ChainCircuits.lane0, LedgerRules.ChainCircuits.need, a.1, a.2, this, bind, Except.bind, pure, Except.pure]
#print axioms deposit_free
#print axioms none_R
#print axioms waive_fails
#print axioms skip_fails
end ReadStatement.Planted
