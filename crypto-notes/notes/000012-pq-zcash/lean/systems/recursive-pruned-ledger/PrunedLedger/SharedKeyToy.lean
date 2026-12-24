import PrunedLedger.ThresholdPayToy
/-! A safe account A shares its key with an unsafe account R. The key signs a spend of R in block 4 and a spend of A in block 5. -/
namespace PrunedLedger.M.ToySharedKey
open PrunedLedger.ToySizeRuns ToyQuorumPay
set_option maxRecDepth 100000
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
abbrev G : Tokens := ToyQuorumPay.G
abbrev T : Table := ToyQuorumPay.T .Q
def A : Roster := ⟨1, R.pairs.take 1, 78⟩
def n : Note Nat := ⟨addr (A.keys H) 0, 30, H .mint [8], 48⟩
def o : OwnNamed := ((A.keys H).full H 0 n, A, (A.keys H).β 0)
abbrev lost (k : Nat × Nat) : Prop := k ∈ R.pairs.drop 1
def JR : Job := J .Q [3, 0, 1]
def JA : Job := ({ O .Q [0] with A := A, ins := [(0, n)], z := fun r i => H .co [3, r, i], fill := fun i j => H .co [4, i, j] } : Order).job T H ToyQuorumPay.Q
def mints : WChain := [[mint H (N.tri H).κ 7 30, mint H (n.tri H).κ 8 30], [], [], []]
def ch : WChain := mints ++ [[JR.form T H mints.pub 4 1], [JA.form T H mints.pub 4 1]]
def ev (x : Nat × WForm) : LinkedOwners.Ev := (if x.1 = 4 then JR else JA).ev T H S G
def runs : List Press := [JA.press T H S 0]
theorem safe : A.Safe lost := fun ⟨l, _, b, k⟩ => by
  cases l; · exact absurd b (by decide)
  obtain ⟨p, q, u⟩ := k _ (.head _)
  exact (by decide +kernel : ∀ p ∈ A.pairs, ¬ lost p) p (List.mem_of_getElem? q) u
theorem fine : ∀ x ∈ forms ch, o.1 ∈ x.2.ins → LinkedOwners.Fine T H S G ev runs (fun _ => lost) o x := fun x m i => by
  obtain ⟨f, a⟩ := (by decide +kernel : ∀ x ∈ forms ch, o.1 ∈ x.2.ins → (T.rowOf x.2.eff).file = .Q ∧ ∀ j < x.2.eff.c, ∀ s ∈ ((ev x).1.a j).slots,
    ∃ r ∈ runs, r.key.1 = s.vk ∧ r.gives T H = (false, ((ev x).1.a j).msg H (x.2.eff.tx H))) x m i
  refine ⟨safe, ?_⟩
  rw [LinkedOwners.NoForg, if_neg (by rw [f]; decide)]
  intro k _ _ j c i ⟨l, s, u, e, _⟩
  obtain ⟨r, v, w, y⟩ := a c l s (List.mem_of_getElem? u)
  exact ⟨r, v, by rw [f, ← e]; exact w, by rw [f]; exact y⟩
end PrunedLedger.M.ToySharedKey
namespace PrunedLedger.LedgerResults
open M M.ToySharedKey
open ToySizeRuns (H S clean_of)
set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 16000 in
/-- All premises of owners_theft_bound hold with A's note, which is spent, and A's run alone. The signature of A's key on the spend of R has no run in the list. -/
theorem owners_shared_key : let T := ToySharedKey.T; let G := ToySharedKey.G; let A := ToySharedKey.A
    (T.Ok ∧ (∀ r ∈ T.rows, 1 ≤ r.lam) ∧ Clean H (LinkedOwners.honCalls T H ch ev runs [o] [])) ∧ LinkedOwners.Honest T H S G ch ev runs [o] ∧
    (∀ x ∈ forms ch, o.1 ∈ x.2.ins → LinkedOwners.Fine T H S G ev runs (fun _ => lost) o x) ∧
    (∀ x ∈ forms ch, (∃ r ∈ runs, r.eff.tx H = x.2.eff.tx H) → x.2.ins = [o.1]) ∧ (∃ x ∈ forms ch, o.1 ∈ x.2.ins) ∧
    ¬ ToyQuorumPay.R.Safe lost ∧ ¬ LinkedOwners.NoForg T H S G runs lost A (JR.eff T H) (JR.ev T H S G) := by
  intro T G A
  refine ⟨⟨(ToyQuorumPay.good .Q).1.1, by decide, clean_of (by decide +kernel)⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, List.forall_mem_singleton.2 rfl⟩, fine, by decide +kernel, by decide +kernel,
    fun k => k ⟨[1, 2, 3], by decide, by decide, by decide +kernel⟩, fun k => ?_⟩
  rw [LinkedOwners.NoForg, if_neg (by decide +kernel)] at k
  exact absurd (k _ (.head _) (by decide +kernel) 0 0 0 (by unfold BacksAt; decide +kernel)) (by decide +kernel)
end PrunedLedger.LedgerResults
