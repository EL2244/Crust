import FeeChannel.ListWitness
import FeeChannel.DeviceDuties
/-! Non-vacuity of baton_signed on the tale, kernel-checked: the spend of the first channel note carries the payer's signature. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FeePay List
set_option maxRecDepth 100000
def sentA := snd kF.o kF.P (HS kF) fb (vr 1) (rows taleF.ch)
def moreB := sentA.flatMap fun x => keyC kF.o (fb.batK kF.o (au 1) (vr 1) x.2) ++ nfsC kF.o (NS kF).nfC 3 (mkA kF.o fb x.2 (x.1.2.A kF.o))
def tB : BT Nat := eval% BT.of kF (calls kF moreB taleF.toScn)
theorem baton_ex : ∃ b ∈ rows taleF.ch, b.1 = 2 ∧ ∃ lo hi, (au 1, msgOf (val kF.o) kF.P (b.2.m kF.o kF.P) lo hi) ∈ taleF.log := by
  obtain ⟨Z, c, H, er, sb, _⟩ := wit_of (s := taleF) (B := moreB) (t := tB) taleF_bare (by tale_decide [moreB, sentA])
  have k : (sentA.any fun x => x.2.l == fb.lnk kF.o (au 1) (vr 1) x.2.l.pk x.2.l.dg && (rows taleF.ch).any fun b => b.1 == 2 &&
    files kF.o kF.P (HS kF) (fb.mkB kF.o kF.P x.2 (x.1.2.A kF.o)) b) = true := by tale_decide [sentA]
  simp only [any_eq_true, Bool.and_eq_true, beq_iff_eq] at k
  obtain ⟨x, mx, el, b, mb, t, u⟩ := k
  obtain ⟨z, mz, rfl⟩ := mem_map.1 (er ▸ mb)
  have kc := append_subset.1 fun _ v => sb (mem_flatMap.2 ⟨x, mx, v⟩)
  obtain ⟨lo, hi, s, _⟩ := baton_signed c H mz el kc.1 kc.2 (by rw [show z.t = 2 from t]; decide) u
  exact ⟨_, mb, t, lo, hi, s⟩
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.baton_ex
