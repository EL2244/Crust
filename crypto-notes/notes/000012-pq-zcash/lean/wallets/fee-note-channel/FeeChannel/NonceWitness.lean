import FeeChannel.ListWitness
import FeeChannel.NoRepeat
/-! Non-vacuity of nonce_once, words_once and found_twin on the tale, kernel-checked. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FeePay List
set_option maxRecDepth 100000
abbrev bsF := rows taleF.ch
abbrev gotB := fb.got kF.o kF.P (HS kF) (au 2) (vr 2) bsF
def moreO := (fb.ix kF.o bsF).map (fun y => (DomainTagNumber.fword, [y.1.2.A kF.o, kF.o.num (6 : Nat), kF.o.num (y.2.2 + 1 : Nat)])) ++ readF 2
def tO : BT Nat := eval% BT.of kF (calls kF moreO taleF.toScn)
theorem onceX : gotB.length = 3 ∧ (fb.ix kF.o bsF).length = 2 ∧
    (∀ y ∈ fb.ix kF.o bsF, ∀ y' ∈ fb.ix kF.o bsF, y.2.1.2 = y'.2.1.2 → y = y') ∧ (bsF.flatMap fun b => b.2.pairs.flatMap fun g => [g.1, g.2]).Nodup ∧
    let F := fb.found kF.o kF.P (HS kF) (au 2) (vr 2) bsF []; ∀ y ∈ F, ∀ y' ∈ F, y.1.mkk kF.o kF.P y.2 = y'.1.mkk kF.o kF.P y'.2 → y.2 = y'.2 := by
  obtain ⟨Z, c, H, er, sb, _, cn⟩ := wit_of (s := taleF) (B := moreO) (t := tO) taleF_bare (by tale_decide [moreO, bsF, readF])
  simp only [moreO, append_subset] at sb
  obtain ⟨s3, s4⟩ := sb
  have oc {y} (m : y ∈ fb.found kF.o kF.P (HS kF) (au 2) (vr 2) bsF []) : openC kF.o y.1 y.2 ⊆ calls kF moreO taleF.toScn :=
    fun _ u => s4 (mem_append_right _ (mem_flatMap.2 ⟨y, m, mem_append_left _ u⟩))
  exact ⟨by tale_decide [gotB, bsF], by tale_decide [bsF], fun _ m _ m' => nonce_once c H er (fun _ _ e => Nat.lt_trans (parse_few e) (by decide))
      (fun y u => s3 (mem_map_of_mem u)) m m', words_once c H er fun _ => rfl,
    fun y m y' m' e => found_twin c H cn.arch.2.2 (PS.filed_chain cn) m m' (oc m) (oc m') (.inr (.inr e))⟩
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.onceX
