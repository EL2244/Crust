import FeeChannel.HeadWitness
import FeeChannel.NoCounter
/-! An example for day_phi and Day.det, on a toy chain: the payer restores from nothing, in more than one pass, and holds a note that only the last rule of Φ gives. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FeePay List
set_option maxRecDepth 100000
local notation "B0" => baseH kF.o kF.P fb (au 1) (vr 1) 1 bsT []
/-- A day from the empty state ends with own heads, so after a second pass. Its end holds a note of Φ, the change of 55, that is no credit and that no marked bundle gives. -/
theorem dayX : ∃ w y, fb.Day kF.o kF.P (HS kF) (au 1) (vr 1) 1 dgX bat? 1 1 0 (ixH bsT) {} w ∧ heads w ≠ [] ∧
    fb.Phi kF.o kF.P (HS kF) (au 1) (vr 1) bat? 1 bsT [] (.hld 1 y) ∧ y.2.v = 55 ∧ .hld 1 y ∉ B0 ∧ fb.got kF.o kF.P (HS kF) (au 1) (vr 1) bsT = [] ∧ .hld 1 y ∈ w.S := by
  obtain ⟨Z, c, H, er, sb, _, cn⟩ := wit_of (s := taleF) (B := moreF) (t := tF) taleF_bare tF_ok
  have l1 := lit_any (ms := []) c H er cn.arch.2.1 (append_subset.1 (append_subset.1 sb).2).1 nofun
  have nd : (bsT.map (·.2.A kF.o)).Nodup := l1.nd.map_on fun _ m _ m' => A_once c H er m m'
  have T : Td kF.o kF.P (HS kF) fb (au 1) (vr 1) 4 bsT [] := taleF_len ▸ l1.td
  have g : StoredH kF.o kF.P (HS kF) fb (au 1) (vr 1) 1 1 dgX (capD kF.P bat? 1) bsT [] 0 {} := .born (h := 0) (l := []) nofun
  have ph {w x} r p := day_phi (c := 1) (a' := w) (x := x) c.ok.on nd Nat.one_pos (fun _ => by simp) T g (by decide) (Nat.zero_le _) nofun r p
  obtain ⟨w, r⟩ := (day_ends (c := 1) c.ok.on nd Nat.one_pos (fun _ => by simp) T g (by decide) (Nat.zero_le _) nofun).1
  have k : ((B0).any (fun | .own _ => true | _ => false) && (B0).any fun
      | .hld t n => !bat? (.hld t n) && bsT.any fun b => (fb.sysH kF.o kF.P (HS kF) (au 1) (vr 1)).hit (.hld t n) (vw kF.o kF.P fb 1 b) &&
          ((fb.ownM kF.o kF.P (au 1) (vr 1) (vw kF.o kF.P fb 1 b)).getD []).any fun | .hld t y => t == 1 && y.2.v == 55 && !(B0).contains (.hld t y) | _ => false
      | _ => false) = true := by tale_decide [bsT]
  obtain ⟨k0, k⟩ := Bool.and_eq_true_iff.1 k
  obtain ⟨h, mh, k0⟩ := any_eq_true.1 k0
  obtain ⟨x, mx, k⟩ := any_eq_true.1 k
  cases h <;> try cases k0
  cases x <;> try cases k
  simp only [Bool.and_eq_true, any_eq_true, Bool.not_eq_true'] at k
  obtain ⟨nb, b, mb, hit, z, mz, k⟩ := k
  cases z <;> try cases k
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', contains_eq_mem, decide_eq_false_iff_not] at k
  obtain ⟨⟨rfl, v⟩, n⟩ := k
  have p := Phi.own (.base mx) nb mb hit mz
  exact ⟨w, _, r, ne_nil_of_mem (mem_heads.2 (ph r (.base mh))), p, v, n, by tale_decide [bsT], ph r p⟩
/-- That day is a run of passes whose first pass is not its last. -/
theorem passX : let bk := fb.backH kF.o kF.P (HS kF) (au 1) (vr 1) 1; let a := bk 0 {}
    let f a := fb.SyncH kF.o kF.P (HS kF) (au 1) (vr 1) 1 dgX (capD kF.P bat? 1) (lazyD kF.P bat? 1 1) (upD kF.P bat? 1 1 4 (bk 4 a)) (1 * kF.P.E) (ixH bsT) (bk 4 a)
    fb.Day kF.o kF.P (HS kF) (au 1) (vr 1) 1 dgX bat? 1 1 0 (ixH bsT) {} = FeePay.Passes f a ∧
      ∃ b c, FeePay.Passes f a c ∧ f a b ∧ ¬ (heads b).all (heads a).contains = true ∧ FeePay.Passes f b c := by
  intro bk a f
  obtain ⟨w, _, r, n, _⟩ := dayX
  replace r : FeePay.Passes f a w := r
  have r' := r
  refine ⟨rfl, ?_⟩
  cases r with
  | last _ t => obtain ⟨y, m⟩ := exists_mem_of_ne_nil _ n; cases all_eq_true.1 t y m
  | more u v q => exact ⟨_, _, r', u, v, q⟩
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.dayX
#print axioms LedgerRules.Safe.Demo.passX
