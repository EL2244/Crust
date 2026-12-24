import FlatLookup.ByTags
import FlatLookup.FlatMutants
/-! Readers and devices with one check off lose, checked by the kernel. -/
namespace LedgerRules.Safe.Flat
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FL LedgerRules.Safe.Demo List LookupSessions
set_option maxRecDepth 100000
def wrongTag : List (Body Nat) := ((mined (byM (ad 2 5)) (flip 8 200) 4).map fun s => (rows s.ch).map (·.2)).getD []
def seen (Q : Par) (u : Nat) (l : List (Body Nat)) := ((F0.matching O Q (kd u) (vw u) l).flatMap (F0.readOne O Q (kd u) (av u) (vw u))).map (·.nt.v.toNat)
def scanned (Q : Par) (u : Nat) (l : List (Body Nat)) := (l.flatMap (F0.scan O Q (kd u) (av u) (vw u))).map (·.nt.v.toNat)
/-- With the reader's tag test off, a mined entry with a wrong tag is credited by the scan and missed by tags. With it on, the two agree, also where they find notes. -/
theorem tag_test : scanned (Po 199) 2 wrongTag = [9] ∧ seen (Po 199) 2 wrongTag = [] ∧ scanned Pk 2 wrongTag = [] ∧
    seen Pk 2 (bs.map (·.2)) = scanned Pk 2 (bs.map (·.2)) ∧ scanned Pk 2 (bs.map (·.2)) ≠ [] ∧ kd 2 ≠ 0 := by decide +kernel
/-- A payer of kind 0 must test that the entry is listed for the payee's kind: where the shape is not listed, the plan passes without check 90, is mined, and is lost. -/
theorem unlisted_loses : let Fs : FL Nat := { F0 with shp := fun _ _ => false }
    ((evil s0 4 (byM (ad 2 5)) id Fs).any fun p => !dev Fs 0 4 p && dev Fs 90 4 p && dev F0 0 4 p &&
      (s0.run 4 p 1).any fun t => bareOk kS t.toScn && hv t 2 Pk Fs == [] && hv t 2 == [9]) = true := by decide +kernel
/-- a malicious plan that loses a note, one of the five of device_loses: the device passes with check n off, refuses with it on, and the node mines the plan -/
def loses (n : Nat) (r : PS.Ask Nat) (em : List Nat → List Nat) (loss : Sc → Bool) (F := F0) : Bool :=
  (evil s0 1 r em F).any fun p => dev F n 1 p && !dev F 0 1 p && (s0.run 1 p 1).any fun t => bareOk kS t.toScn && loss t
theorem device_loses :
    loses 90 toB (fun l => ((evil s0 1 toB).map fun p => [0, 1].foldl (fun l a => l.modify (8 + 8 * a) (· % 2 ^ 192 + 2 ^ 192 * F0.pt O Pk (vw 1) p.1.q.hd a)) l).getD l) (no 2 30) = true ∧
    loses 193 sweep (·.take 3) (no 1 85) = true ∧ loses 195 sweep (flip 0 70) (no 1 85) = true ∧
    loses 197 (ask s0 1 90 [(F0.adr O Pk 1 (av 2) (vw 2) (F0.issue O 5 (F0.ik O (vw 2)) 5), 30, [42])] 5 78) id (no 2 30) = true ∧
    loses 189 toB id (fun s => !(hv s 2 Pk { F0 with shp := fun c _ => c ≤ 1 }).contains 30) { F0 with shp := fun c _ => c ≤ 1 } = true := by decide +kernel
/-- Control: the payment and the sweep, unedited, pass the full device and are mined, and scan and lookup find the 30 and the change of 85. -/
theorem device_keeps : [(toB, 2, 30), (sweep, 1, 85)].all (fun x => (evil s0 1 x.1).any fun p => dev F0 0 1 p &&
    (s0.run 1 p 1).any fun t => bareOk kS t.toScn && (hv t x.2.1).contains x.2.2 && (light t x.2.1).contains x.2.2) = true := by decide +kernel
/-- all names asked, and the bodies from rank 2 up not yet read -/
def behind : Wal := gt 2 bs Pk ((nm 2 bs Pk 4 0 4 all {}).getD {}) (2 ≤ ·)
/-- Ended allows a backlog above its height: this cache has an unpaid debt on an entry at height 2, and holds the note of height 1. -/
theorem backlog_ex : Ended O Pk (HS kS) F0 1 1 (kd 2) (av 2) (vw 2) bs toy [] 4 0 2 behind ∧ behind.debts.any (fun d => d.2.2.isLeft && !(sy 2).paid behind d) = true ∧
    vals ((sy 2).close behind.met 2) = [30] := by
  have e : nm 2 bs Pk 4 0 4 all {} = some ((nm 2 bs Pk 4 0 4 all {}).getD {}) := by
    have : (nm 2 bs Pk 4 0 4 all {}).isSome = true := by decide +kernel
    revert this; cases nm 2 bs Pk 4 0 4 all {} <;> simp
  have r : behind.read = _ := (nm_read e :)
  have k : (behind.debts.all fun d => d.1 ≤ 4 && ((sy 2).paid behind d || (bs[d.2.1]?).all (2 ≤ ·.1))) = true ∧ behind.none = [] := by decide +kernel
  simp only [all_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Option.all_eq_true] at k
  exact ⟨⟨.gets (.names .nil Sy.ideal_exact.paths (fun _ _ => reads (by decide) (by decide)) (.of rfl e)) Sy.ideal_exact.paths,
    ⟨by rw [r]; simp, fun d m => (k.1 d m).1, by rw [k.2]; nofun⟩, by decide, ⟨fun _ _ => nofun, nofun⟩,
    fun i _ l => .inr fun z => ⟨(4, (0, 4), F0.part O all true), by rw [r]; exact .head _, Nat.le_refl _, Bool.and_eq_true_iff.2 ⟨Sy.inT_iff.2 ⟨Nat.zero_le _, Nat.lt_trans l (by decide)⟩, by cases z <;> rfl⟩⟩, fun d m _ => (k.1 d m).2⟩,
    by decide +kernel, by decide +kernel⟩
end LedgerRules.Safe.Flat
#print axioms LedgerRules.Safe.Flat.tag_test
