import FeeChannel.SharedKeys
import FeeChannel.HeadMutants
/-! Statements that pin the adversary of Theorem 3: they fail if SessH or Bare asks more of a server, or StoredH or Stored loses a case. -/
namespace LedgerRules.ChainCircuits.FeePay
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {X : FeePay W} {k G : Nat} {cap : Ft W → Nat} {bs : List (Rwf W)} {ms : Ms W}
/-- Under headers that are all false, every server is allowed; only the wallet's own dials are tested. -/
theorem sess_zero (s : SrvH W) {lazy up h} (lz : ∀ x f, lazy x f = true → min h (cap x) ≤ f * P.E)
    (u : ∀ x t, (x.rx = true → t < (s.tip / G + 1) * G) → (x.rx = false → t < min h (cap x)) → t / P.E < up x) : SessH o P X k G cap bs ms 0 s lazy up h :=
  ⟨nofun, nofun, nofun, nofun, nofun, nofun, fun _ _ _ _ _ _ l => by simp [Par.x] at l, lz, u⟩
/-- Under true headers too, digests and lists are free, any read may be withheld, and so may any mint. -/
theorem SessH.free {tr s lazy up h} (S : SessH o P X k G cap bs ms tr s lazy up h) (dig lst) :
    SessH o P X k G cap bs ms tr { s with dig, lst, mints := [], ent := fun _ _ => none, at0 := fun _ _ => none, nf := fun _ _ => none, cel := fun _ _ => none, own := fun _ => none } lazy up h ∧
    SessH o P X k G cap bs ms tr { s with dig, lst } lazy up h :=
  ⟨⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun, S.lz, S.up⟩, ⟨S.ent, S.at0, S.nf, S.cel, S.own, S.mints, S.abs, S.lz, S.up⟩⟩
end LedgerRules.ChainCircuits.FeePay
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FeePay List
set_option maxRecDepth 100000
def owedA := fb.syncO kF.o kF.P (HS kF) (au 1) (vr 1) 1 dgX (capH false) (fun x _ => false && bat? x) (fun _ => 3) { vT with nf := fun _ _ => none } {}
/-- a session with owed rows is a stored state: it has facts and no digest -/
theorem owed_ex : ∃ a, StoredH kF.o kF.P (HS kF) fb (au 1) (vr 1) 1 1 dgX (capH false) bsT [] 4 a ∧ a.seen = [] ∧ a.S ≠ [] := by
  have S := sess_index (o := kF.o) (X := fb) (k := 1) (G := 1) (dg := dgX) (bs := bsT) (ms := []) (tip := 4) (tr := 4) (h := 0) (cap := capH false) (fun _ _ => lzH) fun x t => upH (by decide) x t
  exact ⟨owedA.getD {}, .owed (s := { vT with nf := fun _ _ => none }) (.born (h := 0) (l := []) nofun) ⟨S.ent, S.at0, nofun, S.cel, S.own, S.mints, nofun, S.lz, S.up⟩ (.of (some_getD (x := owedA) (by tale_decide [owedA, vT, bsT]))),
    by tale_decide [owedA, vT, bsT], by tale_decide [owedA, vT, bsT]⟩
/-- a state born at a true birthday may hold any lists and any cursor below it -/
theorem born_ex (l : Lst) (h) : StoredH kF.o kF.P (HS kF) fb (au 2) (vr 2) 1 1 dgX (capH false) bsT [] 4 ⟨⟨h, [], []⟩, [l]⟩ :=
  .born (show ∀ y ∈ fb.ix kF.o bsT, y.1.1 < 1 → _ by tale_decide [bsT])
def keyLiar : Srv Nat := { srv fb 1 taleF with dig := fun _ => 0, lst := fun w => if w = 1 then (srv fb 1 taleF).lst w else some [], nf := fun _ _ => some none }
def keyA := fb.sync kF.o kF.P (HS kF) (au 2) (vr 2) 1 dgL (fun _ => 3) 0 keyLiar {}
/-- key mode: a session with false digests, empty lists and every nullifier denied, then a fork, leaves a stored state with a credit in it -/
theorem key_ex : ∃ a, Stored kF.o kF.P (HS kF) fb (au 2) (vr 2) 1 dgL (rows taleF.ch) [] a ∧ bal a = [30] ∧ a.seen.length = 2 := by
  obtain ⟨Z, c, H, er, sb, _, cn⟩ := wit_of (s := taleF) (B := moreF) (t := tF) taleF_bare tF_ok
  have T := (lit_any (ms := []) c H er cn.arch.2.1 (append_subset.1 (append_subset.1 sb).2).2 nofun).td
  exact ⟨_, .fork (h := 2) (.sess (s := keyLiar) (c := 0) .nil T ⟨fun _ _ _ e => (mem_filter.1 (mem_of_getElem? e)).1, nofun, fun _ _ _ _ _ _ => nofun, Subset.refl _⟩
    (Nat.le_refl _) nofun (.of (some_getD (x := keyA) (d := {}) (by tale_decide [keyA, keyLiar])))) T (fun _ _ => .rfl) nofun, by tale_decide [keyA, keyLiar], by tale_decide [keyA, keyLiar]⟩
/-- A's approvals may be logged beside any other account's, as H1 allows -/
theorem other_ex : ∃ l ∈ taleF.lg, Pf.Other FF 1 (pfOf l) (au 2) := by
  have k : taleF.lg.any (fun l => (pressF l).isSome) = true ∧ (cd 1).avk kF.o 1 1 ≠ au 2 := by rw [taleF_eq]; decide +kernel
  obtain ⟨l, m, p⟩ := any_eq_true.1 k.1
  obtain ⟨r, p⟩ := Option.isSome_iff_exists.1 p
  exact ⟨l, m, ⟨_, none, r.1, r.2.1, by rw [pfOf, p]; exact p⟩, k.2⟩
end LedgerRules.Safe.Demo
#print axioms LedgerRules.ChainCircuits.FeePay.sess_zero
#print axioms LedgerRules.Safe.Demo.owed_ex
#print axioms LedgerRules.Safe.Demo.key_ex
