import LedgerRules.ProfileBytesNode
import LedgerRules.QuorumAuthority
import LedgerRules.AuthorityOrderingSound
/-! Calls of an L unit; the authority theorem for any reading Sw of signed words. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {D : List (Call W)} {d : Nat} {alg : U} {VH VW : W × W → Prop}
variable (o d alg) in
def rowsW : List (Ro W) → List (Call W)
  | hd :: l => (DomainTagNumber.au, (val o).pk (hd.ns.headD 0) (algW alg) (.ofNat d) 0 :: hd.ws) :: rowCW o l
  | [] => []
/-- an L unit lists its blinds, its blindsP and 8 more calls, and 1 + r (d + 1) for its rows -/
theorem callsL_len (x) (w : Lw W) : (callsL o P x w).length = w.blinds.length + w.blindsP.length + 8 := by simp [callsL, oaC, rkC, factC]; omega
theorem rowsW_len {r} {l : List (Ro W)} (sh : l.map Row.shape = linkShape r d) : (rowsW o d alg l).length = 1 + r * (d + 1) := by
  cases l with
  | nil => cases sh
  | cons h l =>
    replace sh := (cons.inj sh).2
    rw [rowsW, length_cons, Nat.add_comm]; congr 1
    induction l generalizing r with
    | nil => cases r; exact (Nat.zero_mul _).symm; cases sh
    | cons y l ih =>
      cases r; · cases sh
      have e : y.path.length = d := congrArg (·.2.2.2) (cons.inj sh).1
      have := ih (cons.inj sh).2
      simp only [rowCW, flatMap_cons, length_append, length_cons, climbC, ndC, length_map, calls_len, Nat.succ_mul] at this ⊢; omega
variable (c : Cx o P D)
include c
variable {F : Fam o P Hs} {z : WB W} {a : AP W} {K : PK W}
/-- AUTHORITY. A spend under K names a word y that passed Sw under K's au; every device run that signs y
    was under that au, showed the note, and its display is what the bundle does. -/
theorem Via.authority {Sw} (h : F.B (Via o P Sw D) D z) (m : a ∈ F.sps z) (kc : keyC o K ⊆ D) (pk : (a.note o P).pk = K.pk o P) :
    ∃ y, Names o P z.b.toHd y ∧ Sw (K.au, y) ∧ ∀ au q ks, Dev o P D au q ks → q.cells ≠ [] → sigW o P q ⊆ D → q.tau = none → y = q.msg o P ∨ y = msgW o P q →
      au = K.au ∧ q.hd = z.b.toHd ∧ a.note o P ∈ q.acts true ∧ Shown o (F.at' z.t) z q :=
  let ⟨_, _, _, _, _, ⟨y, n, s, u⟩, g⟩ := Fam.authority c (Fam.at c h) m kc pk
  ⟨y, n, s, fun au q ks v n sc t e => g au q ks v t (u q ⟨⟨au, ks, v⟩, n, sc, t⟩ e).symm⟩
end LedgerRules.Safe
