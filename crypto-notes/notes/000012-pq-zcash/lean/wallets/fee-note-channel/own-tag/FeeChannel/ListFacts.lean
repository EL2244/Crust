import FeeChannel.ListsMatchRecord
import FeeChannel.NoCounter
/-! Looks on: the facts of the list reader are fed to the head reader's day, which asks plain notes by nullifier (other software, foreign memos). -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.FeePay
open List Safe PS LightReaderBox
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : FeePay W} {au vr : W} {k G tip tr Λ c : Nat} {dg : Lst → W} {bs : List (Rwf W)} {ms : Ms W} {bt : Ft W → Bool} {a b : WalH W}
variable (on : ∀ c, P.off c = false) (nd : (bs.map (·.2.A o)).Nodup) (G0 : 0 < G) (al : ∀ t, t / G * G / P.E = t / P.E) (T : Td o P Hs X au vr tip bs ms)
include on nd G0 al T
/-- feeding is a stored step, on any blocks -/
theorem StoredT.feeds {cap} (g : StoredT o P Hs X au vr k G dg bs tr b) (h : StoredH o P Hs X au vr k G dg cap bs ms tr a) :
    StoredH o P Hs X au vr k G dg cap bs ms tr (feed (b.S.filter (!·.rx)) a) :=
  h.feed fun x m => ⟨by simpa using (mem_filter.1 m).2, fun l => rcO_H ((g.ok on nd G0 al T 0 (by omega) nofun).1.rc x (mem_filter.1 m).1 l)⟩
/-- after an exact pass b of the list reader: only facts of the head reader's record; all of the lists' record; every spend of a plain note, by any software, with what follows -/
theorem looks (e : ∀ x, x ∈ b.S ↔ RcO o P Hs X k au vr bs x) (h : StoredH o P Hs X au vr k G dg (capD P bt Λ) bs ms tip a)
    (nc : ∀ w l, a.seen[w]? = some l → dg l = dg (X.lists o P G bs w) → l = X.lists o P G bs w) :
    ∃ a', X.day o P Hs au vr G dg bt Λ (P.x tip) (bs.length + 1) tip (X.indexH o P G dg k tip bs ms) (feed (b.S.filter (!·.rx)) a) = some a' ∧
      (∀ x ∈ b.S ++ a'.S, RcH o P Hs X au vr k bs ms x) ∧ ∀ x ∈ b.S ++ a'.S, x.rx = false → bt x = false → ∀ r ∈ bs, (X.sysH o P Hs au vr).hit x (vw o P X k r) = true →
        (r.1, x) ∈ a'.dead ∧ (X.sysH o P Hs au vr).next x (vw o P X k r) ⊆ a'.S := by
  have g := h.feed (l := b.S.filter (!·.rx)) fun x m => ⟨by simpa using (mem_filter.1 m).2, fun _ => rcO_H ((e x).1 (mem_filter.1 m).1)⟩
  have l : P.x tip * P.E ≤ tip := Nat.le_trans (Nat.div_mul_le_self ..) (by omega)
  obtain ⟨a', p, q, _, _, _, s, _⟩ := day_exact on nd G0 al T g l (Nat.min_le_right ..) nc
  refine ⟨a', p, forall_mem_append.2 ⟨fun x m => rcO_H ((e x).1 m), q⟩, fun x m n u r mr v => s x ((mem_append.1 m).elim (fun m => ?_) id) u r mr v⟩
  have lt : x.t < tip := Nat.lt_trans ((neat (k := k) on T).ord _ _ ((neat (k := k) on T).hit v)) (T.tip.2 r mr)
  have m0 : x ∈ (X.backH o P Hs au vr G tip (feed (b.S.filter (!·.rx)) a)).S := mem_filter.2 ⟨mem_append_right _ (mem_filter.2 ⟨m, by simp [n]⟩), decide_eq_true lt⟩
  have g := g.fork (h := tip) (tr' := tip) (Nat.min_le_right ..)
  unfold day at p; dsimp only at p
  generalize X.backH o P Hs au vr G tip (feed _ a) = a0, bs.length + 1 = j at p m0 g
  induction j generalizing a0 with
  | zero => cases p
  | succ j ih =>
    obtain ⟨d, p1, p2⟩ := Option.bind_eq_some_iff.1 p
    have S := sess_index (o := o) (X := X) (k := k) (dg := dg) (bs := bs) (ms := ms) (tr := tip) lzD (upD_ok (bt := bt) (Λ := Λ) G0 al l (X.backH o P Hs au vr G tip a0))
    have g1 := g.fork (h := tip) (tr' := tip) (Nat.min_le_right ..)
    have md : x ∈ d.S := (syncH_ok (c := 0) on nd G0 al T nofun (g1.ok on nd G0 al T) S (.of p1)).2.2.1.2 (mem_append_left _ (mem_filter.2 ⟨m0, decide_eq_true lt⟩))
    split at p2
    · cases p2; exact md
    · exact ih _ p2 md (.sess g1 S (.of p1))
/-- looks with no step counter in the statement -/
theorem looks_ends (e : ∀ x, x ∈ b.S ↔ RcO o P Hs X k au vr bs x) (h : StoredH o P Hs X au vr k G dg (capD P bt Λ) bs ms tip a)
    (nc : ∀ w l, a.seen[w]? = some l → dg l = dg (X.lists o P G bs w) → l = X.lists o P G bs w) :
    let Run := X.Day o P Hs au vr G dg bt Λ (P.x tip) tip (X.indexH o P G dg k tip bs ms) (feed (b.S.filter (!·.rx)) a)
    (∃ a', Run a') ∧ ∀ a', Run a' → (∀ x ∈ b.S ++ a'.S, RcH o P Hs X au vr k bs ms x) ∧ ∀ x ∈ b.S ++ a'.S, x.rx = false → bt x = false → ∀ r ∈ bs,
      (X.sysH o P Hs au vr).hit x (vw o P X k r) = true → (r.1, x) ∈ a'.dead ∧ (X.sysH o P Hs au vr).next x (vw o P X k r) ⊆ a'.S :=
  let ⟨a', p, q⟩ := looks on nd G0 al T e h nc; ⟨⟨a', .of p⟩, fun _ r => (Day.of p).det r ▸ q⟩
end LedgerRules.ChainCircuits.FeePay
#print axioms LedgerRules.ChainCircuits.FeePay.looks
#print axioms LedgerRules.ChainCircuits.FeePay.StoredT.feeds
