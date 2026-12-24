import Ledger.Games
import Ledger.ForgeryBoundLemmas
/-! The games as one adaptive game, for any memo -/
namespace PrunedLedger
section
variable (P : Params) (H : Hash Nat) (S : Scheme Nat)
def SweepAcceptedMemo (K : Keys Nat) (r k : Nat) (N : Note Nat) (pk z : Nat) (memo : List Nat) (ch : WChain) : Prop :=
  let q := sweep P k N pk ch.length
  Wd P H ch → ch.length + 1 < 2 ^ P.d' → Accept P H K ch.pub k N →
  ep P ch.length ≤ born ch.pub ((N.tri H).cm H) / P.E + P.K →
  q.Ok P H K ∧ Alone P H S K r q z memo ch ch.length 0 ∧
  (pform P H S K r q z memo ch.pub ch.length 0).ins = [K.full H k N]
namespace Forge
variable {U n : Nat}
/-- the adversary: requests to devices, corruptions, and at the end an account and an output -/
inductive AdvG (U : Nat) | out (a : Fin U) (o : Out)
  | ask (a : Fin U) (R : Run Nat) (k : Option Nat → AdvG U) | corrupt (a : Fin U) (k : Nat → AdvG U)
open Classical in
/-- a row is won on the true log, for a note of the uncorrupted account a, and the finder is silent -/
noncomputable def winsG (sk : Fin U → Fin n) : AdvG U → List (Run Nat) → List (Fin U) → Bool
  | .out a o, runs, cor => a ∉ cor ∧ o.runs = runs ∧ o.o.2.1 = S.pub (sigKey H (sk a)) ∧ o.Legal P H S ∧
      o.Wins P H S ∧ finder H (o.calls P H S) = none
  | .ask a R k, runs, cor => match toSign P H (S.pub (sigKey H (sk a))) R with
    | some m => winsG sk (k (some (S.sign (sigKey H (sk a)) m))) (R :: runs) cor
    | none => winsG sk (k none) runs cor
  | .corrupt a k, runs, cor => winsG sk (k (sk a)) runs (a :: cor)
def AdvG.form : AdvG U → AdvY U
  | .out a o => .out a o.X | .ask a R k => .ask a R fun s => (k s).form | .corrupt a k => .corrupt a fun x => (k x).form
theorem form_win (hP : P.Ok) (hS : S.Correct) (sk : Fin U → Fin n) (B : AdvG U) :
    ∀ runs cor, winsG P H S sk B runs cor → forgesY P H S sk B.form runs cor := by
  induction B with
  | out a o =>
    intro runs cor h
    simp only [winsG, decide_eq_true_eq] at h
    obtain ⟨c, rfl, e, l, w, f⟩ := h
    exact decide_eq_true ⟨c, e ▸ games hP hS o (finder_none.1 f) l w⟩
  | ask a R k ih =>
    intro runs cor h
    simp only [winsG, AdvG.form, forgesY] at h ⊢
    cases e : toSign P H (S.pub (sigKey H (sk a))) R <;> rw [e] at h <;> exact ih _ _ _ h
  | corrupt a k ih => exact fun runs cor h => ih _ _ _ h
end Forge
end
variable {P : Params} {H H' : Hash Nat} {S : Scheme Nat} {K : Keys Nat} {r z : Nat} {memo : List Nat} {ch : WChain}
theorem sweep_accepted_memo (hP : P.Ok) (hH : Inj H) (hS : S.Correct) (hr : K.avk = S.pub r) (k N pk z memo ch) :
    SweepAcceptedMemo P H S K r k N pk z memo ch := by
  unfold SweepAcceptedMemo
  intro q W h a age
  obtain ⟨x, hx, m⟩ := mem_made.1 ((W.credited_iff hP hH).1 a.2).1
  have R := W.1.ring hx
  have v : N.v ≤ P.M := R.makes_le hP m
  have n : 1 ≤ P.nmax := R.1.1.trans R.1.2.1
  have ok : q.Ok P H K := by simp [Req.Ok, q, sweep, Req.n, v, n]; exact a.1
  have i : (pform P H S K r q z memo ch.pub ch.length 0).ins = [K.full H k N] :=
    List.perm_singleton.1 (build_ins hP)
  refine ⟨ok, spend_alone hP hH hS hr q z memo ch _ _ W h ok ⟨by simp, ?_, le_rfl, le_rfl, fun y hy => ?_, .inl rfl,
    fun c hc => ?_⟩, i⟩
  · have := heights hP ch.length; have := hP.L; rw [pub_len]; omega
  · obtain rfl := List.mem_singleton.1 hy
    exact ⟨a.2, by rw [List.take_of_length_le (by simp)]; exact a.2.1⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
    have s : (pcell P H K q z id j).ins.Sublist [K.full H k N] := by
      rw [← i, WForm.ins, pform, build_c]
      have := sub_flat (fun j => ((pform P H S K r q z memo ch.pub ch.length 0).v j).ins)
        (List.singleton_sublist.2 hj)
      simp only [pform, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        build_v (List.mem_range.1 hj)] at this
      exact this
    have e : (K.full H k N).cm H = (N.tri H).cm H := by
      rw [Full.cm, Full.tri, full_note ok (y := (k, N)) (by simp [q, sweep])]
    rcases List.sublist_singleton.1 s with s | s <;> rw [s] <;> simp
    rw [e]; omega
theorem loc_sweep_accepted_memo (hP : P.Ok) {k N pk} (h : Agree H H' (callsV P H ch ++ planCalls P H K (sweep P k N pk ch.length) z memo
      (psig P H S K r (sweep P k N pk ch.length) z memo) ch.pub ch.length 0))
    (c : SweepAcceptedMemo P H' S K r k N pk z memo ch) : SweepAcceptedMemo P H S K r k N pk z memo ch := by
  intro w l a e
  have p := planL hP (by exact Nat.le_refl 1) w.1 h
  simp only [planCalls, ag_append, ag_flat] at h
  have hi := h.2.1.1.2 (k, N) (List.mem_singleton.2 rfl)
  have g := Keys.loc hi
  obtain ⟨c1, c2, c3⟩ := c (p.c.wd.2 w) l ((accept_loc w.1.1 hi (List.Subset.refl _)).2 a) (by rw [g.2.1]; exact e)
  exact ⟨p.ok.1 c1, p.alone c2, by rw [p.form, g.1] at c3; exact c3⟩
theorem one_form (hP : P.Ok) {an} {Y : WForm} {runs : List (Run Nat)} {o : Own} {f}
    (c : Clean H (Y.calls P H ++ runs.flatMap (·.calls P H) ++ o.calls H [f])) (rY : Ring P H an Y)
    (sY : Y.WitS P H S) (ok : ∀ R ∈ runs, R.Ok P H) (of : o.1.Of H o.2.1 o.2.2) (nf : NoForgery H S runs o.2.1 Y)
    (m : o.1.nf H f ∈ Y.shows) : ∃ R ∈ runs, R.avk = o.2.1 ∧ R.eff = Y.eff ∧ ∃ v, R.Lists { o.1.note H with v := v } := by
  obtain ⟨G, i, g⟩ := transfer c
  simp only [WForm.calls, ag_append] at g
  obtain ⟨⟨⟨xv, xs⟩, rs⟩, lo⟩ := g
  have fX := WForm.locV xv
  have r := fun R hR => Run.loc (ag_flat.1 rs R hR)
  have ls := WForm.locS (P := P) (S := S) fX.tx xs
  have lo := Own.loc lo
  obtain ⟨N', m', e⟩ := PairsOk.nf i (((fX.ring _).2 rY).pairs hP) (lo.2.nf f (by simp) ▸ m)
  obtain ⟨e1, e2, e3, e4⟩ := (Full.mk_inj i).1 e
  have pk := (Full.pk_inj i).2 ⟨e2.symm, e1.symm⟩
  obtain ⟨R, hR, a, t, -, l⟩ := listed hP i ((fX.ring _).2 rY) (ls.1.2 sY) (fun R hR => (r R hR).ok.2 (ok R hR))
    ((ls.2 _ _ r).2 nf) (lo.1.2 of) m' pk
  exact ⟨R, hR, a, t.1, N'.v, by simpa only [Full.note, pk, e3, e4, lo.2.pk] using l⟩
end PrunedLedger
