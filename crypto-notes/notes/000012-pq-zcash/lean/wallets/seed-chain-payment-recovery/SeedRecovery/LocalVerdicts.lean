import SeedRecovery.AcceptFacts
import SeedRecovery.LiveBranches
/-! A verdict reads its bundle and Rec below (any chain, no hash premise); credited values are at most MAX. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.SeedWallet.Ver
open List LedgerRules.Safe.SeedWalletLaws
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : Ver W} {au vr : W} {a m b : List (SeedWallet.Ev W)} {ρ : Rw W}
/-- an event of block t, of a bundle below i -/
def Oth (t i : Nat) (e : SeedWallet.Ev W) : Prop := e.t = t ∧ match e with | .sp _ k _ => k < i | .own _ k .. => k < i | _ => True
variable (o P Hs X au vr) in
def verdict (s : List (SeedWallet.Ev W)) (l : List (Rw W)) : List (SeedWallet.Ev W) := (X.run o P Hs au vr s l).drop s.length
variable (on : X.off 25 = false)
include on
theorem evs_skip (h : ∀ e ∈ m, Oth ρ.t ρ.i e) : X.evs o P Hs au vr (a ++ m ++ b) ρ = X.evs o P Hs au vr (a ++ b) ρ := by
  have c : ∀ x ∈ crs m, ¬ x.t < ρ.t := fun x u => by have : x.t = _ := (h _ (mem_crs.1 u)).1; omega
  have d : ∀ x ∈ outs m, ¬ x.t < ρ.t := fun x u => by have : x.t = _ := (h _ (mem_outs.1 u)).1; omega
  have ca : ∀ u v : List (SeedWallet.Ev W), crs (u ++ v) = crs u ++ crs v := fun _ _ => filterMap_append
  have oa : ∀ u v : List (SeedWallet.Ev W), outs (u ++ v) = outs u ++ outs v := fun _ _ => filterMap_append
  have e1 : X.listed (a ++ m ++ b) ρ.t = X.listed (a ++ b) ρ.t := by
    simp only [listed, ca, filterMap_append]; rw [filterMap_eq_nil_iff (l := crs m) |>.2 fun x u => by simp [on, c x u], append_nil]
  have e2 : spent o P Hs au vr (a ++ m ++ b) ρ = spent o P Hs au vr (a ++ b) ρ := by
    simp only [spent, ca, filter_append]; rw [filter_eq_nil_iff (l := crs m) |>.2 fun x u => by simp [c x u], append_nil]
  have e3 : X.tries o vr (a ++ m ++ b) ρ = X.tries o vr (a ++ b) ρ := by
    simp only [tries, oa, filter_append]; rw [filter_eq_nil_iff (l := outs m) |>.2 fun x u => by simp [d x u], append_nil]
  have e4 : spends m ρ.t ρ.i = false := any_eq_false.2 fun e u => by have := (h e u).2; cases e <;> simp at this ⊢; omega
  have e5 : ∀ r, m.contains (.own ρ.t ρ.i r true) = false := fun r => Bool.eq_false_iff.2 fun u => Nat.lt_irrefl _ (h _ (contains_iff_mem.1 u)).2
  simp only [spends] at e4
  simp only [evs, thin, own, own1, reads, e1, e2, e3, spends, any_append, contains_append, e4, e5, Bool.or_false]
theorem run_skip {t i} (h : ∀ e ∈ m, Oth t i e) : ∀ {l : List (Rw W)} {b}, (∀ ρ ∈ l, ρ.t = t ∧ ρ.i = i) → ∃ v, X.run o P Hs au vr (a ++ m ++ b) l = a ++ m ++ b ++ v ∧
    X.run o P Hs au vr (a ++ b) l = a ++ b ++ v ∧ ∀ e ∈ v, Oth t (i + 1) e
  | [], _, _ => ⟨[], by simp [run], by simp [run], nofun⟩
  | ρ :: l, b, g => by
    obtain ⟨rfl, rfl⟩ := g ρ (.head _)
    obtain ⟨v, x, y, z⟩ := run_skip h (l := l) (b := b ++ X.evs o P Hs au vr (a ++ b) ρ) fun ρ u => g ρ (.tail _ u)
    refine ⟨X.evs o P Hs au vr (a ++ b) ρ ++ v, by rw [run_cons, evs_skip on h, append_assoc, x]; simp, by rw [run_cons, append_assoc, y]; simp,
      forall_mem_append.2 ⟨fun e u => ⟨evs_t u, ?_⟩, z⟩⟩
    cases e <;> simp [evs, own, own1] at u ⊢ <;> grind
theorem Rec_local {ch : List (List (Body W))} {l} : X.Rec o P Hs au vr (ch ++ [l]) =
    X.Rec o P Hs au vr ch ++ l.zipIdx.flatMap fun y => X.verdict o P Hs au vr (X.Rec o P Hs au vr ch) (X.rowsB o ch.length y.2 y.1) := by
  have : ∀ (l : List (Body W)) i m a, (∀ e ∈ m, Oth ch.length i e) → X.run o P Hs au vr (a ++ m) ((l.zipIdx i).flatMap fun y => X.rowsB o ch.length y.2 y.1) =
      a ++ m ++ (l.zipIdx i).flatMap fun y => X.verdict o P Hs au vr a (X.rowsB o ch.length y.2 y.1) := fun l => by
    induction l with
    | nil => simp [run]
    | cons y l ih =>
      intro i m a h
      obtain ⟨v, x, w, z⟩ := run_skip (o := o) (P := P) (Hs := Hs) (au := au) (vr := vr) (a := a) (b := []) on h (l := X.rowsB o ch.length i y) fun _ u => Safe.SeedWalletLaws.rowsB_pl u
      simp only [append_nil] at x w
      rw [zipIdx_cons, flatMap_cons, flatMap_cons, run_append, x, append_assoc, ih (i + 1) _ a (forall_mem_append.2 ⟨fun e u => ⟨(h e u).1, by
        have := (h e u).2; cases e <;> simp at this ⊢ <;> omega⟩, z⟩), verdict, w]; simp
  have g := this l 0 [] (X.Rec o P Hs au vr ch) nofun
  rw [append_nil] at g; rw [← g]; simp [Rec, rows, zipIdx_append, run_append]
end LedgerRules.ChainCircuits.SeedWallet.Ver
namespace LedgerRules.Safe.SeedWalletLaws
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet List Fam
theorem credit_max {W} [DecidableEq W] {o : Ops W} {P Hs} {F : Fam o P Hs} {Sg D lv vs ZB M ex X au vr x} (c : Cx o P D) (L : Law o P X) (H : F.OkY Sg D lv vs ZB.flatten M ex)
    (l : Lay ZB) (h : .cr x ∈ X.Rec o P Hs au vr (chOf ZB)) (k : crC o X au vr x ⊆ D) : x.nt.v ≤ P.MAX := by
  obtain ⟨_, _, _, _, a, f⟩ := Rec_sound L h; obtain ⟨z, az, rfl, _⟩ := l.at a; have b := (H.body z az.mem).1
  obtain ⟨n, m, e⟩ := b.leaf (cx c _) f.leaf.2 ⟨_, crC_note k (.head _), rfl⟩; obtain ⟨u, _, v, _⟩ := b.made (cx c _) m
  exact (c.cm u (crC_note k (.head _)) e).2.2 ▸ v
end LedgerRules.Safe.SeedWalletLaws
#print axioms LedgerRules.ChainCircuits.SeedWallet.Ver.Rec_local
#print axioms LedgerRules.Safe.SeedWalletLaws.credit_max
