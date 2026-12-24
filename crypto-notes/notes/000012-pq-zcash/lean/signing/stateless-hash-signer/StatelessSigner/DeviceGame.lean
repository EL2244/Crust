import StatelessSigner.AbstractForgeryBound
import HashSignerSecurity.RomLens
/-! Derived seeds: the game of devices, and its simulation by a forger on one key. -/
set_option linter.unusedSectionVars false
open Finset BigOperators Classical
namespace HashSigs.Seed
open RandomFunctionGame (Ty)
open _root_.HashSigs.MarkingChances
/-- Devices, labels, masters, account words, other outputs under a master and under an account word. -/
structure DT where
  (Dev Lab Ms Sk X3 X4 : Type)
variable (t : Ty) (s : DT)
/-- acct d l none asks the key, acct d l (some (o, m)) a signature; either opens the account. -/
inductive DQ | acct (d : s.Dev) (l : s.Lab) (x : Option (t.O × t.M)) | dev (d : s.Dev) | corrupt (d : s.Dev)
inductive DA | acct (a : Ans t) (x : s.X4) | dev (x : s.X3) | master (m : s.Ms) | stop
abbrev Tab := (s.Lab → s.Sk) × s.X3
variable {t s}
/-- Labels of device d in the order of their first use. -/
noncomputable def lst {α : Type} (d : s.Dev) : List (DQ t s × α) → List s.Lab
  | [] => []
  | (.acct e l _, _) :: θ => if e = d ∧ l ∉ lst d θ then lst d θ ++ [l] else lst d θ
  | _ :: θ => lst d θ
section
variable {α : Type} (d : s.Dev)
theorem lst_pre (e) (θ : List (DQ t s × α)) : lst d θ <+: lst d (e :: θ) := by
  rcases e with ⟨_ | _ | _, _⟩ <;> simp only [lst] <;> (try split_ifs) <;> simp
theorem lst_nodup (θ : List (DQ t s × α)) : (lst d θ).Nodup := by
  induction θ with
  | nil => simp [lst]
  | cons e θ ih =>
    rcases e with ⟨_ | _ | _, _⟩ <;> simp only [lst] <;> (try split_ifs with h) <;> try exact ih
    exact List.Nodup.append ih (by simp) (by simpa using h.2)
theorem lst_ans (q) (a b : α) (θ : List (DQ t s × α)) : lst d ((q, a) :: θ) = lst d ((q, b) :: θ) := by
  cases q <;> rfl
theorem lst_mem (l x) (a : α) (θ : List (DQ t s × α)) : l ∈ lst d ((.acct d l x, a) :: θ) := by
  simp only [lst]; split_ifs with h <;> simp_all
theorem lst_run (adv : List (DQ t s × α) → DQ t s) (a) {k n} (h : k ≤ n) :
    lst d (run adv a k) <+: lst d (run adv a n) := by
  induction h with
  | refl => rfl
  | step _ ih => exact ih.trans (lst_pre d _ _)
theorem pre_get {β : Type} {l l' : List β} (h : l <+: l') {j : ℕ} {x} (g : l[j]? = some x) : l'[j]? = some x := by
  obtain ⟨r, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 g).1, g]
end
abbrev DH (t : Ty) (s : DT) := List (DQ t s × DA t s)
/-- The query names the account of rank j on device d. -/
def tgt (d : s.Dev) (j : ℕ) (η : DH t s) (q : DQ t s) : Prop :=
  ∃ l x, q = .acct d l x ∧ (lst d ((q, .stop) :: η))[j]? = some l
variable {d : s.Dev} {j : ℕ} {adv : DH t s → DQ t s} {l : s.Lab} {n : ℕ}
theorem tgt_iff {a} (h : (lst d (run adv a n))[j]? = some l) {k} (hk : k < n) :
    tgt d j (run adv a k) (adv (run adv a k)) ↔ ∃ x, adv (run adv a k) = .acct d l x := by
  have p := lst_run d adv a (show k + 1 ≤ n from hk)
  rw [run, lst_ans d _ _ .stop] at p
  constructor
  · rintro ⟨l', x, e, g⟩
    cases (pre_get p g).symm.trans h; exact ⟨x, e⟩
  · rintro ⟨x, e⟩
    refine ⟨l, x, e, ?_⟩
    rw [e] at p ⊢
    obtain ⟨i, hi⟩ := List.getElem?_of_mem (lst_mem d l x DA.stop (run adv a k))
    have := pre_get p hi
    rwa [← (List.getElem?_inj (List.getElem?_eq_some_iff.1 this).1 (lst_nodup d _)).1 (this.trans h.symm)]
theorem lab_congr {a b} (h : (lst d (run adv a n))[j]? = some l)
    (e : ∀ η q, ¬ tgt d j η q → (∀ x, q ≠ .acct d l x) → b η q = a η q) :
    (lst d (run adv b n))[j]? = some l := by
  have : ∀ k ≤ n, run adv b k = run adv a k ∨ (lst d (run adv b k))[j]? = some l := by
    intro k
    induction k with
    | zero => exact fun _ => .inl rfl
    | succ k ih =>
      intro hk
      rcases ih (by omega) with g | g
      · by_cases c : tgt d j (run adv a k) (adv (run adv a k))
        · obtain ⟨x, hx⟩ := (tgt_iff h hk).1 c
          obtain ⟨l', x', e', c⟩ := c
          cases hx.symm.trans e'
          right; rw [run, g, lst_ans d _ _ .stop]; exact c
        · left; rw [run, run, g, e _ _ c fun x hx => c ((tgt_iff h hk).2 ⟨x, hx⟩)]
      · exact .inr (pre_get (lst_pre d _ _) g)
  rcases this n le_rfl with g | g
  · rwa [g]
  · exact g

/-- The functions of Z, with h3, h4 and an adversary against devices. -/
structure Dv (t : Ty) (s : DT) (Tw Γ Sig C : Type) where
  Z : Setup t Tw Γ Sig Unit
  h3 : s.Ms → Tab s
  h4 : s.Sk → t.Seed × s.X4
  adv : C → DH t s → DQ t s
  out : C → DH t s → (s.Dev × s.Lab) × t.M × Sig
  n : ℕ
  /-- name that the one-key forger outputs when its account is not attacked -/
  off : t.U
def inq (u : t.U) : Option (t.O × t.M) → Qry t
  | none => .pub u
  | some x => .sign u x.1 x.2
namespace Dv
variable {Tw Γ Sig C : Type} (D : Dv t s Tw Γ Sig C) [Inhabited t.U]
noncomputable def byTab (T : s.Dev → Tab s) (cor : s.Dev → DA t s) : DQ t s → DA t s
  | .acct e l x => .acct (D.Z.real (fun _ => (D.h4 ((T e).1 l)).1) (inq default x)) (D.h4 ((T e).1 l)).2
  | .dev e => .dev (T e).2
  | .corrupt e => cor e
/-- The real oracles. -/
noncomputable def real (ms : s.Dev → s.Ms) := D.byTab (fun e => D.h3 (ms e)) fun e => .master (ms e)
abbrev Dc (s : DT) (C : Type) := C × (s.Dev → s.Ms)
noncomputable def hist (c : Dc s C) : DH t s := run (D.adv c.1) (fun _ => D.real c.2) D.n
def key (ms : s.Dev → s.Ms) (a : s.Dev × s.Lab) : Mat t := D.Z.mat1 (D.Z.B11 (D.h4 ((D.h3 (ms a.1)).1 a.2)).1)
/-- A forgery on the account of rank j of its device. -/
def WinAt (j : ℕ) (c : Dc s C) : Prop :=
  let f := D.out c.1 (D.hist c)
  D.Z.vf (D.Z.vk (D.key c.2 f.1)) f.2.1 f.2.2 ∧ ¬ asked (D.hist c) (.corrupt f.1.1) ∧
    (∀ o, ¬ asked (D.hist c) (.acct f.1.1 f.1.2 (some (o, f.2.1)))) ∧ (lst f.1.1 (D.hist c))[j]? = some f.1.2
/-- A forgery on one of the first r accounts of a device. -/
def Win (r : ℕ) (c : Dc s C) : Prop := ∃ j : Fin r, D.WinAt j c
def Budget (Q : ℕ) : Prop := ∀ c a e l,
  Set.ncard {x : t.O × t.M | asked (run (D.adv c) a D.n) (.acct e l (some x))} ≤ Q
noncomputable def redCr (c : Dc s C) : (t.P × List t.Val) × t.P × List t.Val :=
  let f := D.out c.1 (D.hist c)
  let κ := D.key c.2 f.1
  ((D.Z.sp f.2.2, D.Z.last (D.Z.vk κ) f.2.1 f.2.2), κ.p, D.Z.msg κ.W κ.S D.Z.A.top)

variable (d : s.Dev) (j : ℕ)
/-- Device d runs on the table F and is never opened. -/
noncomputable def loc (ms : s.Dev → s.Ms) (F : Tab s) :=
  D.byTab (fun e => if e = d then F else D.h3 (ms e)) fun e => if e = d then .stop else .master (ms e)
noncomputable def lab (c : Dc s C) (F : Tab s) : Option s.Lab :=
  (lst d (run (D.adv c.1) (fun _ => D.loc d c.2 F) D.n))[j]?
abbrev Ic (s : DT) (C : Type) := (Dc s C × Tab s) × s.X4
noncomputable def fw (η : DH t s) (q : DQ t s) : Qry t :=
  if tgt d j η q then match q with
    | .acct _ _ x => inq default x
    | _ => .pub default
  else .pub default
noncomputable def ansR (c : Ic s C) (η : DH t s) (q : DQ t s) (a : Ans t) : DA t s :=
  if tgt d j η q then .acct a c.2 else D.loc d c.1.1.2 c.1.2 q
noncomputable def replay (c : Ic s C) : Hist t → DH t s
  | [] => []
  | e :: θ => (D.adv c.1.1.1 (replay c θ), D.ansR d j c (replay c θ) (D.adv c.1.1.1 (replay c θ)) e.2) :: replay c θ
def onAcct (c : C) (η : DH t s) : Prop :=
  (D.out c η).1.1 = d ∧ (lst d η)[j]? = some (D.out c η).1.2 ∧ ¬ asked η (.corrupt d)
/-- The forger on one key: it forwards the queries on account (d, rank j) and answers the rest. -/
noncomputable def inner : Setup t Tw Γ Sig (Ic s C) :=
  { D.Z with
    adv := fun c θ => fw d j (D.replay d j c θ) (D.adv c.1.1.1 (D.replay d j c θ))
    out := fun c θ => (if D.onAcct d j c.1.1.1 (D.replay d j c θ) then default else D.off, (D.out c.1.1.1 (D.replay d j c θ)).2)
    n := D.n }
noncomputable def rr (c : Ic s C) (f : Qry t → Ans t) (k : ℕ) : DH t s :=
  run (D.adv c.1.1.1) (fun η q => D.ansR d j c η q (f (fw d j η q))) k
theorem replay_run (c f k) : D.replay d j c (run ((D.inner d j).adv c) (fun _ => f) k) = D.rr d j c f k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [run, rr, replay, inner] at ih ⊢; rw [ih]
theorem inner_congr {c c' f} (e : c'.1.1.1 = c.1.1.1) (k) (h : ∀ i < k, D.rr d j c' f i = D.rr d j c f i) :
    run ((D.inner d j).adv c') (fun _ => f) k = run ((D.inner d j).adv c) (fun _ => f) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have a := D.replay_run d j c f k
    have b := D.replay_run d j c' f k
    have := ih fun i hi => h i (by omega)
    rw [this, h k (by omega), ← a] at b
    have g : (D.inner d j).adv c' (run ((D.inner d j).adv c) (fun _ => f) k) =
        (D.inner d j).adv c (run ((D.inner d j).adv c) (fun _ => f) k) := by
      show fw d j _ _ = fw d j _ _; rw [b, e]
    rw [run, run, this, g]
theorem asked_inner {c f k q} (h : asked (run ((D.inner d j).adv c) (fun _ => f) k) q) :
    q = .pub default ∨ ∃ l x, q = .sign default x.1 x.2 ∧ (lst d (D.rr d j c f k))[j]? = some l ∧
      asked (D.rr d j c f k) (.acct d l (some x)) := by
  induction k with
  | zero => obtain ⟨_, h⟩ := h; cases h
  | succ k ih =>
    rcases MarkingChances.asked_cons.1 h with h | h
    · change q = fw d j _ (D.adv _ _) at h
      rw [replay_run] at h; unfold fw at h
      split_ifs at h with g
      · obtain ⟨l, x, e, g⟩ := g
        rw [e] at h
        cases x with
        | none => exact .inl h
        | some x => exact .inr ⟨l, x, h, by rw [rr, run, lst_ans d _ _ .stop]; exact g,
            MarkingChances.asked_cons.2 (.inl e.symm)⟩
      · exact .inl h
    · exact (ih h).imp_right fun ⟨l, x, a, b, e⟩ =>
        ⟨l, x, a, pre_get (lst_pre d _ _) b, MarkingChances.asked_cons.2 (.inr e)⟩
theorem loc_update (ms) (F : Tab s) (l k q) (h : ∀ x, q ≠ .acct d l x) :
    D.loc d ms (Function.update F.1 l k, F.2) q = D.loc d ms F q := by
  rcases q with ⟨e, l', x⟩ | e | e <;> simp only [loc, byTab] <;> split_ifs with g <;> try rfl
  subst g
  simp only [Function.update_of_ne (show l' ≠ l from fun e => h x (e ▸ rfl))]
variable {d j}
theorem lab_update {c F l} (h : D.lab d j c F = some l) (k) :
    D.lab d j c (Function.update F.1 l k, F.2) = some l := lab_congr h fun _ q _ g => D.loc_update d _ _ _ _ q g
theorem lab_rr {c F l} (h : D.lab d j c F = some l) (x f) : (lst d (D.rr d j ((c, F), x) f D.n))[j]? = some l :=
  lab_congr h fun _ _ g _ => if_neg g
theorem rr_update {c F l} (h : D.lab d j c F = some l) (k x f) {i} (hi : i ≤ D.n) :
    D.rr d j ((c, Function.update F.1 l k, F.2), x) f i = D.rr d j ((c, F), x) f i := by
  refine HashSigs.run_congr _ _ _ _ fun y hy => ?_
  unfold ansR; split_ifs with g
  · rfl
  · exact D.loc_update d _ _ _ _ _ fun z hz => g ((tgt_iff (D.lab_rr h x f) (by omega)).2 ⟨z, hz⟩)
theorem rr_real {c F l} (h : D.lab d j c F = some l) :
    D.rr d j ((c, F), (D.h4 (F.1 l)).2) (D.Z.real fun _ => (D.h4 (F.1 l)).1) D.n =
      run (D.adv c.1) (fun _ => D.loc d c.2 F) D.n := by
  refine HashSigs.run_congr _ _ _ _ fun y hy => ?_
  unfold ansR fw; split_ifs with g
  · obtain ⟨x, e⟩ := (tgt_iff h hy).1 g
    rw [e]; simp only [loc, byTab, if_true]
  · rfl
theorem loc_real {c : Dc s C} (h : ¬ asked (D.hist c) (.corrupt d)) :
    run (D.adv c.1) (fun _ => D.loc d c.2 (D.h3 (c.2 d))) D.n = D.hist c := by
  apply MarkingChances.run_congr
  rintro (⟨e, l, x⟩ | e | e) hq <;> simp only [loc, real, byTab] <;> split_ifs with g <;> try rfl
  all_goals subst g
  · rfl
  · rfl
  · exact absurd hq h
theorem loc_ms (ms m F) : D.loc d (Function.update ms d m) F = D.loc d ms F := by
  unfold loc; congr 1 <;> funext e <;> split_ifs with g <;> simp only [Function.update_of_ne, g, ne_eq, not_false_eq_true]
end Dv
end HashSigs.Seed
