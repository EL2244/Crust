import Common.OracleGames.Proof.Move
import Common.Tools.OracleTable
import Vrf.Hash.Lottery.Proof.Paint
/-! # Tables that are drawn early, and cells that change their names -/
noncomputable section
namespace Vrf.Hash.Lottery
open Classical Common Function Common.Subgaussian Common.Prog
variable {Q Z Z' W C En Y α β σ τ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}

theorem bind_leaves {P : α → Prop} {p : Prog Z V α} {f g : α → Prog Z V β} (h : Leaves P p) (e : ∀ a, P a → f a = g a) :
    p >>= f = p >>= g := by
  induction p with
  | ret a => exact e a h
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (h b))
theorem leaves_all {P : α → Prop} (h : ∀ a, P a) (p : Prog Z V α) : Leaves P p := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_bind {P : α → Prop} {P' : β → Prop} {p : Prog Z V α} {f : α → Prog Z V β} (h : Leaves P p)
    (e : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact e a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_map {P : β → Prop} {f : α → β} (h : ∀ a, P (f a)) (p : Prog Z V α) : Leaves P (f <$> p) :=
  leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) p) fun a _ => h a
theorem leaves_via {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) (f : (z : Z) → Prog Z' V' (V z)) : Leaves P (p.via f) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun r _ => ih r (h r)
/-- Two hosts that agree under an invariant. -/
theorem serve_inv (abs : σ → τ) (I : σ → Prop) {h : (x : Q) → σ → Prog Z V (R x × σ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)}
    (e : ∀ x s, I s → (fun r => (r.1, abs r.2)) <$> h x s = h' x (abs s) ∧ Leaves (I ·.2) (h x s)) (p : Prog Q R α) (s : σ) (hs : I s) :
    Prod.fst <$> p.serve h s = Prod.fst <$> p.serve h' (abs s) := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih _ s hs]
  | hc x k ih =>
    simp only [serve_seq, serve_call, ← (e x s hs).1, bind_map_left, _root_.map_bind]
    exact bind_leaves (e x s hs).2 fun r hr => ih _ _ hr
/-- Each call meets P. -/
def Only (P : Z → Prop) : Prog Z V α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Only P (k b)
  | .ask x k => P x ∧ ∀ r, Only P (k r)
theorem Only.bind {P : Z → Prop} {p : Prog Z V α} {f : α → Prog Z V β} (h : Only P p) (e : ∀ a, Only P (f a)) : Only P (p >>= f) := by
  induction p with
  | ret a => exact e a
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun b => ih b (h.2 b)⟩
theorem Only.map {P : Z → Prop} {p : Prog Z V α} (f : α → β) (h : Only P p) : Only P (f <$> p) := h.bind fun _ => trivial
theorem Only.via {P : Z → Prop} {P' : Z' → Prop} {p : Prog Z V α} {f : (z : Z) → Prog Z' V' (V z)} (h : Only P p)
    (e : ∀ z, P z → Only P' (f z)) : Only P' (p.via f) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact (e x h.1).bind fun r => ih r (h.2 r)
theorem Only.all (p : Prog Z V α) : Only (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩
def Sim.only (P : Z → Prop) : Sim (Prog Z V) Id := ⟨fun p _ => Only P p, fun _ => trivial, fun {_ _ _ a _ _} h k => h.bind fun b => k b⟩
theorem Only.held {P : Z → Prop} {ν : (z : Z) → PMF (V z)} {p : Prog Z V α} (h : Only P p) {T : Tab V}
    {r} (hr : r ∈ (lawWith (ro ν) p T).support) (z) (n : r.2 z ≠ none) : T z ≠ none ∨ P z := by
  induction p generalizing T with
  | ret a => cases (PMF.mem_support_pure_iff ..).1 hr; exact .inl n
  | draw q k ih => obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) hb
  | ask x k ih =>
    obtain ⟨u, hu, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    refine (ih u.1 (h.2 _) hb).elim (fun n => ?_) .inr
    by_cases e : z = x
    · exact .inr (e ▸ h.1)
    · rw [(mem_ro ν hu).1, update_of_ne e] at n; exact .inl n
theorem lazy_seq (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (f : α → Prog Z V β) (T : Tab V) :
    lazy ν (p >>= f) T = (lawWith (ro ν) p T).bind fun r => lazy ν (f r.1) r.2 := by
  simp only [lazy_eq_lawWith]; exact (congrArg _ (lawWith_seq (ro ν) p f T)).trans (PMF.map_bind ..)
theorem lazy_old (ν : (z : Z) → PMF (V z)) {z} (k : V z → Prog Z V α) {t v} (h : t z = some v) : lazy ν (.ask z k) t = lazy ν (k v) t := by
  rw [lazy, h]
/-- Two families of laws as one. -/
def both (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) : (z : Z ⊕ Z') → PMF (Two V V' z) | .inl z => ν z | .inr z => ν' z

/-! ## Early draws -/
/-- Each cell is a known value or a point of an oracle. -/
def fill (f : C → Y ⊕ W) : (c : Z ⊕ C) → Prog (Z ⊕ W) (Two V fun _ => Y) (Two V (fun _ => Y) c)
  | .inl z => .ask (.inl z) .ret
  | .inr c => (f c).elim .ret fun w => .ask (.inr w) .ret
def fix (G : C → Y) : (c : Z ⊕ C) → Prog Z V (Two V (fun _ => Y) c) | .inl z => .ask z .ret | .inr c => .ret (G c)
theorem lazy_fill [Fintype C] (ν : (z : Z) → PMF (V z)) (ω : W → PMF Y) (f : C → Y ⊕ W)
    (hf : ∀ c c' w, f c = .inr w → f c' = .inr w → c = c') (p : Prog (Z ⊕ C) (Two V fun _ => Y) α) (T : Tab V) (T' : W → Option Y) :
    lazy (both ν ω) (p.via (fill f)) (join T T') = (pi fun c => (f c).elim .pure ω).bind fun G =>
      lazy ν (p.via (fix fun c => (f c).elim id fun w => (T' w).getD (G c))) T := by
  induction p generalizing T T' with
  | ret a => exact (PMF.bind_const ..).symm
  | draw q k ih => simp only [Prog.via, lazy, ih]; exact PMF.bind_comm ..
  | ask x k ih =>
    rcases x with z | c
    · show lazy _ (.ask (Sum.inl z) _) _ = PMF.bind _ fun G => lazy ν (.ask z _) T
      cases h : T z with
      | some v => simp only [lazy_old _ _ h]; exact (lazy_old _ _ (show join T T' (.inl z) = _ from h)).trans (ih v T T')
      | none =>
        simp only [Terms.lazy_new _ _ h]
        rw [Terms.lazy_new _ _ (show join T T' (.inl z) = _ from h), PMF.bind_comm]
        exact congrArg _ (funext fun v => (congrArg _ (join_left ..).symm).trans (ih v ..))
    · simp only [Prog.via, fill, fix]
      cases h : f c with
      | inl y => exact ih y T T'
      | inr w =>
        show lazy _ (.ask (Sum.inr w) _) _ = _
        cases h' : T' w with
        | some v => exact (lazy_old _ _ (show join T T' (.inr w) = _ from h')).trans ((ih v T T').trans (by simp [h', Prog.bind]))
        | none =>
          rw [Terms.lazy_new _ _ (show join T T' (.inr w) = _ from h')]
          conv_rhs => rw [← update_eq_self c fun c => (f c).elim PMF.pure ω, pi_update, PMF.bind_bind, h]
          refine congrArg _ (funext fun v => (congrArg _ (join_right ..).symm).trans ((ih v ..).trans ?_))
          rw [PMF.bind_map]
          refine congrArg _ (funext fun G => ?_)
          simp only [comp, Sum.elim_inr, h', update_self, Option.getD_none, Prog.bind]
          congr 3; funext c'
          by_cases e : c' = c
          · simp [e, h, h']
          · cases h2 : f c' with
            | inl y => rfl
            | inr w' => simp [update_of_ne e, update_of_ne (show w' ≠ w from fun n => e (hf _ _ _ (n ▸ h2) h))]
theorem lazy_early [Fintype C] (ν : (z : Z) → PMF (V z)) (ω : W → PMF Y) (f : C → Y ⊕ W)
    (hf : ∀ c c' w, f c = .inr w → f c' = .inr w → c = c') (p : Prog (Z ⊕ C) (Two V fun _ => Y) α) :
    lazy (both ν ω) (p.via (fill f)) (fun _ => none) =
      (pi fun c => (f c).elim .pure ω).bind fun G => lazy ν (p.via (fix G)) fun _ => none := by
  refine (congrArg _ (funext fun c => by cases c <;> rfl)).trans ((lazy_fill ν ω f hf p _ fun _ => none).trans ?_)
  refine bind_congr_support _ fun G hG => ?_
  congr 3; funext c
  have := Finset.prod_ne_zero_iff.1 hG c (Finset.mem_univ c)
  cases h : f c with
  | inl y => simp only [h] at this; exact ((PMF.mem_support_pure_iff ..).1 this).symm
  | inr w => rfl

/-! ## New names -/
variable {U : W → Type}
/-- An entry is read at its own point, or at the cell that lab names. -/
def shift (lab : En → Option C) : (z : W ⊕ En) → Prog ((W ⊕ En) ⊕ C) (Two (Two U fun _ => Y) fun _ => Y) (Two U (fun _ => Y) z)
  | .inl w => .ask (.inl (.inl w)) .ret
  | .inr x => (lab x).elim (.ask (.inl (.inr x)) .ret) fun c => .ask (.inr c) .ret
def view (lab : En → Option C) (T : Tab (Two (Two U fun _ : En => Y) fun _ : C => Y)) : Tab (Two U fun _ : En => Y)
  | .inl w => T (.inl (.inl w))
  | .inr x => (lab x).elim (T (.inl (.inr x))) fun c => T (.inr c)
theorem view_inr (lab : En → Option C) (T : Tab (Two (Two U fun _ : En => Y) fun _ : C => Y)) (x : En) :
    view lab T (.inr x) = (lab x).elim (T (.inl (.inr x))) fun c => T (.inr c) := rfl
variable (ν : (w : W) → PMF (U w)) (μ : PMF Y)
theorem ro_shift {lab : En → Option C} (hl : ∀ x x' c, lab x = some c → lab x' = some c → x = x') (z : W ⊕ En) (T) :
    (lawWith (ro (both (both ν fun _ => μ) fun _ => μ)) (shift lab z) T).map (fun r => (r.1, view lab r.2)) =
      ro (both ν fun _ => μ) z (view lab T) := by
  rcases z with w | x
  · show (lawWith _ (call _) T).map _ = _
    rw [lawWith_call]
    cases h : T (.inl (.inl w)) with
    | some v => rw [ro_some _ h, ro_some _ (show view lab T (.inl w) = _ from h), PMF.pure_map]
    | none =>
      rw [ro_none _ h, ro_none _ (show view lab T (.inl w) = _ from h), PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun v => congrArg _ (funext fun z => ?_))
      rcases z with w' | x
      · by_cases e : w' = w
        · subst e; simp [view]
        · simp [view, e]
      · rw [Terms.upd_ne (by simp)]; simp only [view_inr]; cases lab x <;> simp
  · rw [shift]
    cases hx : lab x with
    | none =>
      show (lawWith _ (call _) T).map _ = _
      have a : view lab T (.inr x) = T (.inl (.inr x)) := by simp [view, hx]
      rw [lawWith_call]
      cases h : T (.inl (.inr x)) with
      | some v => rw [ro_some _ h, ro_some _ (a.trans h), PMF.pure_map]
      | none =>
        rw [ro_none _ h, ro_none _ (a.trans h), PMF.map_comp]
        refine congrArg (PMF.map · _) (funext fun v => congrArg _ (funext fun z => ?_))
        rcases z with w' | x'
        · simp [view]
        · by_cases e : x' = x
          · subst e; simp [view, hx]
          · rw [Terms.upd_ne (by simpa)]; simp only [view_inr]; cases lab x' <;> simp [e]
    | some c =>
      show (lawWith _ (call _) T).map _ = _
      have a : view lab T (.inr x) = T (.inr c) := by simp [view, hx]
      rw [lawWith_call]
      cases h : T (.inr c) with
      | some v => rw [ro_some _ h, ro_some _ (a.trans h), PMF.pure_map]
      | none =>
        rw [ro_none _ h, ro_none _ (a.trans h), PMF.map_comp]
        refine congrArg (PMF.map · _) (funext fun v => congrArg _ (funext fun z => ?_))
        rcases z with w' | x'
        · simp [view]
        · by_cases e : x' = x
          · subst e; simp [view, hx]
          · rw [Terms.upd_ne (by simpa)]; simp only [view_inr]
            cases h2 : lab x' with
            | none => simp
            | some c' => simp [show c' ≠ c from fun n => e (hl _ _ _ (n ▸ h2) hx)]
theorem lawWith_shift {lab : En → Option C} (hl : ∀ x x' c, lab x = some c → lab x' = some c → x = x')
    (p : Prog (W ⊕ En) (Two U fun _ => Y) α) (T) :
    (lawWith (ro (both (both ν fun _ => μ) fun _ => μ)) (p.via (shift lab)) T).map (fun r => (r.1, view lab r.2)) =
      lawWith (ro (both ν fun _ => μ)) p (view lab T) := by
  rw [lawWith_via]; exact lawWith_abs (view lab) (ro_shift ν μ hl) p T
/-- The names may change with the host's state, as long as the tables read the same. -/
theorem lazy_shift (lab : σ → En → Option C) (hl : ∀ s x x' c, lab s x = some c → lab s x' = some c → x = x')
    (h : (x : Q) → σ → Prog (W ⊕ En) (Two U fun _ => Y) (R x × σ)) (J : σ → Tab _ → Prop)
    (hJ : ∀ x s T, J s T → ∀ r ∈ (lawWith (ro (both (both ν fun _ => μ) fun _ => μ)) ((h x s).via (shift (lab s))) T).support,
      J r.1.2 r.2 ∧ view (lab r.1.2) r.2 = view (lab s) r.2) (p : Prog Q R α) (s T) (hs : J s T) :
    lazy (both ν fun _ => μ) (p.serve h s) (view (lab s) T) =
      lazy (both (both ν fun _ => μ) fun _ => μ) (p.serve (fun x s => (h x s).via (shift (lab s))) s) T := by
  induction p generalizing s T with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b s T hs)
  | ask x k ih =>
    refine (lazy_seq ..).trans (Eq.trans ?_ (lazy_seq ..).symm)
    rw [← lawWith_shift ν μ (hl s), PMF.bind_map]
    exact bind_congr_support _ fun r hr => ((hJ x s T hs r hr).2 ▸ ih _ _ _ (hJ x s T hs r hr).1 :)
end Vrf.Hash.Lottery
