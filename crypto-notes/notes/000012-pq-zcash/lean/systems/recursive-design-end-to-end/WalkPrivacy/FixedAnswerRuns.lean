import WalkPrivacy.GameDefs
import NodeHiding.RetryLaw
/-! Runs of 𝒢* on fixed answers. -/
open Classical
noncomputable section
namespace WalkPrivacy
open Reproofs Law MaskedHiding Adv NodeHiding
open PrunedLedger (Params Scheme Pair Reply Rec Hon Box Env Form Chain Note Inst Wit Call Hash AdvBox)
variable {U : ℕ} (P : Params) (S : Scheme ℕ) {Q : ℕ} {Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob : Type}
  (w : World U Q Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob)
theorem find_none {α} (l : List α) (p : α → Prop) (h : ∀ a, ¬ p a) : l.find? (fun a => p a) = none :=
  List.find?_eq_none.2 fun a _ => by simpa using h a
namespace World
def run (hv : Prop) (g : Test U) (s : Bool) (τ : Tau) (ξ : Ξ) (E : Env U ℕ) (a : Rq Q St X Str Os → List Rc × Option Ob) :
    AdvB U Bk (List Rc × Option Ob) → Rec U → Hon U ℕ → Box → ℕ → End U Bk
  | .out b, _, _, _, _ => .bit b
  | .wit x y D k, R, h, B, n => run hv g s τ ξ E a k R h (B.addV P E.H x y D) n
  | .move m o k, R, h, B, n =>
    let cm := cmOf E.H ([false, true].flatMap fun t => (R.names t m).filterMap (R.plain t))
    let r := PrunedLedger.moveR P S E h B (m.move s)
    if ¬ (w.chk τ m o ∧ Counts P R B cm m) then .bit false
    else match m.chains.flatten.flatten.find? fun Y => g s (host E) h R cm Y with
      | some Y => .found R h m o Y
      | none => match r.1 with
        | .form Y an => if hn : n < Q then
            let q := (⟨n, hn⟩, w.stm Y an, w.inner τ ξ (host E) h ⟨n, hn⟩ m o (sigOf P S E h m))
            if hv ∧ ¬ w.ok τ q then .stop
            else run hv g s τ ξ E a (k r.1 (some (a q))) (R.after m r.1) r.2.1 r.2.2 (n + 1)
          else .bit false
        | _ => run hv g s τ ξ E a (k r.1 none) (R.after m r.1) r.2.1 r.2.2 n

variable {hv : Prop} {g : Test U} {s : Bool} {τ : Tau} {ξ : Ξ} {E : Env U ℕ} {a a' : Rq Q St X Str Os → List Rc × Option Ob}
  {Out : Type}
theorem byte_eval (v : End U Bk → Out) (A) : ∀ R h B n,
    (w.byte P S hv g s v τ ξ E A R h B n).eval id a = v (w.run P S hv g s τ ξ E a A R h B n) := by
  induction A with
  | out b => intros; rfl
  | wit x y D k ih => intros; exact ih ..
  | move m o k ih =>
    intro R h B n
    simp only [byte, run]
    generalize PrunedLedger.moveR P S E h B (m.move s) = r
    generalize List.find? _ _ = f
    rcases f with _ | f <;> rcases r with ⟨_ | _ | _, h', B'⟩ <;> simp only [] <;> split_ifs <;> first | rfl | exact ih ..

theorem halts (A) : ∀ R h B n, let e := w.run P S True g s τ ξ E a A R h B n
    e = w.run P S False none' s τ ξ E a A R h B n ∨ e.isStop ∨ e.isFound := by
  induction A with
  | out b => intros; exact .inl rfl
  | wit x y D k ih => intros; exact ih ..
  | move m o k ih =>
    intro R h B n
    simp only [run, find_none _ (none' s _ h R _) fun _ => id, false_and, if_false, true_and]
    generalize PrunedLedger.moveR P S E h B (m.move s) = r
    generalize List.find? _ _ = f
    rcases f with _ | f <;> rcases r with ⟨_ | _ | _, h', B'⟩ <;> simp only [] <;> split_ifs <;>
      first | exact ih _ _ _ _ _ _ | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)

theorem stop_le (A) : ∀ R h B n, (w.run P S True g s τ ξ E a A R h B n).isStop →
    (w.run P S True none' s τ ξ E a A R h B n).isStop := by
  induction A with
  | out b => intro _ _ _ _; exact id
  | wit x y D k ih => intro _ _ _ _; exact ih _ _ _ _
  | move m o k ih =>
    intro R h B n
    simp only [run, find_none _ (none' s _ h R _) fun _ => id]
    generalize PrunedLedger.moveR P S E h B (m.move s) = r
    generalize List.find? _ _ = f
    rcases f with _ | f <;> rcases r with ⟨_ | _ | _, h', B'⟩ <;> simp only [] <;> split_ifs <;>
      first | exact ih _ _ _ _ _ _ | exact id | exact fun c => Bool.noConfusion c

theorem never_bit (A) : ∀ R h B n, ∃ b, w.run P S False none' s τ ξ E a A R h B n = .bit b := by
  induction A with
  | out b => intros; exact ⟨b, rfl⟩
  | wit x y D k ih => intros; exact ih ..
  | move m o k ih =>
    intro R h B n
    simp only [run, find_none _ (none' s _ h R _) fun _ => id, false_and, if_false]
    generalize PrunedLedger.moveR P S E h B (m.move s) = r
    rcases r with ⟨_ | _ | _, h', B'⟩ <;> simp only [] <;> split_ifs <;> first | exact ih _ _ _ _ _ _ | exact ⟨_, rfl⟩

theorem run_congr (e : ∀ q, w.ok τ q → a q = a' q) (A) : ∀ R h B n,
    w.run P S True g s τ ξ E a A R h B n = w.run P S True g s τ ξ E a' A R h B n := by
  induction A with
  | out b => intros; rfl
  | wit x y D k ih => intros; exact ih ..
  | move m o k ih =>
    intro R h B n
    simp only [run, ih, true_and]
    generalize PrunedLedger.moveR P S E h B (m.move s) = r
    generalize List.find? _ _ = f
    rcases f with _ | f <;> rcases r with ⟨_ | _ | _, h', B'⟩ <;> simp only []
    split_ifs with c1 c2 c3 <;> try rfl
    rw [e _ c3]

theorem byte_reqs (v : End U Bk → Out) (A) : ∀ R h B n, (w.byte P S hv g s v τ ξ E A R h B n).Reqs (Q - n) := by
  induction A with
  | out b => intros; trivial
  | wit x y D k ih => intros; exact ih ..
  | move m o k ih =>
    intro R h B n
    simp only [byte]
    generalize PrunedLedger.moveR P S E h B (m.move s) = r
    generalize List.find? _ _ = f
    rcases f with _ | f <;> rcases r with ⟨_ | _ | _, h', B'⟩ <;> simp only [] <;> split_ifs <;>
      first | exact ih _ _ _ _ _ _ | exact ⟨by omega, fun _ => ih _ _ _ _ _ (n + 1)⟩ | trivial

theorem byte_new (v : End U Bk → Out) (A) : ∀ R h B n L, (∀ q ∈ L, (q.1 : ℕ) < n) →
    (w.byte P S hv g s v τ ξ E A R h B n).Always (fun q' q => q'.1 = q.1 → q' = q) L := by
  induction A with
  | out b => intros; trivial
  | wit x y D k ih => intro _ _ _ _; exact ih _ _ _ _
  | move m o k ih =>
    intro R h B n L hL
    simp only [byte]
    generalize PrunedLedger.moveR P S E h B (m.move s) = r
    generalize List.find? _ _ = f
    rcases f with _ | f <;> rcases r with ⟨_ | _ | _, h', B'⟩ <;> simp only [] <;> split_ifs <;>
      first | exact ih _ _ _ _ _ _ L hL | trivial | skip
    exact ⟨fun q m e => absurd (hL q m) (by rw [e]; exact lt_irrefl n), fun _ => ih _ _ _ _ _ _ _
      (List.forall_mem_cons.2 ⟨Nat.lt_succ_self n, fun q m => (hL q m).trans (Nat.lt_succ_self n)⟩)⟩
end World

theorem always_asked {A B C : Type} {p : B → B → Prop} (a : B → C) (T : Adv A A B C Bool) : ∀ L, T.Always p L →
    (T.asked id a).Pairwise p ∧ ∀ q' ∈ L, ∀ q ∈ T.asked id a, p q' q := by
  induction T with
  | done o => intro L _; simp [asked]
  | call x k ih => exact fun L h => ih _ L (h _)
  | req q k ih =>
    intro L h
    have := ih _ _ (h.2 (a q))
    exact ⟨.cons (this.2 q (.head _)) this.1, fun q' m => List.forall_mem_cons.2 ⟨h.1 q' m, this.2 q' (.tail _ m)⟩⟩

theorem retape {N B I : Type} [Finite N] [Finite I] [Finite St] [Finite D₁] [Nonempty D₁] [Finite D₂] [Nonempty D₂]
    (T : Adv Unit Unit ((N × B) × I) Rc Bool) (h : T.Always (fun a b => a.1.1 = b.1.1 → a.1 = b.1) [])
    (st : N × B → St) (att : (N × B) × I → D₁ → D₂ → Rc) :
    ((unif (((N × St) × I → D₁) × ((N × St) × I → D₂))).map fun F =>
      T.eval id fun q => att q (F.1 ((q.1.1, st q.1), q.2)) (F.2 ((q.1.1, st q.1), q.2))).w true
    = ((unif (N × I → D₁ × D₂)).map fun F => T.eval id fun q => att q (F (q.1.1, q.2)).1 (F (q.1.1, q.2)).2).w true := by
  have r := reindex (fun q : (N × B) × I => ((q.1.1, st q.1), q.2)) (fun q => (q.1.1, q.2))
    (fun q (d : D₁ × D₂) => att q d.1 d.2) id T (fun a b => ¬ (a.1.1 = b.1.1 → a.1 = b.1)) fun a b n =>
      ⟨fun e => congrArg (fun x => (x.1.1, x.2)) e, fun e => by
        rw [not_not.mp n (Prod.mk.inj e).1, (Prod.mk.inj e).2]⟩
  have z : ∀ a : _ → Rc, ¬ ∃ q' ∈ T.asked id a, ∃ q ∈ T.asked id a, ¬ (q'.1.1 = q.1.1 → q'.1 = q.1) :=
    fun a ⟨q', m', q, m, n⟩ => n (List.Pairwise.forall_of_forall_of_flip (fun _ _ _ => rfl) (always_asked a T [] h).1
      ((always_asked a T [] h).1.imp fun c e => (c e.symm).symm) m' m)
  simp only [Pr, z, if_false, E_const] at r
  refine Eq.trans ?_ (sub_eq_zero.mp (abs_nonpos_iff.mp r))
  rw [w_eq, w_eq, E_map, E_map, ← E_unif_equiv (Equiv.arrowProdEquivProdArrow _ (fun _ => D₁) fun _ => D₂)]
  rfl

theorem askCm_run (E : Env U ℕ) (h B) (l : List (Note ℕ)) : ∀ k : _ → PrunedLedger.Adv U,
    PrunedLedger.gameR P S E (PrunedLedger.askCm l k) h B = PrunedLedger.gameR P S E (k (cmOf E.H l)) h B := by
  induction l with
  | nil => intro k; rfl
  | cons x l ih => intro k; simp only [PrunedLedger.askCm, PrunedLedger.gameR, ih]; congr

theorem fair_mono {R : Rec U} {ok ok' : Chain → Prop} {cm m} (k : ∀ ch ∈ m.chains, ok ch → ok' ch)
    (f : R.FairOn P ok cm m) : R.FairOn P ok' cm m := by
  cases m with
  | credit x => exact fun s => k _ (by cases s <;> simp [PrunedLedger.Pair.chains]) (f s)
  | release p ch l fee => exact ⟨k _ (by simp [PrunedLedger.Pair.chains]) f.1, f.2⟩
  | _ => exact f

theorem walks_run (E : Env U ℕ) (h B) (z k : PrunedLedger.Adv U) : ∀ l : List (ℕ × Form),
    PrunedLedger.gameR P S E (PrunedLedger.walks z k l) h B =
      if ∀ r ∈ l, PrunedLedger.Terms P E h r.1 r.2 then PrunedLedger.gameR P S E k h B else PrunedLedger.gameR P S E z h B
  | [] => by simp [PrunedLedger.walks]
  | r :: l => by
    by_cases c : PrunedLedger.Terms P E h r.1 r.2
    · simp only [PrunedLedger.walks, PrunedLedger.gameR, PrunedLedger.moveR, decide_true, Bool.toNat_true, walks_run E h B z k l,
        List.forall_mem_cons, c, true_and]
    · simp only [PrunedLedger.walks, PrunedLedger.gameR, PrunedLedger.moveR, decide_false, Bool.toNat_false, List.forall_mem_cons, c,
        false_and, if_false]

theorem mem_all {m : Pair U} {ch} (hc : ch ∈ m.chains) {x} (hx : x ∈ PrunedLedger.forms ch) : x.2 ∈ m.chains.flatten.flatten := by
  simp only [PrunedLedger.forms, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨b, hb, Y, hY, rfl⟩ := hx
  exact List.mem_flatten.2 ⟨b.1, List.mem_flatten.2 ⟨ch, hc, List.fst_mem_of_mem_zipIdx hb⟩, hY⟩
theorem mem_pending {R : Rec U} {m : Pair U} {r} : r ∈ R.pending_form m ↔ r.2 ∈ m.chains.flatten.flatten ∧ r.2.pairs ≠ [] ∧
    ∃ x ∈ R.rels, R.tx x.2.eff = R.tx r.2.eff ∧ x.1 = r.1 := by
  simp only [PrunedLedger.Rec.pending_form, PrunedLedger.Rec.visits, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_flatten,
    decide_eq_true_eq]
  constructor
  · rintro ⟨ch, a, b, c, Y, ⟨d, e⟩, x, ⟨f, g⟩, rfl⟩; exact ⟨⟨b, ⟨ch, a, c⟩, d⟩, e, x, f, g, rfl⟩
  · rintro ⟨⟨b, ⟨ch, a, c⟩, d⟩, e, x, f, g, i⟩; exact ⟨ch, a, b, c, r.2, ⟨d, e⟩, x, ⟨f, g⟩, Prod.ext i rfl⟩

theorem World.drop {hv} {g : Test U} (c : narrow P ≤ g) {o s τ ξ E b} (a : Fin Q → St → List Rc × Option Ob) (A) :
    ∀ R h B n, w.run P S hv g s τ ξ E (fun q => a q.1 q.2.1) A R h B n = .bit b →
      PrunedLedger.gameR P S E (PrunedLedger.side2 P o s (w.prog τ a A n) R) h B = xor o b := by
  have z : ∀ {x}, (End.bit x : End U Bk) = .bit b → xor o x = xor o b := fun e => congrArg _ (End.bit.inj e)
  induction A with
  | out b => intro _ _ _ _; exact z
  | wit x y D k ih => intro _ _ _ _; exact ih _ _ _ _
  | move m ob k ih =>
    intro R h B n
    simp only [World.run, World.prog]
    by_cases c0 : w.chk τ m ob
    swap; · simp only [c0, false_and, not_false_eq_true, if_true, if_false]; exact z
    simp only [c0, true_and, if_true, PrunedLedger.side2, PrunedLedger.gameR, askCm_run]
    generalize cmOf _ _ = cm
    by_cases c1 : Counts P R B cm m
    swap
    · rw [if_pos c1, if_neg fun e => c1 ⟨e.1, e.2.1, fair_mono P (fun _ _ M => ⟨M.1, fun x hx => (M.2 x hx).1⟩) e.2.2⟩]
      exact fun e => (Bool.xor_false o).symm.trans (z e)
    rw [if_neg (not_not.mpr c1)]
    cases f : List.find? _ _ with
    | some Y => nofun
    | none =>
      have f : ∀ Y ∈ m.chains.flatten.flatten, ¬ narrow P s (host E) h R cm Y := fun Y hY e => by
        simpa [c _ _ _ _ _ _ e] using List.find?_eq_none.1 f Y hY
      rw [if_pos ⟨c1.1, c1.2.1, fair_mono P (fun ch hc M => ⟨M.1, fun x hx => ⟨M.2 x hx, fun e =>
        f _ (mem_all hc hx) (.inl e)⟩⟩) c1.2.2⟩, walks_run, if_pos fun r hr => by
          obtain ⟨u, v, x, y, t, e⟩ := mem_pending.1 hr
          exact not_not.mp fun n => f _ u (.inr ⟨v, x, y, t, e ▸ n⟩)]
      simp only [PrunedLedger.gameR]
      generalize PrunedLedger.moveR P S E h B (m.move s) = r
      rcases r with ⟨_ | _ | _, h', B'⟩ <;> simp only []
      · exact ih _ _ _ _ _ _
      · exact ih _ _ _ _ _ _
      · split_ifs
        all_goals first | exact ih _ _ _ _ _ _ | exact z | nofun
end WalkPrivacy
