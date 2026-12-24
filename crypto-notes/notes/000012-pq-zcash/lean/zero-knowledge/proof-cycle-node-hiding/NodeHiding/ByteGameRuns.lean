import NodeHiding.ByteGames
import NodeHiding.RetryLaw
/-! Runs of the byte game on fixed answers. -/
open Classical
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding Adv
open PrunedLedger (Params Scheme Pair Reply Rec Hon Box Env Form Chain Note Inst Wit Call Hash Adv2)
variable {U : ℕ} (P : Params) (S : Scheme ℕ) {Q : ℕ} {Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob : Type}
  (w : World U Q Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob)
namespace World
def run (hl : Halt U) (s : Bool) (τ : Tau) (ξ : Ξ) (E : Env U ℕ) (a : Rq Q St X Str Os → List Rc × Option Ob) :
    AdvB U Bk (List Rc × Option Ob) → Rec U → Hon U ℕ → Box → ℕ → Option Bool
  | .out b, _, _, _, _ => some b
  | .wit x y D k, R, h, B, n => run hl s τ ξ E a k R h (B.addV P E.H x y D) n
  | .move m o k, R, h, B, n =>
    let cm := cmOf E.H ([false, true].flatMap fun t => (R.names t m).filterMap (R.plain t))
    let r := PrunedLedger.moveR P S E h B (m.move s)
    if ¬ (w.chk τ m o ∧ Agree P R cm m) then some false
    else if ∃ ch ∈ chains m, ∃ x ∈ PrunedLedger.forms ch, hl.f R cm B x.2 then none
    else match r.1 with
      | .form Y an => if hn : n < Q then
          let q := (⟨n, hn⟩, w.stm Y an, w.inner τ ξ E h ⟨n, hn⟩ m o)
          if hl.v ∧ ¬ w.ok τ q then none
          else run hl s τ ξ E a (k r.1 (some (a q))) (R.after m r.1) r.2.1 r.2.2 (n + 1)
        else some false
      | _ => run hl s τ ξ E a (k r.1 none) (R.after m r.1) r.2.1 r.2.2 n

variable {hl g : Halt U} {s : Bool} {τ : Tau} {ξ : Ξ} {E : Env U ℕ} {a a' : Rq Q St X Str Os → List Rc × Option Ob}
theorem byte_eval (v) (A) : ∀ R h B n,
    (w.byte P S hl s v τ ξ E A R h B n).eval id a = decide (w.run P S hl s τ ξ E a A R h B n = v) := by
  induction A with
  | out b => intros; rfl
  | wit x y D k ih => intros; exact ih ..
  | move m o k ih =>
    intro R h B n
    simp only [byte, run]
    generalize PrunedLedger.moveR P S E h B (m.move s) = r
    rcases r with ⟨_ | _ | _, h', B'⟩ <;> simp only [] <;> split_ifs <;> first | rfl | exact ih ..

theorem halt_or {b} (A) : ∀ R h B n, w.run P S hl s τ ξ E a A R h B n = some b →
    w.run P S (hl.or g) s τ ξ E a A R h B n = some b ∨ w.run P S g s τ ξ E a A R h B n = none := by
  induction A with
  | out b => intro _ _ _ _ e; exact .inl e
  | wit x y D k ih => intro _ _ _ _; exact ih _ _ _ _
  | move m o k ih =>
    intro R h B n
    simp only [run]
    generalize PrunedLedger.moveR P S E h B (m.move s) = r
    generalize cmOf _ _ = cm
    by_cases c : w.chk τ m o ∧ Agree P R cm m
    swap; · simp only [c, not_false_eq_true, if_true]; exact .inl
    by_cases c1 : ∃ ch ∈ chains m, ∃ x ∈ PrunedLedger.forms ch, hl.f R cm B x.2
    · simp only [c, and_self, not_true, if_false, if_pos c1]; nofun
    by_cases c2 : ∃ ch ∈ chains m, ∃ x ∈ PrunedLedger.forms ch, g.f R cm B x.2
    · simp only [c, and_self, not_true, if_false, if_pos c2]; exact fun _ => .inr trivial
    have c3 : ¬ ∃ ch ∈ chains m, ∃ x ∈ PrunedLedger.forms ch, (hl.or g).f R cm B x.2 :=
      fun ⟨ch, m1, x, m2, e⟩ => e.elim (fun e => c1 ⟨ch, m1, x, m2, e⟩) fun e => c2 ⟨ch, m1, x, m2, e⟩
    simp only [c, and_self, not_true, if_false, if_neg c1, if_neg c2, if_neg c3]
    rcases r with ⟨_ | _ | _, h', B'⟩ <;> simp only []
    · exact ih _ _ _ _ _ _
    · exact ih _ _ _ _ _ _
    · split_ifs with d e1 e2 e3 e3 e2 e3 e3
      all_goals first
        | exact ih _ _ _ _ _ _ | exact .inl | exact fun _ => .inr rfl
        | exact absurd e2 fun e => e.1.elim (fun v => e1 ⟨v, e.2⟩) fun v => e3 ⟨v, e.2⟩
        | nofun

theorem run_congr (v : hl.v) (e : ∀ q, w.ok τ q → a q = a' q) (A) : ∀ R h B n,
    w.run P S hl s τ ξ E a A R h B n = w.run P S hl s τ ξ E a' A R h B n := by
  induction A with
  | out b => intros; rfl
  | wit x y D k ih => intros; exact ih ..
  | move m o k ih =>
    intro R h B n
    simp only [run, ih]
    generalize PrunedLedger.moveR P S E h B (m.move s) = r
    rcases r with ⟨_ | _ | _, h', B'⟩ <;> simp only []
    split_ifs with c1 c2 c3 c4 <;> try rfl
    rw [e _ (not_not.mp fun n => c4 ⟨v, n⟩)]

theorem never_some (A) : ∀ R h B n, w.run P S never s τ ξ E a A R h B n ≠ none := by
  induction A with
  | out b => intros; nofun
  | wit x y D k ih => intros; exact ih _ _ _ _
  | move m o k ih =>
    intro R h B n
    simp only [run, never, false_and, and_false, exists_false, if_false]
    generalize PrunedLedger.moveR P S E h B (m.move s) = r
    rcases r with ⟨_ | _ | _, h', B'⟩ <;> simp only [] <;> split_ifs <;> first | exact ih _ _ _ _ _ _ | nofun

theorem byte_reqs (v) (A) : ∀ R h B n, (w.byte P S hl s v τ ξ E A R h B n).Reqs (Q - n) := by
  induction A with
  | out b => intros; trivial
  | wit x y D k ih => intros; exact ih ..
  | move m o k ih =>
    intro R h B n
    simp only [byte]
    generalize PrunedLedger.moveR P S E h B (m.move s) = r
    rcases r with ⟨_ | _ | _, h', B'⟩ <;> simp only [] <;> split_ifs <;>
      first | exact ih _ _ _ _ _ _ | exact ⟨by omega, fun _ => ih _ _ _ _ _ (n + 1)⟩ | trivial

theorem byte_new (v) (A) : ∀ R h B n L, (∀ q ∈ L, (q.1 : ℕ) < n) →
    (w.byte P S hl s v τ ξ E A R h B n).Always (fun q' q => q'.1 = q.1 → q' = q) L := by
  induction A with
  | out b => intros; trivial
  | wit x y D k ih => intro _ _ _ _; exact ih _ _ _ _
  | move m o k ih =>
    intro R h B n L hL
    simp only [byte]
    generalize PrunedLedger.moveR P S E h B (m.move s) = r
    rcases r with ⟨_ | _ | _, h', B'⟩ <;> simp only [] <;> split_ifs <;>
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

/-- a halt covers the rule of the ledger model if it stops at every unrecorded splice -/
def Halt.Covers (hl : Halt U) : Prop := ∀ R cm B Y, (splice.f R cm B Y ∧ (unrec P).f R cm B Y) → hl.f R cm B Y

theorem fair_of {hl : Halt U} (c : hl.Covers P) {R : Rec U} {cm m B B'} (f : R.Fair P B' cm m)
    (n : ¬ ∃ ch ∈ chains m, ∃ x ∈ PrunedLedger.forms ch, hl.f R cm B x.2) : R.Fair P B cm m := by
  have k : ∀ ch ∈ chains m, PrunedLedger.Mined P R cm B' ch → PrunedLedger.Mined P R cm B ch := fun ch hc M =>
    ⟨M.1, fun x hx => or_iff_not_imp_left.mpr fun u s => n ⟨ch, hc, x, hx, c _ _ _ _ ⟨s, u⟩⟩⟩
  cases m with
  | credit x => exact fun s => k _ (by cases s <;> simp [chains]) (f s)
  | release p ch l fee => exact ⟨k _ (by simp [chains]) f.1, f.2⟩
  | _ => exact f

theorem World.drop {hl : Halt U} (c : hl.Covers P) {s τ ξ E b} (a : Fin Q → St → List Rc × Option Ob) (A) :
    ∀ R h B n, w.run P S hl s τ ξ E (fun q => a q.1 q.2.1) A R h B n = some b →
      PrunedLedger.gameR P S E (PrunedLedger.side2 P s (w.prog τ a A n) R) h B = b := by
  induction A with
  | out b => intro _ _ _ _ e; exact Option.some.inj e
  | wit x y D k ih => intro _ _ _ _; exact ih _ _ _ _
  | move m o k ih =>
    intro R h B n
    simp only [World.run, World.prog]
    by_cases c0 : w.chk τ m o
    swap; · simp only [c0, false_and, not_false_eq_true, if_true, if_false]; exact Option.some.inj
    simp only [c0, true_and, if_true, PrunedLedger.side2, PrunedLedger.gameR, askCm_run]
    generalize cmOf _ _ = cm
    by_cases c1 : Agree P R cm m
    swap
    · rw [if_pos c1, if_neg fun e => c1 ⟨e.1, e.2.1, B, e.2.2⟩]; exact Option.some.inj
    rw [if_neg (not_not.mpr c1)]
    by_cases c2 : ∃ ch ∈ chains m, ∃ x ∈ PrunedLedger.forms ch, hl.f R cm B x.2
    · rw [if_pos c2]; nofun
    rw [if_neg c2, if_pos ⟨c1.1, c1.2.1, fair_of P c c1.2.2.choose_spec c2⟩]
    simp only [PrunedLedger.gameR]
    generalize PrunedLedger.moveR P S E h B (m.move s) = r
    rcases r with ⟨_ | _ | _, h', B'⟩ <;> simp only []
    · exact ih _ _ _ _ _ _
    · exact ih _ _ _ _ _ _
    · split_ifs
      all_goals first | exact ih _ _ _ _ _ _ | exact Option.some.inj | nofun
end NodeHiding
