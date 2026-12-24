import Vrf.Qrom.Proof.Normal.TreesKit
import Vrf.Nizk.Proof.Basic
/-! # The player that asks for all proofs at the start -/
noncomputable section
namespace Vrf.Qrom.Normal.Trees
open Classical Vrf.Core Function Fintype
open Quantum (Tabled Code)
open Common hiding right map_bind
open Vole (Shape Rel Bits Ops Faker Proof Whole Pt Probe Brief val)
open scoped ENNReal
open Nizk (Ask Asker)
variable {Q Z α β σ : Type} {R : Q → Type} {V : Z → Type} {S : System Q R} {Sh : Shape}
  {Rl : Rel Sh.K Sh.Wit Sh.Pad} (X : Subject S Rl) (Γ : Prover Rl V) {t n : ℕ} (g : (x : Q) → R x) (y : S.Pub × S.σ)

/-- The true value, statement and witness of an input, on the table g from the start y. -/
def value (c : X.C) : X.Val := val g (truly y.1 y.2 (X.look y.1 c))
def stmt (c : X.C) : Rl.St := X.st y.1 c (value X g y c)
def secret (c : X.C) : Bits Sh.Wit := X.wit y.2 c (value X g y c)
def Sound : Prop := ∀ c, Rl.Holds (stmt X g y c, X.say (stmt X g y c)) (secret X g y c) ∧ (Nonempty Sh.E → Sh.cut (secret X g y c) ≠ 0 ∧
  ∀ δ, val g (truly y.1 y.2 (X.test y.1 c (value X g y c) δ)) = if Sh.cut (secret X g y c) = δ then some (secret X g y c) else none)
def wits : Vole.Wits Rl Nothing := fun s => pure (if h : ∃ c, s = stmt X g y c then some (secret X g y h.choose, X.say s) else none)
/-- The player holds the secrets, asks for all proofs first, and passes the hashes on. -/
def asking : Code Unit (Two (Two R V) (proved X Γ).Reply) Prop Unit (Ask.Reply (S := Rl.St) (W := Unit) Nothing V (Proof Γ.O)) Prop :=
  ⟨S.σ × (X.C → Option (Proof Γ.O)), fun _ => (fun l => ((), y.2, l)) <$> Vole.all fun c => call (Ask.prove (stmt X g y c) ()), fun
    | .inl (.inl x), s => pure (g x, s)
    | .inl (.inr z), s => (·, s) <$> call (Ask.hash z)
    | .inr (.output e), s => pure (val g (S.output y.1 e s.1), s)
    | .inr (.act a), s => (fun r => (r.1, r.2, s.2)) <$> sample (fixed g (S.act y.1 a s.1))
    | .inr (.peek (.inl p)), s => pure (val g (S.peek y.1 p s.1), s)
    | .inr (.peek (.inr c)), s => pure (s.2 c, s), fun a _ => pure a⟩
variable {X Γ} (fair : X.Fair t) (good : Γ.Good n)
theorem plays_asking [∀ x, Nonempty (Two (Two R V) (proved X Γ).Reply x)] {p j q d h} (u : Counted open' onHash j q d h p) :
    Vole.Plays j q d h (card X.C) ((asking X Γ g y).run (fun _ => p) ()) := by
  constructor
  · refine ((plays _ _ _ _ _ _ _ _ _ _).2.2.2.2 _ (((plays _ _ _ _ _ _ _ _ _ _).2.2.2.2 _
      (around _ _ _ _ _ _ _ _ (fun _ => p) (asking X Γ g y) _ _ _ _ j q d h 1 0 0 0 ((plays _ _ _ _ _ _ _ _ _ _).2.2.2.1 _ u) ?_
        (fun _ => ?_) fun _ _ => trivial)).2.2 j q d h (by simp) le_rfl le_rfl (by simp))).1 ()
    · rintro ((x | z) | e | a | p | c) s m
      exacts [⟨pure _, trivial, rfl⟩, ⟨call (Ask.hash z), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩, ⟨pure _, trivial, rfl⟩, (nomatch m),
        ⟨pure _, trivial, rfl⟩, ⟨pure _, trivial, rfl⟩]
    · refine Law.spends_of_calls (k := card X.C * 0) (Prog.Calls.law (Prog.Calls.map (Vole.calls_all fun c => ?_))) (by simp) fun _ _ _ => own_zero ?_ ..
      · exact ⟨le_rfl, fun _ => trivial⟩
      rintro ((x | z) | e | a | p | c) s m <;> first | exact (m rfl).elim | exact fun _ _ => trivial
  · refine Prog.Calls.law (Prog.Calls.bind_le (a := card X.C * 1) (b := 0 * 0 + 0) (Prog.Calls.map (Vole.calls_all fun c => by exact .call_one _))
      (fun _ => (Prog.Calls.serve (o := fun _ => false) ?_ (.none _ 0) _).bind fun _ => trivial) (by simp))
    rintro ((x | z) | e | a | p | c) s <;> first | exact trivial | exact ⟨le_rfl, fun _ => trivial⟩ | exact fun _ => trivial
include fair
theorem wits_stmt (c) : wits X g y (stmt X g y c) = pure (some (secret X g y c, X.say (stmt X g y c))) := by
  have h : ∃ c', stmt X g y c = stmt X g y c' := ⟨c, rfl⟩
  rw [wits, dif_pos h, ← fair.apart _ _ _ _ _ h.choose_spec]
omit fair in
theorem valid {g y} (ok : Sound X g y) : (wits X g y).Valid := fun s => ⟨trivial, fun x hx => by
  by_cases h : ∃ c, s = stmt X g y c
  · rw [dif_pos h] at hx
    obtain rfl := Option.some.inj hx
    have := ok h.choose
    exact ⟨by rw [← h.choose_spec] at this; exact this.1, fun e => (this.2 e).1⟩
  · rw [dif_neg h] at hx; cases hx⟩
theorem noDraw_truly (k s) {p : Looks S α} (u : Law.Plain all p t) : NoDraw (truly k s p) :=
  Vole.noDraw_via (by rintro (x | p); exacts [Vole.noDraw_call x, fair.peek ..]) (Vole.noDraw_of_plain u)
theorem fixed_flawed : fixed g X.flawed = (fixed g S.start).map fun y => ¬ Sound X g y := by
  refine (Math.fixed_seq ..).trans (congrArg _ (funext fun y => ?_))
  refine (Vole.fixed_bind_val g (Vole.noDraw_all fun c => noDraw_truly fair _ _ (fair.look ..)) _).trans ?_
  refine (Vole.fixed_bind_val g (Vole.noDraw_all fun c => noDraw_truly fair _ _ (fair.test ..)) _).trans ?_
  simp only [Vole.val_all]; rfl

/-! ## The simulated proofs -/
omit fair
include good
/-- Requests for distinct statements draw one cell each. -/
theorem each_law (once : Prop) (u : (c : _) → Probe.Reply Rl Nothing V c) (say : Rl.St → Rl.Say) {m : ℕ} (f : Fin m → Rl.St)
    (inj : Injective f) (said : ∀ i, u (.said (f i)) = some (say (f i))) (l) (new : ∀ x ∈ l, ∀ i, x.1 ≠ f i) :
    let kept := fun s r => val (fun z => u (.hash z)) (Γ.kept (s, say s) r)
    fixed u ((each m fun i => call (R := Ask.Reply Nothing V (Proof Γ.O)) (Ask.prove (f i) ())).serve (Γ.T.host once) l) =
      (each m fun _ => Γ.cell).map fun r => (fun i => (kept (f i) (r i)).map (·.proof),
        (List.ofFn fun i => (f i, kept (f i) (r i))).reverse ++ l) := by
  intro kept
  induction m generalizing l with
  | zero => exact Eq.symm ((PMF.pure_map ..).trans (congrArg PMF.pure (Prod.ext (Subsingleton.elim ..) rfl)))
  | succ m ih =>
    have none : l.find? (fun x => decide (once ∧ x.1 = f 0)) = none := List.find?_eq_none.2 fun x hx => by simp [new x hx 0]
    have one : fixed u (Γ.T.host once (.prove (f 0) ()) l) =
        Γ.cell.map fun r => ((kept (f 0) r).map (·.proof), (f 0, kept (f 0) r) :: l) := by
      simp only [Ops.Tells.host, none, Math.fixed_seq, Math.fixed_call, PMF.pure_bind, said]
      rw [Math.fixed_via u _ (fun z => u (.hash z)) fun _ => rfl, good.keep, PMF.bind_map]; rfl
    simp only [each_succ, serve_seq, serve_call, serve_pure, Math.fixed_seq, one, PMF.bind_map, Math.fixed_pure]
    refine .trans (congrArg _ (funext fun r => ?_)) (PMF.map_bind ..).symm
    rw [comp_apply, ih (fun i => f i.succ) (inj.comp (Fin.succ_injective _)) (fun i => said _) _ fun x hx i => ?_, PMF.bind_map]
    · refine .trans (congrArg _ (funext fun v => ?_)) (PMF.map_bind ..).symm
      refine .trans (congrArg PMF.pure (Prod.ext (funext fun i => ?_) ?_)) (Eq.symm (by exact PMF.pure_map ..))
      · cases i using Fin.cases <;> rfl
      · simp [List.ofFn_succ]
    · rcases List.mem_cons.1 hx with rfl | hx
      exacts [fun e => Fin.succ_ne_zero i (inj e).symm, new x hx _]
include fair
/-- The list of all simulated proofs answers a point from the one entry that the point names. -/
theorem val_answers (ok : Sound X g y) (u : (c : _) → Two (Two R S.Seen) (Own X Γ) c) (h₀ : ∀ x, u (.inl (.inl x)) = g x)
    (h₁ : ∀ p, u (.inl (.inr p)) = val g (S.peek y.1 p y.2)) :
    let kept := fun c => val (fun z => u (.inr (.inl z))) (Γ.kept (stmt X g y c, X.say (stmt X g y c)) (u (.inr (.inr c))))
    (∀ c, val u (answers X Γ y.1 (.inr c)) = (kept c).map (·.proof)) ∧ ∀ l z, (∀ x, x ∈ l ↔ ∃ c, x = (stmt X g y c, kept c)) →
      val u (answers X Γ y.1 (.inl z)) = told Γ.T l z (u (.inr (.inl z))) fun s δ =>
        (val (fun _ => ()) (wits X g y s)).bind fun x => if Sh.cut x.1 = δ then some x.1 else none := by
  intro kept
  have up {β} (p : Looks S β) : val u (left p) = val g (truly y.1 y.2 p) := by
    rw [left, truly, Vole.val_via, Vole.val_via]; congr 1; funext c; rcases c with x | p; exacts [h₀ x, h₁ p]
  have own {β} (p : Prog Z V β) : val u (right (left p)) = val (fun z => u (.inr (.inl z))) p := by
    rw [left, right, Vole.val_via, Vole.val_via]; rfl
  have cell (c) : val u (right (right (call (R := fun _ => Γ.Cell) c))) = u (.inr (.inr c)) := rfl
  refine ⟨fun c => by simp only [answers, Vole.val_bind, Vole.val_map, up, own, cell]; rfl, fun l z mem => ?_⟩
  have named {γ} {f : Γ.O.Kept Γ.F → Option γ} (hf : ∀ m, f m ≠ none → Γ.F.install m.plan m.v.h z ≠ none ∨ Γ.T.guess m z ≠ none)
      (x) (hx : x ∈ l) (e : x.2.bind f ≠ none) : ∃ c, x = (stmt X g y c, kept c) ∧ Γ.names z (stmt X g y c) := by
    obtain ⟨c, rfl⟩ := (mem x).1 hx
    cases k : kept c with
    | none => simp [k] at e
    | some m => exact ⟨c, by rw [k], good.named _ _ _ m z k (hf m (by simpa [k] using e))⟩
  have a := named (f := fun m => Γ.F.install m.plan m.v.h z) fun _ => .inl
  have b := named (f := fun m => (Γ.T.guess m z).map (m, ·)) fun _ e => .inr (by simpa using e)
  simp only [answers]
  split
  · next h =>
    obtain ⟨v, hv⟩ := h.choose_spec
    generalize h.choose = c at hv
    have same (x) (e : ∃ c, x = (stmt X g y c, kept c) ∧ Γ.names z (stmt X g y c)) : x = (stmt X g y c, kept c) := by
      obtain ⟨c', rfl, e⟩ := e; rw [fair.apart _ _ _ _ _ (good.one z _ _ e hv)]
    have m := (mem _).2 ⟨c, rfl⟩
    simp only [Vole.val_bind, Vole.val_via, val_query, up, own, cell, Vole.val_call]
    change told _ [(stmt X g y c, kept c)] _ _ _ = _
    rw [told, told, findSome_one m fun x hx e => same x (a x hx e), findSome_one m fun x hx e => same x (b x hx e)]
    congr 1
    cases k : kept c with
    | none => rfl
    | some w =>
      cases e : Γ.T.guess w z with
      | none => simp [e]
      | some δ =>
        have := ((ok c).2 (good.labels w z (by simp [e]))).2 δ
        simp only [List.findSome?, Option.bind_some, e, Option.map_some, Option.elim_some, (kept_x _ k).1, wits_stmt g y fair,
          Vole.val_pure]
        rw [← this]; rfl
  · next h =>
    have none {γ} {f : _ → Option γ} (e : ∀ x ∈ l, f x ≠ none → ∃ c, x = (stmt X g y c, kept c) ∧ Γ.names z (stmt X g y c)) :
        l.findSome? f = none := List.findSome?_eq_none_iff.2 fun x hx => of_not_not fun k => let ⟨c, _, w⟩ := e x hx k; h ⟨c, _, w⟩
    rw [told, none a, none b]; rfl
end Vrf.Qrom.Normal.Trees
