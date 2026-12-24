import VrfRefine.Raw.Statement.Games
import Vrf.Core.Proof.Further
/-! # Any game is one program on strings and points -/
noncomputable section
namespace VrfRefine.Raw.Proof
open Classical Vrf.Core Vrf.Core.Proof
open Common hiding right
open Quantum (Code)
variable {S Q C G I J α β σ : Type} {B : S → Type} {R : Q → Type} {RC : C → Type} {RG : G → Type} (b : Bridge B R)

theorem real_left (p : Prog S B α) : b.real (left p) = p := by simp only [Bridge.real, left, via_via, via_call, via_self]
theorem real_right (p : Prog Q R α) : b.real (right p) = p.via b.read := by simp only [Bridge.real, right, via_via, via_call]
theorem real_bind (p : Prog _ (Two B R) α) (f : α → Prog _ (Two B R) β) : b.real (p >>= f) = b.real p >>= fun a => b.real (f a) :=
  via_bind ..
/-- The host of the ideal reading. -/
def below : (x : S ⊕ Q) → b.σ → Prog (Q ⊕ b.Z) (Two R b.V) (Two B R x × b.σ)
  | .inl s, t => b.back s t | .inr x, t => (·, t) <$> call (R := Two R b.V) (.inl x)
theorem ideal_eq (p : Prog _ (Two B R) α) : b.ideal p = aside b.ζ (Prod.fst <$> p.serve (below b) b.start) :=
  congrArg (fun h => aside b.ζ (Prod.fst <$> p.serve h b.start)) (funext fun x => by cases x <;> rfl)
theorem below_left (p : Prog S B α) (t) : (left p).serve (below b) t = p.serve b.back t := by
  simp only [left, serve_via, serve_call, below]
theorem below_right (p : Prog Q R α) (t) : (right p).serve (below b) t = (·, t) <$> left p := by
  simp only [right, serve_via, serve_call, below, serve_still]; rfl
theorem layer_run (A : I → Prog S B α) (i) : b.layer.run A i = aside b.ζ (Prod.fst <$> (A i).serve b.back b.start) := rfl
theorem ideal_left (p : Prog S B α) : b.ideal (left p) = b.layer.run (fun _ : Unit => p) () := by rw [ideal_eq, below_left]; rfl
theorem ideal_right (p : Prog Q R α) : b.ideal (right p) = p := by
  simp only [ideal_eq, below_right, aside, keeps_left, Functor.map_map, id_map']

theorem through_run (c : Code I (Two R RC) α J R β) (A j) : (through b.read c).run A j = b.real ((joint B c).run A j) := by
  simp only [Code.run, real_bind]
  refine (bind_congr fun y => ?_).trans (congrArg (· >>= _) (real_right b _).symm)
  refine (bind_congr fun r => (real_right b _).symm).trans (congrArg (· >>= _) ?_)
  refine .trans (congrArg ((A y.1).serve · y.2) (funext fun x => funext fun t => ?_)) (via_serve _ _ _ _).symm
  cases x
  exacts [rfl, (real_right b _).symm]
/-- Code that passes oracle calls on leaves a routine of the bridge as it is. -/
theorem passes_back {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {h : (x : Q ⊕ C) → σ → Prog Q R (Two R RC x × σ)}
    (e : ∀ x s, h (.inl x) s = (·, s) <$> call x) {k : (x : Q ⊕ Z) → Prog _ (Two (Two R RC) V) (Two R V x)}
    (k₁ : ∀ x, k (.inl x) = call (R := Two (Two R RC) V) (.inl (.inl x))) (k₂ : ∀ z, k (.inr z) = call (R := Two (Two R RC) V) (.inr z))
    (q : Prog _ (Two R V) α) (T s) : ((q.via k).serve (keeps ν) T).serve h s = (·, s) <$> q.serve (keeps ν) T := by
  induction q using Prog.induction_do generalizing T with
  | hp a => rfl
  | hs β l f ih => simp only [via_bind, via_sample, serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x f ih =>
    have : ((k x).serve (keeps ν) T).serve h s = (·, s) <$> keeps ν x T := by
      rcases x with x | z
      · simp only [k₁, serve_call, keeps, serve_map, e, Functor.map_map]
      · simp only [k₂, serve_call, keeps]; cases T z <;> rfl
    simp only [via_bind, via_call, serve_seq, serve_call, this, bind_map_left, _root_.map_bind, ih]
/-- The hosts of `beside` and `joint`, at plain types of states. -/
def backs (RC : C → Type) : (x : S ⊕ C) → b.σ → Prog ((Q ⊕ C) ⊕ b.Z) (Two (Two R RC) b.V) (Two B RC x × b.σ) := (b.beside RC).back
def hosts (B : S → Type) (c : Code I (Two R RC) α J R β) : (x : S ⊕ C) → c.σ → Prog (S ⊕ Q) (Two B R) (Two B RC x × c.σ) := (joint B c).host
theorem turn_serve {c : Code I (Two R RC) α J R β} (pc : Passes c) (p : Prog _ (Two B RC) α) (s t T) :
    ((p.serve (backs b RC) t).serve (keeps b.ζ) T).serve c.host s = (fun r => (((r.1.1.1, r.1.2), r.2), r.1.1.2)) <$>
      ((p.serve (hosts B c) s).serve (below b) t).serve (keeps b.ζ) T := by
  induction p using Prog.induction_do generalizing s t T with
  | hp a => rfl
  | hs β l f ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x f ih =>
    have : ((backs b RC x t).serve (keeps b.ζ) T).serve c.host s = (fun r => (((r.1.1.1, r.1.2), r.2), r.1.1.2)) <$>
        ((hosts B c x s).serve (below b) t).serve (keeps b.ζ) T := by
      rcases x with x | m
      · refine (passes_back b.ζ pc (fun _ => rfl) (fun _ => rfl) _ _ _).trans ?_
        rw [show hosts B c (.inl x) s = (·, s) <$> call (R := Two B R) (.inl x) from rfl]
        simp only [serve_map, serve_call, below, Functor.map_map]
      · rw [show hosts B c (.inr m) s = right (c.host (.inr m) s) from rfl,
          show backs b RC (.inr m) t = (·, t) <$> call (R := Two (Two R RC) b.V) (.inl (.inr m)) from rfl]
        simp only [below_right, serve_map, keeps_left, Functor.map_map, serve_call, keeps]
    simp only [serve_seq, serve_call, this, bind_map_left, _root_.map_bind, ih]
theorem turn_eq (A : I → Prog _ (Two B RC) α) (i) : b.turn A i = aside b.ζ (Prod.fst <$> (A i).serve (backs b RC) b.start) := rfl
theorem both_run (c : Code I (Two R RC) α J R β) (A j) : (joint B c).run A j =
    right (c.first j) >>= fun y => (A y.1).serve (hosts B c) y.2 >>= fun r => right (c.last r.1 r.2) := rfl
theorem turn_run {c : Code I (Two R RC) α J R β} (pc : Passes c) (A j) : c.run (b.turn A) j = b.ideal ((joint B c).run A j) := by
  rw [ideal_eq, both_run]
  simp only [turn_eq, Code.run, turn_serve b pc, aside, serve_seq, below_right, serve_map, keeps_left, bind_map_left,
    _root_.map_bind, Functor.map_map, id_map']
/-- Two classes of calls, each with its own cost. -/
theorem calls_two {m₁ m₂ : Q → Bool} {a : G → Bool} {k w : ℕ} {host : (x : Q) → σ → Prog G RG (R x × σ)}
    (hh : ∀ x s, Law.Calls a (host x s) (k * (m₁ x).toNat + w * (m₂ x).toNat)) {p : Prog Q R α} {n N : ℕ}
    (h₁ : Law.Calls m₁ p n) (h₂ : Law.Calls m₂ p N) (s : σ) : Law.Calls a (p.serve host s) (k * n + w * N) := by
  induction p generalizing n N s with
  | ret a => trivial
  | draw l f ih => exact fun y hy => ih y (h₁ y hy) (h₂ y hy) s
  | ask x f ih =>
    refine Hop.calls_le (p := host x s) (hh x s) (fun r => ih r.1 (h₁.2 r.1) (h₂.2 r.1) r.2) (le_of_eq ?_)
    rw [add_add_add_comm, ← Nat.mul_add, ← Nat.mul_add, Nat.add_sub_cancel' h₁.1, Nat.add_sub_cancel' h₂.1]

theorem anyGame : AnyGame := by
  intro S Q B R b I C α RC c A pc
  refine ⟨through_run b c A (), turn_run b pc A (), fun E F m n ε w h => ?_, fun m h N n₁ w n₃ hA hN h₁ h₂ h₃ => ?_⟩
  · rw [through_run, turn_run b pc]; exact w _ h
  · refine Hop.calls_le (calls_right.2 h₁) (fun y => Hop.calls_add (calls_two (k := 1) (w := w) (fun x s => ?_) (hA y.1) (hN y.1) y.2)
      fun r => calls_right.2 (h₃ r.1 r.2)) (by omega)
    rcases x with x | y
    · exact calls_map_call _ _ (by simp)
    · exact calls_mono (calls_right.2 (h₂ y s)) (by simp)
theorem anyJudge : AnyJudge := fun _ _ _ _ b _ A f => ⟨by simp only [real_bind, real_left, real_right], by
  simp only [ideal_eq, layer_run, aside, serve_seq, below_left, below_right, serve_map, keeps_left, bind_map_left, _root_.map_bind,
    Functor.map_map, id_map']⟩

/-! ## Values in an exact bridge -/
variable {b} {E : Env S B} {F : Env Q R} (ex : b.Exact E F)
include ex
theorem pr_game {c : Code I (Two R RC) α Unit R Prop} (pc : Passes c) (A) :
    E.Pr ((through b.read c).run A ()) = F.Pr (c.run (b.turn A) ()) := by rw [through_run, turn_run b pc, Env.Pr, Env.Pr, ex]
theorem pr_judge (A : Unit → Prog S B α) (f : α → Prog Q R Prop) :
    E.Pr (A () >>= fun a => (f a).via b.read) = F.Pr (b.layer.run A () >>= f) := by
  rw [(anyJudge _ _ _ _ b _ A f).1, (anyJudge _ _ _ _ b _ A f).2, Env.Pr, Env.Pr, ex]
theorem law_read (p : Prog Q R α) : E.law (p.via b.read) = F.law p := by rw [← real_right, ex, ideal_right]
theorem pr_read (p : Prog Q R Prop) : E.Pr (p.via b.read) = F.Pr p := by rw [Env.Pr, Env.Pr, law_read ex]
end VrfRefine.Raw.Proof
