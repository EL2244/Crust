import Vrf.Symmetric.Statement.AsconAnyKey
import Vrf.Symmetric.Proof.Unique
import Vrf.Qrom.Normal
import Vrf.Core.Proof.Unique
import Vrf.Vole.Quantum.Main
/-! # Efforts, and the outer hash on a pinned value -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vrf.Core Vole Qrom
open Common hiding beside right
open Quantum (Tabled Code)
variable {Q Q' G Z Y α β : Type} {R : Q → Type} {R' : Q' → Type} {RG : G → Type} {V : Z → Type}

theorem plain_of_reads {o : Q → Bool} {p : Prog Q R α} {j} (u : Reads o o p j) : Law.Plain o p j := by
  induction p generalizing j with
  | ret => trivial
  | draw => exact u
  | ask x k ih => have := u.2; simp only [u.1, Bool.toNat_true] at this; exact ⟨u.1, this.1, fun r => ih r (this.2 r)⟩
namespace Effort
/-- The calls that a marks are oracle calls, and those that o marks count. -/
def Has (a o : Q → Bool) (p : Prog Q R α) : Effort → Prop
  | .classical h => Law.Calls o p h | .quantum q d h => Counted a o 1 q d h p
def add : Effort → ℕ → Effort | .classical h, n => .classical (h + n) | .quantum q d h, n => .quantum q d (h + n)
def q : Effort → ℕ | .classical _ => 0 | .quantum q .. => q
def d : Effort → ℕ | .classical _ => 0 | .quantum _ d _ => d
def h : Effort → ℕ | .classical h => h | .quantum _ _ h => h
variable {e : Effort} {a o : Q → Bool} {p : Prog Q R α}
theorem has_of_fits (u : e.Fits a p) : e.Has a a p := by cases e <;> exact u
theorem fits_of_has (u : e.Has a a p) : e.Fits a p := by cases e <;> exact u
theorem work_eq (n) : e.work n = Core.work e.q e.d (e.h + n : ℕ) := by
  cases e
  · simp only [work, q, d, h, Core.work, Nat.cast_zero, mul_zero, Real.sqrt_zero, add_zero, Nat.cast_add]
    exact (Real.sq_sqrt (by positivity)).symm
  · rfl
theorem work_add (m n) : (e.add m).work n = e.work (m + n) := by cases e <;> simp [work, add, add_assoc]
theorem work_nonneg (n) : 0 ≤ e.work n := work_eq n ▸ sq_nonneg _
theorem Has.counted (u : e.Has a o p) : Counted a o 1 e.q e.d e.h p := by
  cases e; exacts [(Counted.classical u).mono zero_le_one le_rfl le_rfl le_rfl, u]
theorem Has.via {a' o' : Q' → Bool} (u : e.Has a o p) {f : (x : Q) → Prog Q' R' (R x)}
    (hf : ∀ x, Reads a' o' (f x) (if o x then 1 else 0)) : e.Has a' o' (p.via f) := by
  cases e
  · simpa only [Has, one_mul] using Hop.calls_via (k := 1) u fun x => by have := (hf x).calls; revert this; cases o x <;> simp
  · simpa only [Has, one_mul] using Counted.via u hf
theorem Has.bind (u : e.Has a o p) {f : α → Prog Q R β} {n} (hf : ∀ y, Law.Calls o (f y) n) : (e.add n).Has a o (p >>= f) := by
  cases e; exacts [Hop.calls_add u hf, Counted.bind u hf]
theorem Has.map (u : e.Has a o p) (f : α → β) : e.Has a o (f <$> p) := by
  cases e; exacts [lawCalls_map f u, Counted.map u f]
theorem Has.leaves (u : e.Has a o p) {L : α → Prop} (hl : Leaves L p) {f : α → Prog Q R β} {n} (b : β)
    (hf : ∀ y, L y → Law.Calls o (f y) n) : (e.add n).Has a o (p >>= f) := by
  rw [Nizk.bind_congr_leaves hl (g := fun y => if L y then f y else pure b) fun y h => (if_pos h).symm]
  exact u.bind fun y => by split_ifs with h; exacts [hf y h, trivial]
/-- Code that passes oracle calls on, and answers messages with no call. -/
theorem Fits.run [Nonempty β] {a' : Q' → Bool} (u : e.Fits a p) (c : Code Unit R α Unit R' β) (f : (x : Q) → a x → Prog Q' R' (R x))
    (hf : ∀ x h, Reads a' a' (f x h) 1) (pw : ∀ x s h, c.host x s = (·, s) <$> f x h)
    (quiet : ∀ x s, ¬ a x → Law.Calls a' (c.host x s) 0) {s} (first : c.first () = pure ((), s)) (last : ∀ r s, Law.Calls a' (c.last r s) 0) :
    ∃ p', e.Fits a' p' ∧ (c.run (fun _ => p) ()).Same p' := by
  have own {p : Prog Q R α} (s n) : Law.Own a a' c.host p s n := by
    induction p generalizing s n with
    | ret => trivial
    | draw _ _ ih => exact fun b _ => ih b s n
    | ask x k ih =>
      unfold Law.Own; split_ifs with h
      exacts [fun r => ih r s n, Law.spends_of_calls (quiet x s h) n.zero_le fun r m _ => ih r.1 r.2 m]
  cases e with
  | classical h =>
    refine ⟨_, ?_, .refl _⟩
    rw [Code.run, first, pure_bind]
    refine Hop.calls_add (m := 0) ?_ fun _ => last ..
    simpa using Normal.calls_serve (k := 1) u (fun x s => by
      by_cases h : a x
      · rw [pw x s h, h]; exact lawCalls_map _ (hf x h).calls
      · simpa [h] using quiet x s h) s
  | quantum q d h =>
    obtain ⟨B, m, e⟩ := u
    replace m : B.Caps a 1 q d h := ⟨m.1, fun i => (m.2 i).mono (fun _ => plain_of_reads) le_rfl le_rfl le_rfl⟩
    have := (enters _ _ _ _ B a 1 q d h m).2 _ _ _ _ c a' a' 1 0 0 0 () (fun x s h => ⟨_, hf x h, pw x s h⟩)
      (by rw [first]; exact own _ _) last
    refine ⟨_, by simpa only [Fits, one_mul, zero_add] using this, ?_⟩
    simp only [Code.run, first, pure_bind]
    exact (Prog.Same.serve e _ _).bind fun _ => .refl _
end Effort
open Effort

/-- What a program does in E when the table g answers the calls of the further world. -/
def down (k : (x : Q') → Prog (Q ⊕ G) (Two R RG) (R' x)) (g : (x : G) → RG x) (x : Q') : Prog Q R (R' x) :=
  ((k x).via Proof.swap).via (Math.fill g)
theorem via_down (k : (x : Q') → Prog (Q ⊕ G) (Two R RG) (R' x)) (g) (p : Prog Q' R' α) :
    ((p.via k).via Proof.swap).via (Math.fill g) = p.via (down k g) := by rw [via_via, via_via]; congr 1; funext x; exact (via_via ..).symm
theorem left_down (g : (x : G) → RG x) (p : Prog Q R α) : ((left p).via Proof.swap).via (Math.fill g) = p := by
  rw [left, via_via, via_via]; exact (congrArg (Prog.via · p) (funext fun x => by
    simp only [via_call, Proof.swap, Math.fill])).trans (via_self p)
theorem reads_down {k : (x : Q') → Prog (Q ⊕ G) (Two R RG) (R' x)} {x n} (h : Reads all all (k x) n) (g) : Reads all all (down k g x) n := by
  refine reads_of_calls (Hop.noDraw_via (Hop.noDraw_via h.noDraw fun | .inl _ | .inr _ => fun _ => trivial)
    fun | .inl _ => trivial | .inr _ => fun _ => trivial) ?_
  have := Hop.calls_via (k := 1) (c' := all) (r := Math.fill g) (Hop.calls_via (k := 1) (c' := all) (r := Proof.swap) h.calls
    fun | .inl _ | .inr _ => Hop.calls_one _) fun | .inl _ => trivial | .inr _ => Hop.calls_one _
  simpa only [one_mul, down] using this
/-- A linear bound at each table of the further world. -/
theorem Via.le_add {E : Env Q R} {F : Env G RG} {E' : Env Q' R'} {k} (u : Via E' (beside E F) k) (hF : Tabled F all)
    {p p' : Prog Q' R' Prop} {c : ℝ} (h : ∀ g, E.Pr (p.via (down k g)) ≤ E.Pr (p'.via (down k g)) + c) : E'.Pr p ≤ E'.Pr p' + c := by
  have pr (p : Prog Q' R' Prop) : E'.Pr p = F.Pr (Proof.inline E ((p.via k).via Proof.swap)) := by
    rw [u.pr, Via.swap.pr, Env.Pr, ← Proof.law_inline, Env.Pr]
  have fx (g) (p : Prog Q' R' Prop) : (Env.fixed g).Pr (Proof.inline E ((p.via k).via Proof.swap)) = E.Pr (p.via (down k g)) := by
    rw [Env.Pr, Proof.law_inline, Via.fill g, via_down, Env.Pr]
  have := (steady_of_tabled hF).le (p := Proof.inline E ((p.via k).via Proof.swap))
    (q := Proof.inline E ((p'.via k).via Proof.swap)) (a := 1) (c := c) fun g => by rw [fx g p, fx g p']; linarith [h g]
  rw [pr p, pr p']; linarith
theorem Via.le {E : Env Q R} {F : Env G RG} {E' : Env Q' R'} {k} (u : Via E' (beside E F) k) (hF : Tabled F all)
    {p : Prog Q' R' Prop} {c : ℝ} (h : ∀ g, E.Pr (p.via (down k g)) ≤ c) : E'.Pr p ≤ c := by
  have := u.le_add hF (p := p) (p' := pure False) (c := c) fun g => by rw [via_pure, Math.pr_pure, if_neg id, zero_add]; exact h g
  rwa [Math.pr_pure, if_neg id, zero_add] at this

/-- Uniqueness of values. -/
def Firm (S : Verifier Q R) (E : Env Q R) (T : S.Truth) (b : Effort → ℕ → ℝ) : Prop :=
  ∀ (e : Effort) m A, e.Fits all (A ()) → Short m A → S.wrong E T A ≤ b e m
theorem via_anyOf (k : (x : Q) → Prog Q' R' (R x)) (f : α → Prog Q R Prop) (l : List α) :
    (anyOf l f).via k = anyOf l fun a => (f a).via k := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [anyOf, List.foldr_cons, via_bind, via_pure] at ih ⊢; rw [ih]
variable {S : Verifier Q R} {E : Env Q R} {T : S.Truth} {b : Effort → ℕ → ℝ}
/-- An owner may hold random oracles of its own. -/
theorem Firm.aside (H : Firm S E T b) (ν : (z : Z) → PMF (V z)) {e : Effort} {m} {p p' : Prog _ (Two R V) (List S.Claim)}
    (u : e.Fits all p') (s : p.Same p') (l : Leaves (·.length ≤ m) p) : S.wrong E T (fun _ => Common.aside ν p) ≤ b e m := by
  let cut (l : List S.Claim) := l.take m
  have : p.Same (cut <$> p') := by
    exact (Prog.Same.of_eq ((id_map p).symm.trans (Nizk.map_congr_leaves l (f := id) fun a h => (List.take_of_length_le h).symm))).trans (s.map _)
  rw [Verifier.wrong, Normal.aside_bind, ← Normal.beside_pr, (this.left _).pr]
  refine Via.refl.le (Quantum.Lifting.tabled_random _ _) fun g => le_of_eq_of_le ?_ (H e m (fun _ => (cut <$> p').via (down call g))
    (fits_of_has (((has_of_fits u).map _).via fun _ => reads_down (reads_call rfl le_rfl) g))
    (Nizk.leaves_via (A := fun l : List S.Claim => l.length ≤ m) (Hop.leaves_map _ fun _ => List.length_take_le ..) _))
  rw [via_bind, Verifier.wrong]
  refine congrArg (fun f => E.Pr (_ >>= f)) (funext fun l => ?_)
  rw [← via_down, via_self, left_down]
theorem anyKey_of_firm (hE : Tabled E all) (H : Firm S E T b) (μ : PMF Y) :
    AnyKey (S.hashed Y) (beside E (.random fun _ => μ)) (T.hashed Y) μ b := by
  have wrong (e : Effort) m A (u : e.Fits all (A ())) (l : Short m A) :
      (S.hashed Y).wrong (beside E (.random fun _ => μ)) (T.hashed Y) A ≤ b e m := by
    refine ((Normal.forks _ _ _ S E μ hE).2 T A).trans (le_of_eq_of_le ?_ (H.aside (fun _ => μ) u (.refl _) l))
    simp only [Verifier.wrong, Normal.holding_run, id_map]
  refine ⟨wrong, fun e A u => ?_, fun e target A p u p0 hp => ?_, fun e m N χ want A ε u ε0 hε => ?_⟩
  · have e : (S.hashed Y).pair.run A () = (fun c => [c.1, (c.1.1, c.1.2.1, c.2)]) <$> A () := by
      change (A ()).serve (fun x s => (·, s) <$> call x) () >>= (fun r => pure _) = _
      rw [serve_still (fun x => call x), via_self, bind_map_left]; rfl
    refine ((Proof.forksAreWrong _ _ _ (Normal.tabled_beside hE _)).1 (S.hashed Y) (T.hashed Y) A).trans (wrong _ 2 _ ?_ ?_)
    · rw [e]; exact fits_of_has ((has_of_fits u).map _)
    · rw [Short, e]; exact Hop.leaves_map _ fun _ => le_rfl
  · exact (Normal.chosen _ _ _ S E μ target A p 1 e.q e.d e.h hE p0 hp (counted_mark (fun _ _ => rfl) (has_of_fits u).counted)).trans_eq
      (by rw [work_eq]; simp)
  · refine (Normal.late _ _ N _ S E μ T m χ want A ε 1 e.q e.d e.h hE ε0 hε (counted_mark
      (fun | .inl (.inr _), _ => rfl) (has_of_fits u).counted)).trans (add_le_add (add_le_add le_rfl ?_) (by rw [work_eq]; simp))
    let L := Normal.toClaims (S := S) (N := N) (m := m) μ χ
    obtain ⟨p', f, s⟩ := u.run (a' := all) (codeOf L) (fun | .inl x, _ => call x) (fun | .inl _, _ => reads_call rfl le_rfl)
      (fun | .inl _, _, _ => rfl) (fun | .inl _, _, h => (h rfl).elim | .inr _, none, _ => fun _ _ => trivial | .inr _, some _, _ => trivial)
      rfl fun _ _ => trivial
    refine H.aside (fun _ => μ) f s (Hop.leaves_bind (Hop.leaves_true ((A ()).serve L.host none)) fun r _ => ?_)
    show (Option.elim r.2 _ _ : List _).length ≤ m
    cases r.2
    exacts [Nat.zero_le _, (List.length_filterMap_le ..).trans List.length_finRange.le]
end Vrf.Symmetric
