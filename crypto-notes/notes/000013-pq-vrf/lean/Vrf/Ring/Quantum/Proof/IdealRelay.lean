import Vrf.Ring.Quantum.Proof.IdealBase
import Vrf.Qrom.Proof.Plant.Tables
/-! # The members with a cache, on keyed calls and on a drawn permutation -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Vrf.Ring.QIdeal
open Common Classical Function Vrf.Qrom Fintype Vrf.Core Equiv
open Symmetric.Ideal (mean_fixed mean_fixed_map mean_fixed_sample)
open scoped ENNReal
variable {A B K Q α β : Type} {R : Q → Type} {U : ℕ} [Fintype A] [Fintype B] [AddCommGroup B] [Fintype K] [AddCommGroup K]

/-- The calls of H, P and its inverse, requests and tests. -/
abbrev Ask (U : ℕ) (A B K : Type) := (A ⊕ B ⊕ B) ⊕ (Fin U × A ⊕ Fin U × K)
abbrev Ans (U : ℕ) (A B K : Type) : Ask U A B K → Type := Two (fun _ => B) (Tell U K A B)
/-- A member and a label, with the point and the value. -/
abbrev Entry (U : ℕ) (A B : Type) := (Fin U × A) × B × B
variable (i o : K →+ B) (a₀ : A)
def owner (y : Fin U → B) (hash : A → Prog Q R B) (perm : B ⊕ B → Prog Q R B) (fresh : Fin U → B → Prog Q R B)
    (test : Fin U × K → Prog Q R Bool) : (c : Ask U A B K) → List (Entry U A B) → Prog Q R (Ans U A B K c × List (Entry U A B))
  | .inl (.inl a), s => (·, s) <$> hash a
  | .inl (.inr x), s => (·, s) <$> perm x
  | .inr (.inl e), s => if e.2 = a₀ then pure (y e.1, s) else (s.find? (·.1 = e)).elim
      (do let h ← hash e.2; let v ← fresh e.1 h; pure (v, s ++ [(e, h, v)])) fun x => pure (x.2.2, s)
  | .inr (.inr t), s => (·, s) <$> test t
abbrev One (B : Type) : Unit → Type := fun _ => B
abbrev KProg (U : ℕ) (A B K : Type) :=
  Prog (Keyed.Call (One B) (Fin U → K) (Fin U × K) A) (Keyed.Call.Reply (fun _ => Bool) fun _ => B)
def req (u : Fin U) (h : B) : Keyed.Req (One B) (Fin U → K) := { key := (), z s := h + i (s u), lam s := o (s u) }
def relay (y : Fin U → B) := owner (R := Keyed.Call.Reply (M := One B) (Sec := Fin U → K) (fun _ : Fin U × K => Bool) fun _ : A => B) a₀ y
  (fun a => .ask (.side a) .ret) (fun | .inl x => .ask (.fwd () x) .ret | .inr x => .ask (.inv () x) .ret)
  (fun u h => .ask (.keyed 1 fun _ => req i o u h) fun v => .ret (v 0)) fun t => .ask (.test t) .ret
def see (ok : Option (Fin U → K)) (t : Fin U × K) : Bool := ok.elim false fun k => decide (k t.1 = t.2)
def coin : Prog Q R B := .draw (unif (Fin 1 → B)) fun y => .ret (y 0)
/-- The members on a drawn permutation, with keys or with uniform values. -/
def below (P : Perm B) (ok : Option (Fin U → K)) (y : Fin U → B) := owner (R := fun _ : A => B) a₀ y call (fun x => pure (x.elim P P.symm))
  (fun u h => ok.elim coin fun k => pure (P (h + i (k u)) + o (k u))) fun t => pure (see ok t)
def head : KProg U A B K (B × (Fin U → B)) := .ask (.side a₀) fun h => .ask (.keyed U fun u => req i o u h) fun y => .ret (h, y)
variable (p : Prog (Ask U A B K) (Ans U A B K) α)
def player : KProg U A B K ((α × List (Entry U A B)) × B × (Fin U → B)) :=
  head i o a₀ >>= fun y => (·, y) <$> p.serve (relay i o a₀ y.2) []
def base (h : B) (y : Fin U → B) : List (Entry U A B) := List.ofFn fun u => ((u, a₀), h, y u)
def logged (e : Entry U A B) : (c : Keyed.Req (One B) (Fin U → K)) × One B c.key := ⟨req i o e.1.1 e.2.1, e.2.2⟩

theorem relay_host (b : Bool) (P k y) (l s : List (Entry U A B)) :
    (p.serve (relay i o a₀ y) s).serve (Keyed.host see b P k) ((l ++ s).map (logged i o)) =
      (fun r => (r, (l ++ r.2).map (logged i o))) <$> p.serve (below i o a₀ (P ()) (if b then some k else none) y) s := by
  rw [serve_serve_pair, show ((s, (l ++ s).map (logged i o)) : _ × Keyed.Log (One B) (Fin U → K)) =
    (fun s : List (Entry U A B) => (s, (l ++ s).map (logged i o))) s from rfl,
    ← serve_abs (h := below i o a₀ (P ()) (if b then some k else none) y)
      (fun s : List (Entry U A B) => (s, (l ++ s).map (logged i o))) fun x e => ?_]
  · simp only [Functor.map_map]
  rcases x with (z | _ | _) | x | x
  iterate 3 rfl
  · simp only [relay, below, owner]
    split
    · rfl
    cases e.find? (·.1 = x)
    · refine congrArg (Prog.ask _) (funext fun h => ?_)
      cases b
      · refine congrArg (Prog.draw _) (funext fun y => ?_)
        show Prog.ret _ = Prog.ret _
        simp [logged]
      · show Prog.ret _ = Prog.ret _
        simp [logged, req]
    · rfl
  · cases b <;> rfl
/-- The values at the free label. -/
def first (b : Bool) (P : Perm B) (k : Fin U → K) (h : B) : PMF (Fin U → B) :=
  if b then .pure fun u => P (h + i (k u)) + o (k u) else unif _
theorem game_eq (b : Bool) (H : A → B) (φ) : mean (fixed H (Keyed.game (unif (Fin U → K)) see b (player i o a₀ p))) φ =
    mean (unif _) fun k => mean (unif (Perm B)) fun P => mean (first i o b P k (H a₀)) fun y =>
      mean (fixed H (p.serve (below i o a₀ P (if b then some k else none) y) [])) fun r =>
        φ ((r, H a₀, y), k, (base a₀ (H a₀) y ++ r.2).map (logged i o)) := by
  refine (mean_bind _ _ _).trans (congrArg _ (funext fun k => (mean_bind _ _ _).trans ?_))
  rw [← mean_unif_congr (Equiv.funUnique Unit (Perm B))]
  refine congrArg₂ mean (by congr; exact Subsingleton.elim _ _) (funext fun P => ?_)
  have e (y) (l) (hl : l = (base a₀ (H a₀) y ++ []).map (logged i o)) : mean (fixed H ((((·, H a₀, y) <$> p.serve (relay i o a₀ y) []).serve
      (Keyed.host see b P k) l) >>= fun r => pure (r.1, k, r.2))) φ = mean (fixed H (p.serve (below i o a₀ (P ()) (if b then some k else none) y) []))
      fun r => φ ((r, H a₀, y), k, (base a₀ (H a₀) y ++ r.2).map (logged i o)) := by
    rw [hl, Common.serve_map, relay_host]
    simp only [bind_pure_comp, Functor.map_map, mean_fixed_map]
  cases b
  · exact (mean_bind _ _ _).trans (congrArg _ (funext fun y => e y _ (by simp [base, List.map_ofFn, comp_def, logged])))
  · rw [first, if_pos rfl, mean_pure]; exact e _ _ (by simp [base, List.map_ofFn, comp_def, logged, req])

/-- The table of all answers. -/
def answers (H : A → B) (P : Perm B) (f : Fin U × A → B) (t : Fin U × K → Bool) : Table (Ans U A B K)
  | .inl (.inl a) => H a | .inl (.inr x) => x.elim P P.symm | .inr (.inl e) => f e | .inr (.inr x) => t x
def value (H : A → B) (P : Perm B) (k : Fin U → K) (e : Fin U × A) : B := P (H e.2 + i (k e.1)) + o (k e.1)
theorem cached (H P k) (φ : α → ℝ≥0∞) (s : List (Entry U A B)) (hs : ∀ x ∈ s, x.2.2 = value i o H P k x.1) :
    mean (fixed H (p.serve (below i o a₀ P (some k) fun u => P (H a₀ + i (k u)) + o (k u)) s)) (fun r => φ r.1) =
      mean (fixed (answers H P (value i o H P k) (see (some k))) p) φ := by
  induction p generalizing s with
  | ret a => exact (mean_pure _ _).trans (mean_pure _ _).symm
  | draw d f ih => exact (mean_bind _ _ _).trans ((congrArg _ (funext fun b => ih b s hs)).trans (mean_bind _ _ _).symm)
  | ask x f ih =>
    rcases x with (z | x) | ⟨u, a⟩ | x
    iterate 2 exact ih _ s hs
    · simp only [Prog.serve, below, owner]
      split
      · rename_i e; subst e; exact ih _ s hs
      cases he : s.find? (·.1 = (u, a)) with
      | none =>
        exact ih _ (s ++ [((u, a), _, _)]) fun e he => (List.mem_append.1 he).elim (hs e) fun h => by rw [List.mem_singleton.1 h]; rfl
      | some e =>
        have e1 : e.1 = (u, a) := by simpa using List.find?_some he
        have := ih e.2.2 s hs
        rw [hs e (List.mem_of_find?_eq_some he), e1] at this
        simp only [Option.elim, hs e (List.mem_of_find?_eq_some he), e1]
        exact this
    · exact ih _ s hs
theorem mean_coin (g : Table R) (f : B → Prog Q R β) (φ : β → ℝ≥0∞) :
    mean (fixed g (coin >>= f)) φ = mean (unif B) fun v => mean (fixed g (f v)) φ := by
  rw [← mean_unif_congr (Equiv.funUnique (Fin 1) B)]; exact mean_bind _ _ _
/-- The values that are known, over the table f. -/
def over' (y : Fin U → B) (s : List (Entry U A B)) (f : Fin U × A → B) (e : Fin U × A) : B :=
  if e.2 = a₀ then y e.1 else (s.find? (·.1 = e)).elim (f e) (·.2.2)
theorem lazily (H P y) (φ : α → ℝ≥0∞) (s : List (Entry U A B)) :
    mean (fixed H (p.serve (below i o a₀ P none y) s)) (fun r => φ r.1) =
      mean (unif _) fun f => mean (fixed (answers H P (over' a₀ y s f) (see none)) p) φ := by
  induction p generalizing s with
  | ret a => exact (mean_pure _ _).trans ((mean_const _ _).symm.trans (congrArg _ (funext fun _ => (mean_pure _ _).symm)))
  | draw d f ih =>
    exact (mean_bind _ _ _).trans ((congrArg _ (funext fun b => ih b s)).trans
      ((mean_comm _ _ _).trans (congrArg _ (funext fun _ => (mean_bind _ _ _).symm))))
  | ask x f ih =>
    rcases x with (z | x) | e | x
    iterate 2 exact ih _ s
    · show _ = mean _ fun t => mean (fixed _ (f (over' a₀ y s t e))) φ
      simp only [Prog.serve, below, owner]
      split
      · rename_i h; simp only [show ∀ t, over' a₀ y s t e = y e.1 from fun _ => if_pos h]; exact ih _ s
      rename_i h
      cases he : s.find? (·.1 = e) with
      | none =>
        refine (mean_coin H (fun v => (f v).serve (below i o a₀ P none y) (s ++ [(e, H e.2, v)])) _).trans ?_
        rw [Modes.unif_update e, mean_comm]
        refine congrArg _ (funext fun v => (ih v _).trans (congrArg _ (funext fun t => ?_)))
        have : over' a₀ y s (update t e v) = over' a₀ y (s ++ [(e, H e.2, v)]) t := funext fun e' => by
          by_cases c : e' = e
          · subst c; simp [over', List.find?_append, he]
          · simp [over', List.find?_append, c, Ne.symm c]
        rw [← this, show over' a₀ y s (update t e v) e = v by simp [over', h, he]]
      | some x => simp only [show ∀ t, over' a₀ y s t e = x.2.2 from fun _ => by simp [over', h, he]]; exact ih _ s
    · exact ih _ s
theorem mean_over (φ : (Fin U × A → B) → ℝ≥0∞) :
    mean (unif _) (fun y => mean (unif _) fun f => φ (over' a₀ y [] f)) = mean (unif _) φ := by
  let e : Perm ((Fin U → B) × (Fin U × A → B)) := Involutive.toPerm (fun x => (fun u => x.2 (u, a₀), over' a₀ x.1 [] x.2)) fun x =>
    Prod.ext (funext fun u => by simp [over']) (funext fun ⟨u, a⟩ => by by_cases c : a = a₀ <;> simp [over', c])
  have := mean_unif_equiv e fun x => φ x.2
  rw [mean_unif_prod, mean_unif_prod] at this
  exact this.trans (mean_const _ (mean (unif _) φ))
theorem law_random (u : Prog A (fun _ => B) α) (φ) :
    mean ((Env.random fun _ : A => unif B).law u) φ = mean (unif (A → B)) fun H => mean (fixed H u) φ := by
  obtain ⟨τ, a, -, b, -⟩ := randomTable A (fun _ => B) fun _ => unif B
  obtain rfl : τ = unif (A → B) := PMF.ext fun g => by simp [a, ENNReal.inv_pow]
  rw [b, Proof.law_table, mean_bind]; rfl
/-- The chance of an event in the game of keyed calls. -/
theorem chance_eq (b V) : Keyed.chance (unif (Fin U → K)) see (.random fun _ : A => unif B) b (player i o a₀ p) V =
    (mean (unif (A → B)) fun H => mean (unif _) fun k => mean (unif (Perm B)) fun P => mean (first i o b P k (H a₀)) fun y =>
      mean (fixed H (p.serve (below i o a₀ P (if b then some k else none) y) [])) fun r =>
        ind (V ((r, H a₀, y), k, (base a₀ (H a₀) y ++ r.2).map (logged i o)))).toReal := by
  rw [Keyed.chance, mass, ← mean_ind, law_random]; simp only [game_eq]
variable (p : Prog (Ask U A B K) (Ans U A B K) Prop)
def real : ℝ≥0∞ := mean (unif (A → B)) fun H => mean (unif (Perm B)) fun P => mean (unif _) fun k =>
  mean (fixed (answers H P (value i o H P k) (see (some k))) p) ind
def blank : ℝ≥0∞ := mean (unif (A → B)) fun H => mean (unif (Perm B)) fun P => mean (unif _) fun f =>
  mean (fixed (answers H P f (see none)) p) ind
theorem real_eq : Keyed.chance (unif (Fin U → K)) see (.random fun _ : A => unif B) true (player i o a₀ p) (·.1.1.1) =
    (real i o p).toReal := by
  rw [chance_eq]
  refine congrArg _ (congrArg _ (funext fun H => (mean_comm _ _ _).trans (congrArg _ (funext fun P => congrArg _ (funext fun k => ?_)))))
  exact (mean_pure _ _).trans (cached i o a₀ p H P k ind [] nofun)
theorem blank_eq : Keyed.chance (unif (Fin U → K)) see (.random fun _ : A => unif B) false (player i o a₀ p) (·.1.1.1) =
    (blank p).toReal := by
  rw [chance_eq]
  refine congrArg _ (congrArg _ (funext fun H => (mean_comm _ _ _).trans (congrArg _ (funext fun P => ?_))))
  simp only [first, Bool.false_eq_true, if_false, mean_const, lazily i o a₀ p H P _ ind]
  exact mean_over a₀ fun f => mean (fixed (answers H P f (see none)) p) ind
end Vrf.Ring.QIdeal
