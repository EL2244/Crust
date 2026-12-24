import Vrf.Qrom.Proof.Normal.Base
import Quantum.Proof.BuiltTableOwn
import Quantum.Borrow.Proof.Chain
/-! # Two hosts around one program, and private tables read at fixed values -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Vrf.Core Function Vrf.Math
open Quantum (Still Mixture Tabled Code)
open Common hiding right
open scoped ENNReal
variable {Q G G' Z Z' T Y α β γ σ τ : Type} {R : Q → Type} {RG : G → Type} {RG' : G' → Type} {V : Z → Type} {V' : Z' → Type}

theorem fixed_serve (g : (x : G) → RG x) (h : (x : Q) → σ → Prog G RG (R x × σ)) (p : Prog Q R α) (s : σ) :
    fixed g (p.serve h s) = lawWith (fun x s => fixed g (h x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext fun b => ih b s)
  | ask x k ih => exact (fixed_seq g (h x s) _).trans (congrArg _ (funext fun r => ih r.1 r.2))
/-- Hosts on related states give equal answers and related states. -/
theorem run_eq {g : (x : G) → RG x} {g' : (x : G') → RG' x} {h : (x : Q) → σ → Prog G RG (R x × σ)}
    {h' : (x : Q) → τ → Prog G' RG' (R x × τ)} (Rel : σ → τ → Prop)
    (step : ∀ x s t, Rel s t → ∀ F F' : _ → PMF β, (∀ r s' t', Rel s' t' → F (r, s') = F' (r, t')) →
      (fixed g (h x s)).bind F = (fixed g' (h' x t)).bind F')
    {f : α × σ → PMF β} {f' : α × τ → PMF β} (last : ∀ a s t, Rel s t → f (a, s) = f' (a, t)) (p : Prog Q R α) {s t} (i : Rel s t) :
    (fixed g (p.serve h s)).bind f = (fixed g' (p.serve h' t)).bind f' := by
  induction p generalizing s t with
  | ret a => exact (PMF.pure_bind ..).trans ((last a s t i).trans (PMF.pure_bind ..).symm)
  | draw d k ih => exact (PMF.bind_bind ..).trans ((congrArg d.bind (funext fun b => ih b i)).trans (PMF.bind_bind ..).symm)
  | ask x k ih =>
    rw [Prog.ask_eq, serve_seq, serve_seq, serve_call, serve_call, fixed_seq, fixed_seq, PMF.bind_bind, PMF.bind_bind]
    exact step x s t i _ _ fun r s' t' j => ih r j
/-- The same for a bound, where the first run is worth nothing once it is dead. -/
theorem run_le {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (Rel : σ → τ → Prop) (Dead : σ → Prop)
    (stay : ∀ x s, Dead s → ∀ r ∈ (h x s).support, Dead r.2)
    (step : ∀ x s t, Rel s t → ∀ F F' : _ → ℝ≥0∞, (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) →
      (∀ r s', Dead s' → F (r, s') = 0) → mean (h x s) F ≤ mean (h' x t) F')
    {φ : α × σ → ℝ≥0∞} {φ' : α × τ → ℝ≥0∞} (zero : ∀ a s, Dead s → φ (a, s) = 0) (last : ∀ a s t, Rel s t → φ (a, s) ≤ φ' (a, t))
    (p : Prog Q R α) {s t} (i : Rel s t) : mean (lawWith h p s) φ ≤ mean (lawWith h' p t) φ' := by
  induction p generalizing s t with
  | ret a => simpa only [lawWith, mean_pure] using last a s t i
  | draw d k ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b i
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    exact step x s t i _ _ (fun r s' t' j => ih r j) fun r s' d =>
      nonpos_iff_eq_zero.1 (mean_le _ fun y hy => (zero y.1 y.2 (lawWith_inv stay _ d y hy)).le)
theorem start_eq {g : (x : G) → RG x} {g' : (x : G') → RG' x} {d : PMF α} {p : Prog G RG γ} (f : α → γ) (e : fixed g p = d.map f)
    {k : γ → Prog G RG β} {k' : α → Prog G' RG' β} (h : ∀ y, fixed g (k (f y)) = fixed g' (k' y)) :
    fixed g (p >>= k) = fixed g' (sample d >>= k') := by
  rw [fixed_seq, fixed_seq, e, fixed_sample, PMF.bind_map]; exact congrArg _ (funext h)
theorem serve_nest (p : Prog Q R α) (h : (x : Q) → σ → Prog G RG (R x × σ)) (l : α × σ → Prog G RG β)
    (H : (x : G) → τ → Prog G' RG' (RG x × τ)) (f : β × τ → Prog G' RG' γ) (s u) : (p.serve h s >>= l).serve H u >>= f =
      p.serve (Law.nest h H) (s, u) >>= fun r => (l (r.1, r.2.1)).serve H r.2.2 >>= f := by
  rw [Law.serve_serve, serve_seq, LawfulMonad.bind_assoc, bind_map_left]

variable {g : (x : Q) → R x} {μ : PMF Y}
/-- Random tables on the points T. -/
abbrev drawn (μ : PMF Y) (p : Prog T (fun _ => Y) α) : PMF α := (Env.random fun _ => μ).law p
theorem drawn_eq {p p' : Prog T (fun _ => Y) α} (h : ∀ t, fixed t p = fixed t p') : drawn μ p = drawn μ p' :=
  mix_eq (Quantum.Lifting.tabled_random _ _) h
/-- Private oracles that are read from part of the tables. -/
theorem aside_drawn {ν : (z : Z) → PMF (V z)} {e : Z → T} (m : (z : Z) → Y → V z) (he : Injective e) (hm : ∀ z, μ.map (m z) = ν z)
    {p : Prog _ (Two R V) α} {p' : Prog T (fun _ => Y) α} (h : ∀ t, fixed (Math.join g fun z => m z (t (e z))) p = fixed t p') :
    fixed g (aside ν p) = drawn μ p' := by
  rw [fixed_aside, Env.law_random, ← lazy_renamed (ν' := fun _ => μ) (V' := fun _ => Y) he hm _ (fun _ => none) (fun _ => none) fun _ => rfl,
    ← Env.law_random]
  refine drawn_eq fun t => ?_
  rw [← h, ← fixed_fill, ← fixed_via t (fun z => m z <$> call (e z)) _ (fun z => by simp [PMF.pure_map]), renamed]
  exact congrArg _ (by simpa using congrArg (Prod.fst <$> ·) (serve_still (fun z => m z <$> call (R := fun _ => Y) (e z)) _ ()))
theorem thru_eq (f : (x : Q) → Prog G RG (R x)) (p : Prog Q R α) : Quantum.thru f p = p.via f := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
/-- The same for the tables of an ideal game. -/
theorem aside_aside_drawn {P En : Type} {ν : (z : Empty ⊕ En) → PMF (Two Nothing (fun _ => Y) z)} (hν : ∀ e, ν (.inr e) = μ)
    {p : Prog _ (Two (Two R fun _ : P => Y) (Two Nothing fun _ : En => Y)) α} {p' : Prog (P ⊕ En) (fun _ => Y) α}
    (h : ∀ t, fixed (Math.join (Math.join g fun z => t (.inl z)) (Math.join (fun _ => ()) fun e => t (.inr e))) p = fixed t p') :
    fixed g (aside (fun _ => μ) (aside ν p)) = drawn μ p' := by
  rw [(Prog.Same.of_alike (Quantum.aside_joint _ ν p)).fixed_eq, thru_eq]
  refine aside_drawn (e := fun | .inl z => .inl z | .inr (.inl z) => z.elim | .inr (.inr e) => .inr e)
    (fun | .inl _ => id | .inr (.inl z) => z.elim | .inr (.inr _) => id) ?_ ?_ fun t => ?_
  · rintro (a | a | a) (b | b | b) e <;> first | exact a.elim | exact b.elim | simp_all
  · rintro (a | a | a)
    exacts [PMF.map_id _, a.elim, (PMF.map_id _).trans (hν a).symm]
  · rw [← h]; exact fixed_via _ _ _ (by rintro ((a | a) | a | a) <;> rfl) p
/-- A game around a reduction with private oracles. -/
theorem run_aside {I J : Type} (c : Code I RG α J R β) (ν : (z : Z) → PMF (V z)) (p : I → Prog _ (Two RG V) α) (j : J) :
    c.run (fun i => aside ν (p i)) j = aside ν (left (c.first j) >>= fun y =>
      (p y.1).serve (Quantum.Borrow.past c.host) y.2 >>= fun r => left (c.last r.1 r.2)) := by
  simp only [Code.run, Quantum.Borrow.aside_serve, Quantum.Borrow.aside_then]
  conv_rhs => rw [aside, serve_seq, left, Quantum.Borrow.keeps_up, bind_map_left, _root_.map_bind]
  rfl
theorem aside_left (ν : (z : Z) → PMF (V z)) (p : Prog Q R α) (f : α → Prog _ (Two R V) β) :
    aside ν (left p >>= f) = p >>= fun a => aside ν (f a) := by
  rw [aside, serve_seq, left, Quantum.Borrow.keeps_up, bind_map_left, _root_.map_bind]; rfl
end Vrf.Qrom.Normal
