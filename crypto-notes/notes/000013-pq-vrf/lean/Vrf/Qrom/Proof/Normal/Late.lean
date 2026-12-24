import Vrf.Qrom.Proof.Normal.Chosen
/-! # Part (f) -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Vrf.Core Function Vrf.Math
open Quantum (Still Mixture Tabled Code Attacker)
open Common hiding right map_bind
open scoped ENNReal
variable {Q Z Y N α β : Type} {R : Q → Type} {V : Z → Type} {m : ℕ}

theorem lazy_each (μ : PMF Y) {P : Type} (o : Fin m → Option P) (inj : ∀ i i' z, o i = some z → o i' = some z → i = i')
    (T : Tab fun _ : P => Y) (hT : ∀ i z, o i = some z → T z = none) :
    lazy (fun _ => μ) (each m fun i => (o i).elim (sample μ) (call (R := fun _ : P => Y))) T = each m fun _ => μ := by
  induction m generalizing T with
  | zero => rfl
  | succ m ih =>
    have ih' (T) (h) := ih (fun i => o i.succ) (fun i i' z a b => Fin.succ_injective _ (inj _ _ z a b)) T h
    rw [each_succ, each_succ]
    cases e : o 0 with
    | none => exact congrArg μ.bind (funext fun y => (lazy_map ..).trans (by rw [ih' T fun i => hT _]; rfl))
    | some z =>
      refine (lazy_ask_none _ (hT 0 z e)).trans (congrArg μ.bind (funext fun y => (lazy_map ..).trans ?_))
      rw [ih' (update T z (some y)) fun i w h => (update_of_ne (fun u : w = z => (Fin.succ_ne_zero i) (inj _ _ w h (u ▸ e))) _ _).trans (hT _ w h)]; rfl
theorem mean_anyOf (g : (z : Z) → V z) (c : Fin m → Option α) (f : α → Prog Z V Prop) (P : Prop) :
    mean (fixed g (anyOf ((List.finRange m).filterMap c) f)) (fun u => ind (P ∨ u)) =
      mean (each m fun i => (c i).elim (.pure False) fun a => fixed g (f a)) fun u => ind (P ∨ ∃ i, u i) := by
  induction m generalizing P with
  | zero => simp [anyOf, each_zero]
  | succ m ih =>
    rw [List.finRange_succ, List.filterMap_cons, List.filterMap_map, each_succ]
    have ih := fun P => ih (c ∘ Fin.succ) P
    cases c 0 <;> simp only [anyOf, List.foldr_cons, Option.elim, fixed_seq, fixed_pure, mean_bind', mean_bind, mean_pure, mean_pure',
      Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ, ← or_assoc, comp_apply] at ih ⊢ <;> simp only [ih, or_false]
theorem each_map_law (p : Fin m → PMF α) (f : Fin m → α → β) :
    (each m fun i => (p i).map (f i)) = (each m p).map fun v i => f i (v i) := by
  induction m with
  | zero => rw [each_zero, each_zero]; exact (congrArg PMF.pure (Subsingleton.elim ..)).trans (PMF.pure_map ..).symm
  | succ m ih =>
    refine ext_mean fun φ => ?_
    simp only [each_succ, ih (fun i => p i.succ) fun i => f i.succ, mean_bind', mean_map, mean_pure']
    congr! 5 with a v; funext i; cases i using Fin.cases <;> rfl

variable {S : Verifier Q R}
/-- The host that notes the first message, and answers each with x₀. -/
def noting {G : Type} {RG : G → Type} (f : (x : Q) → Prog G RG (R x)) (x₀ : Fin m → S.In) :
    (c : Q ⊕ (Fin m → S.PK) × N) → Option ((Fin m → S.PK) × N) → Prog G RG (S.Fixes m N c × Option ((Fin m → S.PK) × N))
  | .inl x, s => (·, s) <$> f x
  | .inr k, s => pure (x₀, some (s.getD k))
def drawing (χ : PMF (Fin m → S.In)) : (c : Q ⊕ (Fin m → S.PK) × N) → Option (S.Fixed m N) →
    Prog Q R (S.Fixes m N c × Option (S.Fixed m N))
  | .inl x, s => (·, s) <$> call x
  | .inr k, s => s.elim ((fun x => (x, some (k, x))) <$> sample χ) fun f => pure (f.2, s)
theorem late_run (χ : PMF (Fin m → S.In)) (l) (A : S.Owner m N) : (S.late χ l).run A () = (A ()).serve (drawing χ) none >>= fun r =>
    r.2.elim (pure False) fun f => if Injective fun i => (f.1.1 i, f.2 i) then l f r.1 else pure False :=
  congrArg (fun h => (A ()).serve h none >>= _) (show (S.late χ l).host = drawing χ from funext fun | .inl _ => rfl | .inr _ => rfl)
theorem fixed_stays {σ : Type} {h : (x : Z) → σ → Prog Q R (V x × σ)} {s : σ} (e : ∀ x, Leaves (·.2 = s) (h x s)) (g)
    (p : Prog Z V α) (φ : σ → ℝ≥0∞) : mean (fixed g (p.serve h s)) (fun r => φ r.2) = φ s :=
  (mean_congr _ fun r hr => congrArg φ (fixed_leaves g (Hop.leaves_serve _ (Inv := (· = s)) (fun x _ u => u ▸ e x) p s rfl) r hr)).trans
    (mean_const ..)
/-- What follows the first message does not change the keys, the note or the inputs. -/
theorem late_eq (χ : PMF (Fin m → S.In)) (x₀) (g) (p : Prog _ (S.Fixes m N) α) (φ : Option (S.Fixed m N) → ℝ≥0∞) :
    mean (fixed g (p.serve (drawing χ) none)) (fun r => φ r.2) =
      mean (fixed g (p.serve (noting call x₀) none)) fun r => mean χ fun xs => φ (r.2.map (·, xs)) := by
  induction p using Prog.induction_do with
  | hp a => simp only [serve_pure, fixed_pure, mean_pure, Option.map_none, mean_const]
  | hs _ d k ih => simp only [serve_seq, serve_sample, bind_map_left, fixed_seq, mean_bind, ih]
  | hc x k ih =>
    rcases x with x | k₀
    · simp only [serve_seq, serve_call, noting, drawing, bind_map_left, fixed_seq, mean_bind, ih]
    · simp only [serve_seq, serve_call, noting, pure_bind, Option.getD_none]
      rw [fixed_stays (s := some k₀) (fun | .inl _ => fun _ => rfl | .inr _ => rfl) g _ fun s => mean χ fun xs => φ (s.map (·, xs))]
      change mean (fixed g (sample χ >>= fun xs => (k xs).serve (drawing χ) (some (k₀, xs)))) _ = _
      rw [fixed_seq, fixed_sample, mean_bind]
      exact mean_congr _ fun xs _ => fixed_stays (fun | .inl _ => fun _ => rfl | .inr _ => rfl) g _ φ
/-- The last step after the keys k and the inputs xs. -/
def ending (l : S.Fixed m N → Prog Z V Prop) (k : Option ((Fin m → S.PK) × N)) (xs : Fin m → S.In) : Prog Z V Prop :=
  k.elim (pure False) fun k => if Injective fun i => (k.1 i, xs i) then l (k, xs) else pure False
theorem late_pr {E : Env Q R} (hE : Tabled E all) (χ : PMF (Fin m → S.In)) (x₀) (l : S.Fixed m N → Prog Q R Prop) (A : S.Owner m N) :
    E.Pr ((S.late χ fun f _ => l f).run A ()) =
      E.Pr (sample χ >>= fun xs => (A ()).serve (noting call x₀) none >>= fun r => ending l r.2 xs) := by
  refine congrArg (fun p : PMF Prop => (p True).toReal) (mix_eq hE fun g => ext_mean fun φ => ?_)
  simp only [late_run, fixed_seq, fixed_sample, mean_bind]
  rw [mean_comm]
  refine (late_eq χ x₀ g (A ()) fun s => mean (fixed g (s.elim (pure False) fun f =>
    if Injective fun i => (f.1.1 i, f.2 i) then l f else pure False)) φ).trans ?_
  congr! 3 with r xs; cases r.2 <;> rfl
end Vrf.Qrom.Normal
