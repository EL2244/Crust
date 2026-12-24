import Common.Tools.Same
import Common.Tools.Calls
/-! # An environment folded into a program

The calls that an environment answers become draws of the program, which keeps the environment's state. -/
noncomputable section
namespace Vrf.Absorb
open Classical Common
open scoped ENNReal
variable {Q Z α τ : Type} {R : Q → Type} {V : Z → Type}

def host (E : Env Z V) : (c : Q ⊕ Z) → E.σ → Prog Q R (Two R V c × E.σ)
  | .inl x, s => (·, s) <$> call x
  | .inr z, s => sample (E.answer z s)
/-- The program with the environment inside. -/
def absorb (E : Env Z V) (A : Prog (Q ⊕ Z) (Two R V) α) : Prog Q R α := do
  let s ← sample E.start
  Prod.fst <$> A.serve (host E) s
/-- The host that answers the first family by `g` and passes the second on. -/
def outer (g : (x : Q) → τ → PMF (R x × τ)) : (c : Q ⊕ Z) → τ → Prog Z V (Two R V c × τ)
  | .inl x, t => sample (g x t)
  | .inr z, t => (·, t) <$> call z

theorem calls (E : Env Z V) {A : Prog (Q ⊕ Z) (Two R V) α} {o : Q ⊕ Z → Bool} {o' : Q → Bool} {n : ℕ}
    (ho : ∀ x, o' x = o (.inl x)) (h : A.Calls o n) : (absorb E A).Calls o' n := fun s => by
  refine Prog.Calls.map (one_mul n ▸ Prog.Calls.serve (k := 1) (fun c s => ?_) h s)
  cases c with
  | inl x => exact .map (by simpa [ho] using Prog.Calls.call (o := o') x)
  | inr z => exact .sample _ _

theorem mean_serve (E : Env Z V) (g : (x : Q) → τ → PMF (R x × τ)) (A : Prog (Q ⊕ Z) (Two R V) α) (s : E.σ) (t : τ)
    (φ : α → ℝ≥0∞) : mean (lawWith E.answer (A.serve (outer g) t) s) (fun r => φ r.1.1) =
      mean (lawWith g (A.serve (host E) s) t) fun r => φ r.1.1 := by
  induction A generalizing s t with
  | ret a => simp [Prog.serve, lawWith]
  | draw d k ih => simp only [Prog.serve, lawWith, mean_bind, ih]
  | ask c k ih =>
    cases c with
    | inl x => exact (mean_bind _ _ _).trans ((congrArg _ (funext fun r : R x × τ => ih r.1 s r.2)).trans (mean_bind _ _ _).symm)
    | inr z => exact (mean_bind _ _ _).trans ((congrArg _ (funext fun r : V z × E.σ => ih r.1 r.2 t)).trans (mean_bind _ _ _).symm)

/-- A game that answers the first family of calls and leaves the second to the environment. -/
theorem law (E : Env Z V) (g : (x : Q) → τ → PMF (R x × τ)) (A : Prog (Q ⊕ Z) (Two R V) α) (t : τ) :
    E.law (Prod.fst <$> A.serve (outer g) t) = (lawWith g (absorb E A) t).map Prod.fst :=
  ext_mean fun φ => by
    simp only [Env.mean_law, mean_lawWith_map, mean_map, absorb, mean_lawWith_sample_seq, mean_serve]

/-- The same for fixed functions. -/
theorem law_via (E : Env Z V) (g : (x : Q) → R x) (A : Prog (Q ⊕ Z) (Two R V) α)
    (k : (c : Q ⊕ Z) → Prog Z V (Two R V c)) (h₁ : ∀ x, k (.inl x) = pure (g x)) (h₂ : ∀ z, k (.inr z) = call z) :
    E.law (A.via k) = fixed g (absorb E A) := by
  rw [fixed_eq_lawWith]
  refine Eq.trans ?_ (law E (fun x (_ : Unit) => .pure (g x, ())) A ())
  have e : (A.serve (fun c (s : Unit) => (·, s) <$> k c) ()).Same (A.serve (outer fun x _ => .pure (g x, ())) ()) :=
    .serve_host A (fun c s => by
      cases c with
      | inl x => rw [h₁]; exact (Prog.Same.sample_pure (g x, ()) pure).symm
      | inr z => rw [h₂]; rfl) ()
  rw [← (e.map Prod.fst).env_law, serve_still, Functor.map_map]
  exact congrArg _ (id_map' _).symm
end Vrf.Absorb
