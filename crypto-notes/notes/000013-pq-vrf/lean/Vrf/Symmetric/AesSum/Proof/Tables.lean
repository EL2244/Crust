import Vrf.Core.Statement.Work
import Quantum.Puncture.Proof.Lift
import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawVia
import Common.Tools.OracleTable
import Common.Tools.Calls
/-! # From fixed tables to a drawn table beside a random oracle, and counts of calls -/
noncomputable section
namespace Vrf.Symmetric.AesSum
open Classical Common Vrf.Core Function
open scoped ENNReal
variable {Q Q' Z Ω α β σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-- The host of an environment beside random oracles. -/
def next (E : Env Q R) (ν : (z : Z) → PMF (V z)) : (x : Q ⊕ Z) → E.σ × Tab V → PMF (Two R V x × E.σ × Tab V)
  | .inl x, s => (E.answer x s.1).map fun r => (r.1, r.2, s.2)
  | .inr z, s => (ro ν z s.2).map fun r => (r.1, s.1, r.2)
theorem mean_beside (E : Env Q R) (ν : (z : Z) → PMF (V z)) (p : Prog (Q ⊕ Z) (Two R V) α) (φ : α → ℝ≥0∞) :
    mean ((Core.beside E (.random ν)).law p) φ =
      mean E.start fun e => mean (lawWith (next E ν) p (e, fun _ => none)) fun r => φ r.1 := by
  have e : (Core.beside E (.random ν)).answer = next E ν := by funext x s; cases x <;> rfl
  have e' : (Core.beside E (.random ν)).start = E.start.map (·, fun _ => none) :=
    congrArg E.start.bind (funext fun _ => PMF.pure_map _ _)
  rw [Env.mean_law, e, e']; exact mean_map _ _ _
theorem beside_aside (E : Env Q R) (ν : (z : Z) → PMF (V z)) (p : Prog (Q ⊕ Z) (Two R V) α) :
    (Core.beside E (.random ν)).law p = E.law (aside ν p) := by
  have one (e T) : lawWith E.answer (p.serve (keeps ν) T) e =
      (lawWith (next E ν) p (e, T)).map fun r => ((r.1, r.2.2), r.2.1) := by
    induction p generalizing e T with
    | ret a => simp only [lawWith, Prog.serve, PMF.pure_map]
    | draw p k ih => simp only [lawWith, Prog.serve, PMF.map_bind, ih]
    | ask x k ih =>
      rw [Prog.serve, lawWith_bind]
      cases x with
      | inl y =>
        simp only [keeps, lawWith_map, lawWith_call, lawWith, next, PMF.map_bind, PMF.bind_map]
        exact congrArg _ (funext fun r => ih _ _ _)
      | inr z =>
        cases h : T z with
        | some v =>
          simp only [keeps, h, lawWith, next, ro_some ν h, PMF.pure_map, PMF.pure_bind, Prog.pure_eq]; exact ih _ _ _
        | none =>
          simp only [keeps, h, lawWith_map, lawWith_sample, lawWith, next, ro_none ν h, PMF.map_bind, PMF.bind_map, PMF.map_comp]
          exact congrArg _ (funext fun r => ih _ _ _)
  refine ext_mean fun φ => ?_
  simp only [mean_beside, Env.mean_law E, aside, mean_lawWith_map, one, mean_map]

/-- The tables of both families. -/
def both (t : (x : Q) → R x) (g : (z : Z) → V z) : (x : Q ⊕ Z) → Two R V x | .inl x => t x | .inr z => g z
theorem law_tab (τ : PMF Ω) (tab : Ω → (x : Q) → R x) (g : (z : Z) → V z) (ω : Ω) (p : Prog (Q ⊕ Z) (Two R V) α) :
    lawWith (Quantum.Puncture.tab (table τ tab) g) p ω = (fixed (both (tab ω) g) p).map (·, ω) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, ω) a).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => cases x <;> exact (PMF.pure_bind _ _).trans (ih _)
/-- An inequality between means that holds on all fixed tables holds in the world. -/
theorem transfer (τ : PMF Ω) (tab : Ω → (x : Q) → R x) (ν : (z : Z) → PMF (V z)) {ι : Type} (s : Finset ι)
    (p₀ : Prog (Q ⊕ Z) (Two R V) α) (φ₀ : α → ℝ≥0∞) (γ : ι → Type) (p : ∀ i, Prog (Q ⊕ Z) (Two R V) (γ i))
    (φ : ∀ i, γ i → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ ω g, mean (fixed (both (tab ω) g) p₀) φ₀ ≤ ∑ i ∈ s, mean (fixed (both (tab ω) g) (p i)) (φ i) + c) :
    mean ((Core.beside (table τ tab) (.random ν)).law p₀) φ₀ ≤
      ∑ i ∈ s, mean ((Core.beside (table τ tab) (.random ν)).law (p i)) (φ i) + c := by
  have := Quantum.Puncture.lift (table τ tab) ν s ⟨p₀, φ₀⟩ (fun i => ⟨p i, φ i⟩) (fun _ => 1) 0 c fun g ω => by
    have e {δ : Type} (u : Prog (Q ⊕ Z) (Two R V) δ) (ψ : δ → ℝ≥0∞) :
        Quantum.Puncture.Term.at (table τ tab) ⟨u, ψ⟩ g ω = mean (fixed (both (tab ω) g) u) ψ := by
      exact (congrArg (mean · fun r : δ × Ω => ψ r.1) (law_tab τ tab g ω u)).trans (mean_map _ _ _)
    simpa only [e, add_zero, one_mul] using h ω g
  simpa only [Quantum.Puncture.Term.val, add_zero, one_mul, ← beside_aside, avg_eq_mean] using this
theorem transfer_one (τ : PMF Ω) (tab : Ω → (x : Q) → R x) (ν : (z : Z) → PMF (V z))
    (p₀ : Prog (Q ⊕ Z) (Two R V) α) (φ₀ : α → ℝ≥0∞) (p : Prog (Q ⊕ Z) (Two R V) β) (φ : β → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ ω g, mean (fixed (both (tab ω) g) p₀) φ₀ ≤ mean (fixed (both (tab ω) g) p) φ + c) :
    mean ((Core.beside (table τ tab) (.random ν)).law p₀) φ₀ ≤ mean ((Core.beside (table τ tab) (.random ν)).law p) φ + c := by
  simpa using transfer τ tab ν (Finset.univ : Finset Unit) p₀ φ₀ (fun _ => β) (fun _ => p) (fun _ => φ) c (by simpa using h)

theorem fixed_via {g : (x : Q') → R' x} {g' : (x : Q) → R x} {k : (x : Q) → Prog Q' R' (R x)}
    (h : ∀ x, fixed g (k x) = .pure (g' x)) (p : Prog Q R α) : fixed g (p.via k) = fixed g' p := by
  induction p with
  | ret a => rfl
  | draw p f ih => exact congrArg p.bind (funext ih)
  | ask x f ih => exact (Hop.fixed_bind g (k x) _).trans (by rw [h, PMF.pure_bind]; exact ih _)

/-! ## Counts -/
theorem calls_mono {o : Q → Bool} {p : Prog Q R α} {a b : ℕ} (h : Law.Calls o p a) (l : a ≤ b) : Law.Calls o p b := by
  induction p generalizing a b with
  | ret a => trivial
  | draw d k ih => exact fun x hx => ih x (h x hx) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (by omega)⟩
theorem calls_map {o : Q → Bool} {p : Prog Q R α} {a : ℕ} (h : Law.Calls o p a) (f : α → β) : Law.Calls o (f <$> p) a :=
  Hop.calls_add (m := 0) h fun _ => trivial
/-- A host that spends k₁ calls on a call of one kind and k₂ on a call of another. -/
theorem calls_serve {o₁ o₂ : Q → Bool} {c : Q' → Bool} {k₁ k₂ : ℕ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, Law.Calls c (h x s) (k₁ * (o₁ x).toNat + k₂ * (o₂ x).toNat)) {p : Prog Q R α} {m₁ m₂ : ℕ}
    (h₁ : Law.Calls o₁ p m₁) (h₂ : Law.Calls o₂ p m₂) (s : σ) : Law.Calls c (p.serve h s) (k₁ * m₁ + k₂ * m₂) := by
  induction p generalizing m₁ m₂ s with
  | ret a => trivial
  | draw d k ih => exact fun x hx => ih x (h₁ x hx) (h₂ x hx) s
  | ask x k ih =>
    refine Hop.calls_le (hh x s) (fun r => ih r.1 (h₁.2 _) (h₂.2 _) r.2) (le_of_eq ?_)
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h₁.1
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h₂.1
    simp only [Nat.add_sub_cancel_left]; ring
theorem calls_serve_one {o : Q → Bool} {c : Q' → Bool} {k : ℕ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, Law.Calls c (h x s) (k * (o x).toNat)) {p : Prog Q R α} {m : ℕ} (h₁ : Law.Calls o p m) (s : σ) :
    Law.Calls c (p.serve h s) (k * m) := by
  simpa using calls_serve (o₂ := o) (k₂ := 0) (by simpa using hh) h₁ h₁ s
theorem leaves_serve {P : α → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {p : Prog Q R α} (l : Leaves P p) (s : σ) :
    Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact l
  | draw d k ih => exact fun x => ih x (l x) s
  | ask x k ih =>
    show Leaves _ ((h x s).bind _)
    generalize h x s = u
    induction u with
    | ret a => exact ih _ (l _) _
    | draw d k ih' => exact ih'
    | ask x k ih' => exact ih'
theorem calls_bind_leaves {o : Q → Bool} {P : α → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ}
    (h : Law.Calls o p a) (l : Leaves P p) (hf : ∀ x, P x → Law.Calls o (f x) b) : Law.Calls o (p >>= f) (a + b) := by
  induction p generalizing a with
  | ret x => exact calls_mono (hf x l) (by omega)
  | draw d k ih => exact fun x hx => ih x (h x hx) (l x)
  | ask x k ih => exact ⟨h.1.trans (by omega), fun r => calls_mono (ih r (h.2 r) (l r)) (by have := h.1; omega)⟩
end Vrf.Symmetric.AesSum
