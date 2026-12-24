import Vrf.Nizk.Proof.DigestsBad
/-! # Two-step hashes: the inner hash drawn whole, and two general couplings -/
noncomputable section
namespace Vrf.Nizk
open Classical Common Function
open scoped ENNReal
variable {G S W Z P α σ τ σ' τ' : Type} {RG : G → Type} {V : Z → Type}
section General
variable {Q Q₁ Q₂ : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type}
/-- Two hosts, each on its own environment, give equal answers until the second is in a bad state. -/
theorem coupled_serve {k : (x : Q) → σ → Prog Q₁ R₁ (R x × σ)} {k' : (x : Q) → σ' → Prog Q₂ R₂ (R x × σ')}
    {h : (x : Q₁) → τ → PMF (R₁ x × τ)} {h' : (x : Q₂) → τ' → PMF (R₂ x × τ')} {Inv : σ → τ → σ' → τ' → Prop} {Bad : σ' → Prop}
    {o : Q → Bool} (stay : ∀ x s, Bad s → Leaves (fun r => Bad r.2) (k' x s))
    (step : ∀ x s t s' t', o x = false → Inv s t s' t' → Coupled (fun r r' => Bad r'.1.2 ∨ r.1.1 = r'.1.1 ∧ Inv r.1.2 r.2 r'.1.2 r'.2)
      1 0 (lawWith h (k x s) t) (lawWith h' (k' x s') t')) {p : Prog Q R α} (ho : Law.Calls o p 0) {s t s' t'} (hs : Inv s t s' t') :
    Coupled (fun r r' => Bad r'.1.2 ∨ r.1.1 = r'.1.1) 1 0 (lawWith h (p.serve k s) t) (lawWith h' (p.serve k' s') t') := by
  induction p generalizing s t s' t' with
  | ret a => exact Coupled.pure (.inr rfl)
  | draw l f ih =>
    intro F F' h1 e
    simp only [Prog.serve, lawWith, mean_bind, one_mul, add_zero]
    exact mean_mono l fun b hb => by simpa using ih b (ho b hb) hs F F' h1 e
  | ask x f ih =>
    have o0 : o x = false := by have := ho.1; cases e : o x <;> simp_all
    have := (step x s t s' t' o0 hs).bind (Rel₂ := fun r r' => Bad r'.1.2 ∨ r.1.1 = r'.1.1) (k₂ := 1) (ε₂ := 0)
      (f := fun r => lawWith h ((f r.1.1).serve k r.1.2) r.2) (f' := fun r => lawWith h' ((f r.1.1).serve k' r.1.2) r.2) fun r r' e => by
        rcases e with b | ⟨e, i⟩
        · exact Coupled.of_forall _ fun y hy _ => .inl (lawWith_leaves (leaves_serve (fun x s b => stay x s b) _ b) _ y hy)
        · have := ih r.1.1 (by simpa using ho.2 _) i
          rwa [e] at this ⊢
    rw [one_mul, add_zero] at this
    show Coupled _ _ _ (lawWith h (_ >>= _) t) (lawWith h' (_ >>= _) t')
    rwa [lawWith_seq, lawWith_seq]
/-- Two random oracles at points that are both new or hold matching values. -/
theorem ro_coupled {ν₁ : (x : Q₁) → PMF (R₁ x)} {ν₂ : (x : Q₂) → PMF (R₂ x)} {y z} (m : R₂ z → R₁ y) (hm : (ν₂ z).map m = ν₁ y)
    {T₁ : Tab R₁} {T₂ : Tab R₂} (e : T₁ y = (T₂ z).map m) :
    Coupled (fun r r' => ∃ v, r = (m v, update T₁ y (some (m v))) ∧ r' = (v, update T₂ z (some v))) 1 0 (ro ν₁ y T₁) (ro ν₂ z T₂) := by
  cases h : T₂ z with
  | none =>
    rw [h] at e
    rw [ro_none _ (show T₁ y = none from e), ro_none _ h, ← hm, PMF.map_comp]
    exact coupled_maps _ fun v _ => ⟨v, rfl, rfl⟩
  | some v =>
    rw [h] at e
    rw [ro_some _ (show T₁ y = some (m v) from e), ro_some _ h]
    exact Coupled.pure ⟨v, congrArg _ ((congrArg _ e.symm).trans (update_eq_self ..)).symm, by rw [← h, update_eq_self]⟩
end General

namespace Digests
variable {δ : Digests V}
/-- The inner hash read from a table. -/
def fix (H : δ.A → δ.D) : (c : G ⊕ δ.Pt) → World RG δ.Ans (Two RG δ.Ans c)
  | .inr (.inner a) => pure (H a) | c => call c
variable [Fintype δ.A] (E : Env G RG) (ν : (z : Z) → PMF (V z))
theorem eager_from (p : World RG δ.Ans α) (φ : α → ℝ≥0∞) (e : E.σ) (T T' : Tab δ.Ans) (hT : ∀ y, (∀ a, y ≠ .inner a) → T y = T' y) :
    mean (lawWith (romAns E (δ.law ν)) p (e, T)) (fun r => φ r.1) = mean (unif (δ.A → δ.D)) fun H =>
      mean (lawWith (romAns E (δ.law ν)) (p.via (fix fun a => (T (.inner a)).getD (H a))) (e, T')) fun r => φ r.1 := by
  induction p generalizing e T T' with
  | ret a => simp [Prog.via, lawWith]
  | draw d k ih =>
    simp only [Prog.via, lawWith, mean_bind]
    rw [mean_comm]
    exact congrArg _ (funext fun b => ih b e T T' hT)
  | ask c k ih =>
    have pass : ∀ y, (∀ a, y ≠ .inner a) → ∀ k : δ.Ans y → World RG δ.Ans α, (∀ v e T T', (∀ y, (∀ a, y ≠ .inner a) → T y = T' y) →
        mean (lawWith (romAns E (δ.law ν)) (k v) (e, T)) (fun r => φ r.1) = mean (unif (δ.A → δ.D)) fun H =>
        mean (lawWith (romAns E (δ.law ν)) ((k v).via (fix fun a => (T (.inner a)).getD (H a))) (e, T')) fun r => φ r.1) →
        mean (lawWith (romAns E (δ.law ν)) (.ask (.inr y) k) (e, T)) (fun r => φ r.1) = mean (unif (δ.A → δ.D)) fun H =>
        mean (lawWith (romAns E (δ.law ν)) (.ask (.inr y) fun v => (k v).via (fix fun a => (T (.inner a)).getD (H a))) (e, T'))
          fun r => φ r.1 := fun y hy k ih => by
      simp only [lawWith, mean_bind, romAns_inr, mean_map]
      rw [mean_comm]
      cases h : T y with
      | some v => rw [ro_some _ h, ro_some _ ((hT y hy).symm.trans h)]; simpa using ih v e T T' hT
      | none =>
        rw [ro_none _ h, ro_none _ ((hT y hy).symm.trans h), mean_map, mean_map]
        refine congrArg _ (funext fun v => (ih v e _ (update T' y (some v)) fun x hx => ?_).trans ?_)
        · by_cases i : x = y
          · subst i; simp
          · simp [update_of_ne i, hT x hx]
        · simp only [update_of_ne (hy _).symm]
    rcases c with g | (a | ⟨b, d⟩ | y)
    · simp only [Prog.via, fix, ← bind_eq, lawWith_call_seq, lawWith, mean_bind, romAns_inl, mean_map]
      rw [mean_comm]
      exact congrArg _ (funext fun r => ih r.1 r.2 T T' hT)
    · simp only [Prog.via, fix, ← bind_eq, pure_bind, lawWith, mean_bind, romAns_inr, mean_map]
      cases h : T (.inner a) with
      | some v => rw [ro_some _ h]; simpa using ih v e T T' hT
      | none =>
        rw [ro_none _ h, mean_map, TableClash.unif_update a]
        refine congrArg _ (funext fun v => (ih v e _ T' fun x hx => (update_of_ne (hx a) ..).trans (hT x hx)).trans ?_)
        have : ∀ H : δ.A → δ.D, (fun x => (update T (.inner a) (some v) (.inner x)).getD (H x)) =
            fun x => (T (.inner x)).getD (update H a v x) := fun H => funext fun x => by
          by_cases i : x = a
          · subst i; simp [h]
          · rw [update_of_ne i, update_of_ne fun e => i (Pt.inner.inj e)]
        simp only [this, Option.getD_none, update_self]
    · exact pass (.outer b d) (fun _ => nofun) k ih
    · exact pass (.rest y) (fun _ => nofun) k ih
theorem eager (p : World RG δ.Ans Prop) :
    (rom E (δ.law ν)).law p True = mean (unif (δ.A → δ.D)) fun H => (rom E (δ.law ν)).law (p.via (fix H)) True := by
  simp only [rom_law_true]
  rw [mean_comm]
  exact congrArg _ (funext fun e => eager_from E ν p ind e _ _ fun _ _ => rfl)
end Digests
end Vrf.Nizk
