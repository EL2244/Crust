import Vrf.Core.Proof.Tables
/-! # Random oracles: points renamed, values written in, and one value from two cells -/
noncomputable section
namespace Vrf.Lazy
open Classical Common Function
attribute [local instance 2000] Classical.propDecidable
variable {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)}

theorem lazy_some {z : Z} {T : Tab V} {v} (h : T z = some v) (k : V z → Prog Z V α) : lazy ν (.ask z k) T = lazy ν (k v) T := by
  simp only [lazy, h]
theorem lazy_none {z : Z} {T : Tab V} (h : T z = none) (k : V z → Prog Z V α) :
    lazy ν (.ask z k) T = (ν z).bind fun v => lazy ν (k v) (update T z (some v)) := by simp only [lazy, h]
/-- Each point reads its own point below, through a map that gives its law. -/
theorem relabel (ι : Z → Z') (hι : Injective ι) (g : ∀ z, V' (ι z) → V z) (hν : ∀ z, (ν' (ι z)).map (g z) = ν z)
    {h : (z : Z) → Prog Z' V' (V z)} (hh : ∀ z, h z = .ask (ι z) fun v => .ret (g z v)) (p : Prog Z V α) (T : Tab V') :
    lazy ν' (p.via h) T = lazy ν p fun z => (T (ι z)).map (g z) := by
  induction p generalizing T with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext fun b => ih b T)
  | ask z k ih =>
    show lazy ν' ((h z).bind _) T = _
    rw [hh]; show lazy ν' (.ask (ι z) fun v => (k (g z v)).via h) T = _
    cases e : T (ι z) with
    | some v => rw [lazy_some e, ih, lazy_some (v := g z v) (by simp [e])]
    | none =>
      rw [lazy_none e, lazy_none (by simp [e]), ← hν, PMF.bind_map]
      refine congrArg _ (funext fun v => (ih ..).trans (congrArg _ (funext fun z' => ?_)))
      by_cases c : z' = z
      · subst c; simp
      · rw [update_of_ne (hι.ne c), update_of_ne c]
theorem law_relabel (ι : Z → Z') (hι : Injective ι) (g : ∀ z, V' (ι z) → V z) (hν : ∀ z, (ν' (ι z)).map (g z) = ν z)
    {h : (z : Z) → Prog Z' V' (V z)} (hh : ∀ z, h z = .ask (ι z) fun v => .ret (g z v)) (p : Prog Z V α) :
    (Env.random ν').law (p.via h) = (Env.random ν).law p := by
  rw [Env.law_random, Env.law_random, relabel ι hι g hν hh]; rfl
/-- The oracle with the table `T₀` written in. -/
def fill (T₀ : Tab V) (z : Z) : Prog Z V (V z) := (T₀ z).elim (call z) pure
theorem lazy_fill (T₀ : Tab V) (p : Prog Z V α) (T : Tab V) :
    lazy ν (p.via (fill T₀)) T = lazy ν p fun z => (T₀ z).or (T z) := by
  induction p generalizing T with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext fun b => ih b T)
  | ask z k ih =>
    show lazy ν ((fill T₀ z).bind _) T = _
    unfold fill
    cases e₀ : T₀ z with
    | some v => rw [lazy_some (v := v) (by simp [e₀])]; exact ih v T
    | none =>
      show lazy ν (.ask z fun v => (k v).via (fill T₀)) T = _
      cases e : T z with
      | some v => rw [lazy_some e, ih, lazy_some (v := v) (by simp [e, e₀])]
      | none =>
        rw [lazy_none e, lazy_none (by simp [e, e₀])]
        refine congrArg _ (funext fun v => (ih ..).trans (congrArg _ (funext fun z' => ?_)))
        by_cases c : z' = z
        · subst c; simp [e₀]
        · rw [update_of_ne c, update_of_ne c]
theorem lazy_filled (T₀ : Tab V) (p : Prog Z V α) : lazy ν p T₀ = (Env.random ν).law (p.via (fill T₀)) := by
  rw [Env.law_random, lazy_fill]; simp
/-- Hosts with one law at a table give one law. -/
theorem fixed_via_congr (g : (z : Z) → V z) {h h' : (x : Z') → Prog Z V (V' x)} (e : ∀ x, fixed g (h x) = fixed g (h' x))
    (p : Prog Z' V' α) : fixed g (p.via h) = fixed g (p.via h') := by
  have seq {β γ : Type} (q : Prog Z V β) (f : β → Prog Z V γ) : fixed g (q.bind f) = (fixed g q).bind fun a => fixed g (f a) := by
    induction q with
    | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
    | draw d k ih => simp only [Prog.bind, fixed, PMF.bind_bind, ih]
    | ask z k ih => exact ih _
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext ih)
  | ask x k ih => simp only [Prog.via, seq, e, ih]

/-! ## One cell from two, given a third -/
section Pair
variable {X A B W : Type} (key : X → Z) (ρA : PMF A) (ρB : PMF B) (ρW : PMF W) (f : (x : X) → V (key x) → A → B → W)
abbrev Cells (A B : Type) : X ⊕ X → Type := Two (fun _ => A) fun _ => B
/-- The cell of `x` is computed from the answer at `key x` and two private cells. -/
def fromPair : (c : X ⊕ Z) → Prog ((X ⊕ X) ⊕ Z) (Two (Cells A B) V) (Two (fun _ => W) V c)
  | .inl x => .ask (.inr (key x)) fun h => .ask (.inl (.inl x)) fun a => .ask (.inl (.inr x)) fun b => .ret (f x h a b)
  | .inr z => .ask (.inr z) .ret
/-- The same read, of one cell. -/
def fromOne : (c : X ⊕ Z) → Prog (X ⊕ Z) (Two (fun _ => W) V) (Two (fun _ => W) V c)
  | .inl x => .ask (.inr (key x)) fun _ => .ask (.inl x) .ret
  | .inr z => .ask (.inr z) .ret
variable (ν)
def lawOne : (c : X ⊕ Z) → PMF (Two (fun _ => W) V c) | .inl _ => ρW | .inr z => ν z
def lawPair : (c : (X ⊕ X) ⊕ Z) → PMF (Two (Cells A B) V c) | .inl (.inl _) => ρA | .inl (.inr _) => ρB | .inr z => ν z
def Tied (T : Tab (Two (fun _ : X => W) V)) (U : Tab (Two (Cells (X := X) A B) V)) : Prop :=
  (∀ z, T (.inr z) = U (.inr z)) ∧ ∀ x, (T (.inl x) = none ∧ U (.inl (.inl x)) = none ∧ U (.inl (.inr x)) = none) ∨
    ∃ h a b, U (.inr (key x)) = some h ∧ U (.inl (.inl x)) = some a ∧ U (.inl (.inr x)) = some b ∧ T (.inl x) = some (f x h a b)
variable {ν key f}
theorem Tied.side {T U} (t : Tied key f T U) {z : Z} (e : U (.inr z) = none) (v : V z) :
    Tied key f (update T (.inr z) (some v)) (update U (.inr z) (some v)) := by
  refine ⟨fun z' => ?_, fun x => ?_⟩
  · by_cases c : z' = z
    · subst c; simp
    · rw [update_of_ne (by simpa), update_of_ne (by simpa), t.1]
  · simp only [ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]
    refine (t.2 x).imp id fun ⟨h, a, b, h1, r⟩ => ⟨h, a, b, ?_, r⟩
    rw [update_of_ne (fun c => by rw [← c] at e; simp [h1] at e), h1]
theorem pair (hf : ∀ x h, (ρA.bind fun a => ρB.map (f x h a)) = ρW) (p : Prog (X ⊕ Z) (Two (fun _ => W) V) α) :
    ∀ T U, Tied key f T U → lazy (lawOne ν ρW) (p.via (fromOne key)) T = lazy (lawPair ν ρA ρB) (p.via (fromPair key f)) U := by
  induction p with
  | ret a => exact fun _ _ _ => rfl
  | draw d k ih => exact fun T U t => congrArg d.bind (funext fun b => ih b T U t)
  | ask c k ih =>
    have side {T U} (t : Tied key f T U) (z : Z) {k₁ k₂} (h : ∀ v T U, Tied key f T U → U (.inr z) = some v →
        lazy (lawOne ν ρW) (k₁ v) T = lazy (lawPair ν ρA ρB) (k₂ v) U) :
        lazy (α := α) (lawOne ν ρW) (.ask (.inr z) k₁) T = lazy (lawPair ν ρA ρB) (.ask (.inr z) k₂) U := by
      cases e : U (.inr z) with
      | some v => rw [lazy_some e, lazy_some ((t.1 z).trans e)]; exact h v T U t e
      | none =>
        rw [lazy_none e, lazy_none ((t.1 z).trans e)]
        exact congrArg _ (funext fun v => h v _ _ (t.side e v) (update_self ..))
    intro T U t
    cases c with
    | inr z => exact side t z fun v T U t _ => ih v T U t
    | inl x =>
      refine side t (key x) fun h T U t e => ?_
      show lazy _ (.ask (.inl x) fun w => (k w).via _) T =
        lazy _ (.ask (.inl (.inl x)) fun a => .ask (.inl (.inr x)) fun b => (k (f x h a b)).via _) U
      rcases t.2 x with ⟨e1, e2, e3⟩ | ⟨h', a, b, e0, e2, e3, e1⟩
      · rw [lazy_none e1, lazy_none e2]
        show ρW.bind _ = ρA.bind _
        conv_lhs => enter [1]; rw [← hf x h]
        rw [PMF.bind_bind]
        refine congrArg _ (funext fun a => ?_)
        rw [lazy_none (by rw [update_of_ne (by simp), e3]), PMF.bind_map]
        refine congrArg _ (funext fun b => ih _ _ _ ⟨fun z => by simp [t.1], fun x' => ?_⟩)
        by_cases c : x' = x
        · subst c; exact .inr ⟨h, a, b, by simp [e], by simp, by simp, by simp⟩
        · simpa [update_of_ne, c] using t.2 x'
      · obtain rfl : h' = h := by simpa [e0] using e
        rw [lazy_some e1, lazy_some e2, lazy_some e3]; exact ih _ T U t
/-- If the two cells give the law of the one for each answer at the key, the programs have one chance. -/
theorem pr_pair (hf : ∀ x h, (ρA.bind fun a => ρB.map (f x h a)) = ρW) (p : Prog (X ⊕ Z) (Two (fun _ => W) V) Prop) :
    (Env.random (lawOne ν ρW)).Pr p = (Env.random (lawPair ν ρA ρB)).Pr (p.via (fromPair key f)) := by
  rw [Core.Proof.pr_eq (Core.Proof.whole_tabled (Core.Proof.whole_random _) _) (p' := p.via (fromOne key)) fun g => by
    rw [fixed_via_congr g (h' := call) (fun c => by cases c <;> rfl), via_self]]
  simp only [Env.Pr, Env.law_random]
  rw [pair ρA ρB ρW hf p (fun _ => none) (fun _ => none) ⟨fun _ => rfl, fun _ => .inl ⟨rfl, rfl, rfl⟩⟩]
end Pair
end Vrf.Lazy
