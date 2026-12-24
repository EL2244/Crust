import Quantum.Proof.BuiltSame
import Quantum.Puncture.Proof.Top
import Common.Tools.StatDistBind
/-! # Private oracles: maps of cells, pairs of cells, fixed tables -/
noncomputable section
namespace Vrf.Qrom.Rerand
open Classical Common Quantum Function MeasureTheory
open scoped ENNReal
variable {Q Q' G X Z P P' P₁ P₂ α β σ : Type} {R : Q → Type} {R' : Q' → Type} {RG : G → Type} {V : Z → Type}

theorem upd_ne {_ : DecidableEq Z} {W : Z → Type} {a b : Z} (h : a ≠ b) (v : W b) (f : (z : Z) → W z) : update f b v a = f a :=
  update_of_ne h v f
theorem alike_of_eq {p p' : Prog Q R α} (e : p = p') : Alike p p' := e ▸ .refl p
theorem via_serve (h : (x : G) → Prog Q' R' (RG x)) (k : (x : Q') → σ → Prog Q R (R' x × σ)) (p : Prog G RG α) (s : σ) :
    (p.via h).serve k s = p.serve (fun x s => (h x).serve k s) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q f ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x f ih => rw [Prog.via, Law.serve_bind, Prog.serve]; exact congrArg _ (funext fun r => ih r.1 r.2)
theorem pr_same (E : Env Q R) {p p' : Prog Q R Prop} (u : Same p p') : E.Pr p = E.Pr p' := by
  simp only [Env.Pr, Env.law, u _ E.answer]
/-- Programs on the calls below and one cell for each point. -/
abbrev On (R : Q → Type) (X P : Type) := Prog (Q ⊕ X) (Two R fun _ : X => P)
/-- Programs on the calls below and two cells for each point. -/
abbrev Cells (X P₁ P₂ : Type) : X ⊕ X → Type := Two (fun _ => P₁) fun _ => P₂
abbrev OnTwo (R : Q → Type) (X P₁ P₂ : Type) := Prog (Q ⊕ X ⊕ X) (Two R (Cells X P₁ P₂))
def laws (ν₁ : X → PMF P₁) (ν₂ : X → PMF P₂) : (z : X ⊕ X) → PMF (Cells X P₁ P₂ z) | .inl x => ν₁ x | .inr x => ν₂ x
def mapped (m : X → P → P') : (c : Q ⊕ X) → On R X P (Two R (fun _ => P') c)
  | .inl y => .ask (.inl y) .ret
  | .inr x => .ask (.inr x) fun u => .ret (m x u)
def both (m : X → P₁ → P₂ → P) : (c : Q ⊕ X) → OnTwo R X P₁ P₂ (Two R (fun _ => P) c)
  | .inl y => .ask (.inl y) .ret
  | .inr x => .ask (.inr (.inl x)) fun a => .ask (.inr (.inr x)) fun b => .ret (m x a b)
theorem same_mapped (ν : X → PMF P) (m : X → P → P') (p : On R X P' α) :
    Same (aside ν (p.via (mapped m))) (aside (fun x => (ν x).map (m x)) p) := by
  rw [aside, via_serve]
  refine same_aside (fun T x => (T x).map (m x)) (fun c T => ?_) rfl p
  rcases c with y | x
  · exact .refl _
  · cases e : T x with
    | some u => simp only [mapped, Prog.serve, keeps, e, Option.map_some]; exact .refl _
    | none =>
      simp only [mapped, Prog.serve, keeps, e, Option.map_none]
      refine same_of_alike (.map (ν x) (m x) fun u _ => ?_)
      have : (fun z => (update T x (some u) z).map (m z)) = update (fun z => (T z).map (m z)) x (some (m x u)) := by
        funext z; by_cases h : z = x
        · subst h; simp
        · simp [update_of_ne h]
      exact alike_of_eq (congrArg (fun T => Prog.ret (m x u, T)) this)
theorem same_both (ν₁ : X → PMF P₁) (ν₂ : X → PMF P₂) (m : X → P₁ → P₂ → P) (p : On R X P α) :
    Same (aside (laws ν₁ ν₂) (p.via (both m))) (aside (fun x => (ν₁ x).bind fun a => (ν₂ x).map (m x a)) p) := by
  let ν (x : X) : PMF (P₁ × P₂) := (ν₁ x).bind fun a => (ν₂ x).map (a, ·)
  have e : (fun x => (ν₁ x).bind fun a => (ν₂ x).map (m x a)) = fun x => (ν x).map fun u => m x u.1 u.2 := by
    funext x; simp only [ν, PMF.map_bind, PMF.map_comp]; rfl
  rw [e]
  refine .trans ?_ (same_mapped ν _ p)
  let abs (T : X → Option (P₁ × P₂)) : (z : X ⊕ X) → Option (Cells X P₁ P₂ z)
    | .inl x => (T x).map Prod.fst | .inr x => (T x).map Prod.snd
  have := (serve_sim (h := fun c T => (mapped (R := R) (fun x (u : P₁ × P₂) => m x u.1 u.2) c).serve (keeps ν) T)
    (h' := fun c T => (both m c).serve (keeps (laws ν₁ ν₂)) T) abs (fun c T => ?_) p fun _ => none).map Prod.fst
  · rw [Functor.map_map] at this
    rw [aside, aside, via_serve, via_serve]
    refine .trans (.of_eq ?_) this.symm
    congr 2; funext z; rcases z with x | x <;> rfl
  rcases c with y | x
  · exact .refl _
  · cases e : T x with
    | some u => simp only [mapped, both, Prog.serve, keeps, e, abs, Option.map_some, pure, Prog.bind]; exact .refl _
    | none =>
      simp only [mapped, both, Prog.serve, keeps, e, abs, Option.map_none, Law.map_eq, sample, Prog.bind]
      refine same_of_alike ((Alike.split _ _ _).trans (.draw _ fun a _ => ?_))
      rw [upd_ne (by simp)]
      simp only [e, Option.map_none, Prog.bind]
      refine (Alike.map (ν₂ x) (a, ·) fun b _ => ?_).symm
      refine alike_of_eq (congrArg (fun T => Prog.ret (m x a b, T)) ?_)
      funext z
      rcases z with z | z <;> by_cases h : z = x <;> (try subst h) <;> simp [*, upd_ne]

/-- A bound on means at each table inside the supports holds for drawn tables. -/
theorem by_tables (E : Env Q R) (ν : (z : Z) → PMF (V z)) (p p' : Prog (Q ⊕ Z) (Two R V) Prop)
    (h : ∀ g, (∀ z, g z ∈ (ν z).support) → ∀ e, Quantum.mean (Puncture.tab E g) p e (fun r => ind r.1) ≤
      Quantum.mean (Puncture.tab E g) p' e fun r => ind r.1) : E.Pr (aside ν p) ≤ E.Pr (aside ν p') := by
  obtain ⟨Ω, _, μ, _, tb, sup, key⟩ := sideMean Z V ν
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [← mean_ind_true, Env.law, Common.mean_bind, Common.mean_map]
  refine Common.mean_mono _ fun e _ => ?_
  refine ((key Q _ _ R p E.answer e fun r => ind r.1).2.trans_le (lintegral_mono fun g => ?_)).trans
    (key Q _ _ R p' E.answer e fun r => ind r.1).2.ge
  simpa only [Quantum.mean, Puncture.law_fixSide] using h _ (sup g) e
theorem law_via {h : (x : Q') → σ → PMF (R' x × σ)} (k : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (s : σ) :
    lawWith h (p.via k) s = lawWith (fun x => lawWith h (k x)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q f ih => exact congrArg q.bind (funext fun b => ih b s)
  | ask x f ih => rw [Prog.via, lawWith_bind, lawWith]; exact congrArg _ (funext fun r => ih r.1 r.2)
theorem law_call (h : (x : Q) → σ → PMF (R x × σ)) (x : Q) (s : σ) : lawWith h (.ask x .ret) s = h x s := PMF.bind_pure _
end Vrf.Qrom.Rerand
