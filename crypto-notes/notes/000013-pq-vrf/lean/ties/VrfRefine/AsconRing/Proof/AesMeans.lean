import VrfRefine.AsconRing.Statement.Aes
import VrfRefine.AsconRing.Proof.GamesTurn
/-! # Ideal oracles are means over tables -/
noncomputable section
namespace VrfRefine.AsconRing
open Classical Common Function Vrf.Ring Vrf.Nizk Vrf.Ideal MeasureTheory
open Vrf.Core hiding table
open scoped ENNReal
variable {Ω Q A Z C D α : Type} {R : Q → Type} {RA : A → Type} {V : Z → Type} {RC : C → Type} {RD : D → Type}
section
variable [MeasurableSpace Ω] {μ : Measure Ω} {t : Ω → (z : Q) → R z} {E : Env Q R}
theorem Mixes.capped (h : Mixes μ t E) {p : Prog Q R Prop} {f : Ω → ℝ} (e : ∀ o, f o ≤ (Env.fixed (t o)).Pr p) : Capped μ f (E.Pr p) :=
  ⟨_, _, e, h p, le_rfl⟩
theorem Capped.trans {f : Ω → ℝ} {a b : ℝ} (h : Capped μ f a) (l : a ≤ b) : Capped μ f b :=
  let ⟨g, c, e, i, j⟩ := h; ⟨g, c, e, i, j.trans l⟩
theorem Wire.means {M : Ring Q R} {w : Wire M} {c : Ω → w.Code} (h : Mixes μ t E) (k : ∀ o, w.Carries (c o) (.fixed (t o))) :
    w.Means μ t E c := by
  refine ⟨fun T A => h.capped fun o => (k o).1 T A, fun A => h.capped fun o => (k o).2.1 A, fun T A => h.capped fun o => (k o).2.2.1 T A,
    fun n b => ⟨fun A => h.capped fun o => (((k o).2.2.2 n).1 b).1 A, fun A => h.capped fun o => (((k o).2.2.2 n).1 b).2.1 A,
      fun A => h.capped fun o => (((k o).2.2.2 n).1 b).2.2.1 A, fun A => ?_⟩⟩
  rw [funext fun o => (((k o).2.2.2 n).1 b).2.2.2 A]
  exact h _
end
/-- The calls of the family C answered by a table. -/
def plug (g : (c : C) → RC c) : (x : (A ⊕ Z ⊕ C) ⊕ D) → Prog _ (Two (Two RA V) RD) (Two (Two RA (Two V RC)) RD x)
  | .inl (.inl a) => call (R := Two (Two RA V) RD) (.inl (.inl a)) | .inl (.inr (.inl z)) => call (R := Two (Two RA V) RD) (.inl (.inr z))
  | .inl (.inr (.inr c)) => pure (g c) | .inr d => call (R := Two (Two RA V) RD) (.inr d)
theorem law_plug (E₁ : Env A RA) (E₂ : Env Z V) (E₃ : Env D RD) (F : Env C RC) (g : F.σ → (c : C) → RC c)
    (h : ∀ c s, F.answer c s = .pure (g s c, s)) (p : Prog _ (Two (Two RA (Two V RC)) RD) α) :
    (beside (beside E₁ (beside E₂ F)) E₃).law p = F.start.bind fun s => (beside (beside E₁ E₂) E₃).law (p.via (plug (g s))) := by
  refine ext_mean fun φ => ?_
  have k (s : F.σ) (u) : mean (lawWith (beside (beside E₁ (beside E₂ F)) E₃).answer p ((u.1.1, u.1.2, s), u.2)) (fun r => φ r.1) =
      mean (lawWith (beside (beside E₁ E₂) E₃).answer (p.via (plug (g s))) u) fun r => φ r.1 := by
    have := lawWith_abs (h := fun x u => lawWith (beside (beside E₁ E₂) E₃).answer (plug (g s) x) u)
      (h' := (beside (beside E₁ (beside E₂ F)) E₃).answer) (fun u => ((u.1.1, u.1.2, s), u.2)) (fun x u => by
        rcases x with (a | z | c) | d
        case inl.inr.inr => exact (PMF.pure_map ..).trans (by simp only [Vrf.Core.beside, h, PMF.pure_map])
        all_goals refine (congrArg _ (lawWith_call ..)).trans ?_
        all_goals simp only [Vrf.Core.beside, PMF.map_comp]
        all_goals rfl) p u
    rw [lawWith_via]
    exact (congrArg (mean · _) this).symm.trans (mean_map ..)
  simp only [mean_bind, Proof.mean_beside]
  simp only [Vrf.Core.beside, mean_bind, mean_map]
  rw [mean_comm F.start]
  refine congrArg _ (funext fun a => ?_)
  rw [mean_comm F.start]
  exact congrArg _ (funext fun b => congrArg _ (funext fun s => congrArg _ (funext fun c => k s ((a, b), c))))
theorem upon_random [Fintype A] [Fintype D] [Nonempty D] {B Y : Type} [Fintype Y] [Nonempty Y] (ν₀ : (z : Z) → PMF (V z))
    (ν : (z : _) → PMF (Two (Two (hashed .none A D).R V) (fun _ : B => Y) z)) (h₁ : ∀ a, ν (.inl (.inl (.inl a))) = unif D)
    (h₂ : ∀ z, ν (.inl (.inr z)) = ν₀ z) (h₃ : ∀ a, ν (.inr a) = unif Y) (p : Prog _ _ α) :
    (beside (beside (hashed .none A D).env (.random ν₀)) (.random fun _ => unif Y)).law p = (Env.random ν).law p := by
  rw [← Proof.law_aside, ← Proof.law_aside, world_random (fun z => ν (.inl (.inl z))) h₁, Proof.law_aside,
    Proof.law_random_two, Proof.law_aside, Proof.law_random_two]
  congr 2; funext z
  rcases z with (z | z) | a
  exacts [rfl, (h₂ z).symm, (h₃ a).symm]
/-- A mean over a product with a finite factor. -/
theorem averages_prod {P : Type} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] [Fintype P] [MeasurableSpace P] [DiscreteMeasurableSpace P]
    (κ : PMF P) {f : Ω × P → ℝ} {b : P → ℝ} (h : ∀ k, Averages μ (fun o => f (o, k)) (b k)) :
    Averages (μ.prod κ.toMeasure) f (∑ k, (κ k).toReal * b k) := by
  have e : f = fun x => ∑ k, f (x.1, k) * Set.indicator {k} 1 x.2 := funext fun x => by
    rw [Finset.sum_eq_single x.2 (fun k _ n => by simp [n.symm]) (by simp)]; simp
  have i (k : P) : Integrable (fun x : Ω × P => f (x.1, k) * Set.indicator {k} 1 x.2) (μ.prod κ.toMeasure) :=
    (h k).1.mul_prod (Integrable.of_finite)
  rw [e]
  refine ⟨integrable_finsetSum _ fun k _ => i k, (integral_finsetSum _ fun k _ => i k).trans (Finset.sum_congr rfl fun k _ => ?_)⟩
  rw [integral_prod_mul (fun o => f (o, k)) (Set.indicator {k} 1), (h k).2, integral_indicator_one (.singleton k), Measure.real,
    PMF.toMeasure_apply_singleton _ _ (.singleton k), mul_comm]
theorem sum_bind {P : Type} [Fintype P] (κ : PMF P) (l : P → PMF Prop) : (κ.bind l True).toReal = ∑ k, (κ k).toReal * (l k True).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  exact Finset.sum_congr rfl fun _ _ => ENNReal.toReal_mul
open Vrf.Ring.Code
variable (ω : setup.Outputs lanes In Bytes)
theorem shake_mixes : Mixes (uniform ω) id (shakeOracles ω) := fun p => by
  have m := (Proof.means _ (Calls ω)).2 (fun y => unif (Calls ω y)) p
  refine ⟨m.1, m.2.symm.trans (congrArg (fun l : PMF Prop => (l True).toReal) (upon_random _ _ ?_ ?_ ?_ p).symm)⟩
  all_goals exact fun _ => unif_inst
theorem aes_mixes : Mixes (draws ω) withPerms (aesOracles ω) := fun p => by
  have : IsProbabilityMeasure (uniform ω) := by unfold uniform; infer_instance
  have : DiscreteMeasurableSpace Perms := ⟨fun _ => trivial⟩
  let g (s : Perms) : (c : setup.Ciphers) → Setup.Ciphers.Ans setup c := fun | .inl c => both (s.1 c.1) c.2 | .inr c => both (s.2 c.1) c.2
  have e (k) : (fun o => (Env.fixed (withPerms (o, k))).Pr p) = fun o : Tabs ω => (Env.fixed (id o)).Pr (p.via (plug (g k))) := funext fun o => by
    rw [Vrf.Math.fixed_pr, Vrf.Math.fixed_pr]
    refine congrArg (fun l : PMF Prop => (l True).toReal) (Vrf.Math.fixed_via _ _ (withPerms (o, k)) ?_ p).symm
    rintro ((_ | _ | _ | _) | _) <;> rfl
  have a := averages_prod (uniform ω) (unif Perms) (f := fun o => (Env.fixed (withPerms o)).Pr p) fun k =>
    (e k).symm ▸ shake_mixes ω (p.via (plug (g k)))
  refine ⟨a.1, a.2.trans ?_⟩
  let F := beside (idealCipher setup.Seed setup.Seed) (idealCipher setup.z.D setup.Seed)
  have l : (aesOracles ω).law p = F.start.bind fun s => (shakeOracles ω).law (p.via (plug (g s))) :=
    law_plug _ _ _ F g (by rintro (c | c) s <;> exact PMF.pure_map ..) p
  have u : F.start = unif Perms := (congrArg₂ (fun a b : PMF _ => a.bind fun s => b.map (s, ·)) unif_inst unif_inst).trans
    (unif_prod (α := BitVec 128 → Equiv.Perm (BitVec 128)) (β := BitVec 256 → Equiv.Perm (BitVec 128))).symm
  rw [Env.Pr.eq_1 (aesOracles ω), l, u]
  exact (sum_bind _ _).symm
end VrfRefine.AsconRing
