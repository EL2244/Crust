import Vrf.Math.Tape
import Vrf.Core.Statement.Work
import Common.Seeded
import Common.Ladder.Proof.Law
/-! # Private oracles as tables drawn whole -/
noncomputable section
namespace Vrf.Ring.Private
open Classical Common Function Common.Subgaussian
open Common.Ladder (Same)
open scoped ENNReal
variable {G Q Z α σ : Type} {RG : G → Type} {R : Q → Type} {V : Z → Type}

theorem same_of_mean {p p' : Prog Q R α}
    (e : ∀ (σ : Type) (h : (x : Q) → σ → PMF (R x × σ)) s φ, mean (lawWith h p s) φ = mean (lawWith h p' s) φ) : Same p p' :=
  fun σ h s => ext_mean (e σ h s)
/-- The host of private oracles beside a host `h`. -/
def near (ν : (z : Z) → PMF (V z)) (h : (x : G) → σ → PMF (RG x × σ)) :
    (c : G ⊕ Z) → ((z : Z) → Option (V z)) × σ → PMF (Two RG V c × ((z : Z) → Option (V z)) × σ)
  | .inl g, u => (h g u.2).map fun r => (r.1, u.1, r.2)
  | .inr z, u => ((Env.random ν).answer z u.1).map fun r => (r.1, r.2, u.2)
theorem under_keeps (ν : (z : Z) → PMF (V z)) (h : (x : G) → σ → PMF (RG x × σ)) : under h (keeps ν) = near ν h := by
  funext c u
  rcases c with g | z
  · refine ext_mean fun φ => ?_
    simp only [under, keeps, near, mean_map, mean_lawWith_map, lawWith_call]
  · refine ext_mean fun φ => ?_
    simp only [under, keeps, near, Env.random, mean_map]
    cases u.1 z <;> simp [mean_lawWith_map, mean_lawWith_sample]
theorem mean_aside (ν : (z : Z) → PMF (V z)) (h : (x : G) → σ → PMF (RG x × σ)) (p : Prog (G ⊕ Z) (Two RG V) α) (s φ) :
    mean (lawWith h (aside ν p) s) φ = mean (lawWith (near ν h) p (fun _ => none, s)) fun r => φ (r.1, r.2.2) := by
  rw [aside, mean_lawWith_map, mean_lawWith_serve, under_keeps]
/-- The program with the second family of calls answered from the table `g`. -/
def fill (g : (z : Z) → V z) (p : Prog (G ⊕ Z) (Two RG V) α) : Prog G RG α :=
  p.via fun | .inl x => call x | .inr z => pure (g z)
theorem near_whole [Fintype Z] (ν : (z : Z) → PMF (V z)) (h : (x : G) → σ → PMF (RG x × σ)) (p : Prog (G ⊕ Z) (Two RG V) α)
    (T s) (φ : α × σ → ℝ≥0∞) : mean (lawWith (near ν h) p (T, s)) (fun r => φ (r.1, r.2.2)) =
      mean (pi ν) fun g => mean (lawWith h (fill (fun z => (T z).getD (g z)) p) s) φ := by
  induction p generalizing T s with
  | ret a => simp [lawWith, fill, Prog.via]
  | draw d k ih => simp only [lawWith, fill, Prog.via, mean_bind] at ih ⊢; simp only [ih]; exact mean_comm _ _ _
  | ask c k ih =>
    rcases c with x | z
    · simp only [lawWith, fill, Prog.via, near, mean_bind, mean_map, call, Prog.bind] at ih ⊢
      simp only [ih]; exact mean_comm _ _ _
    · have e (g : (z : Z) → V z) : fill g (.ask (.inr z) k) = fill g (k (g z)) := rfl
      simp only [lawWith, near, mean_bind, mean_map, Env.random, e]
      cases hT : T z with
      | some v => simp [ih, hT]
      | none =>
        simp only [mean_map, ih]
        rw [Tape.pi_update ν z]
        refine mean_congr _ fun v _ => mean_congr _ fun g _ => ?_
        have : (fun z' => (update T z (some v) z').getD (g z')) = fun z' => (T z').getD (update g z v z') := funext fun z' => by
          by_cases e : z' = z
          · subst e; simp [hT]
          · simp [update_of_ne e]
        simp [this, hT]
/-- **Private oracles on finitely many points are a table drawn whole.** -/
theorem aside_whole [Fintype Z] (ν : (z : Z) → PMF (V z)) (p : Prog (G ⊕ Z) (Two RG V) α) :
    Same (aside ν p) (sample (pi ν) >>= fun g => fill g p) := same_of_mean fun _ h s φ => by
  rw [mean_aside, near_whole, mean_lawWith_sample_seq]; rfl
end Vrf.Ring.Private
