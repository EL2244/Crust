import Vrf.Symmetric.AesSum.Proof.Pick
import Vrf.Select.Statement.Select
import Vrf.Qrom.Counted
import Quantum.Lift.Main
/-! # The selection lemma (a) in the world of the AES-sum function -/
noncomputable section
namespace Vrf.Symmetric.AesSum
open Classical Common Vrf.Core Function Vrf.Qrom
open scoped ENNReal
variable {Q Z Y Ω α β B : Type} {R : Q → Type} {V : Z → Type}

def swap : (x : Q ⊕ Z) → Prog (Z ⊕ Q) (Two V R) (Two R V x)
  | .inl x => call (R := Two V R) (.inr x)
  | .inr z => call (R := Two V R) (.inl z)
theorem swap_law (τ : PMF Ω) (tab : Ω → (x : Q) → R x) (ν : (z : Z) → PMF (V z)) (p : Prog (Q ⊕ Z) (Two R V) α) (ω : Ω)
    (φ : α → ℝ≥0∞) : mean (lawWith (next (table τ tab) ν) p (ω, fun _ => none)) (fun r => φ r.1) =
      mean ((Core.beside (.random ν) (.fixed (tab ω))).law (p.via swap)) φ := by
  have one (T) : mean (lawWith (next (table τ tab) ν) p (ω, T)) (fun r => φ r.1) =
      mean (lawWith (Core.beside (.random ν) (.fixed (tab ω))).answer (p.via swap) (T, ())) fun r => φ r.1 := by
    induction p generalizing T with
    | ret a => exact (mean_pure _ _).trans (mean_pure (a, T, ()) fun r => φ r.1).symm
    | draw d k ih => exact (mean_bind _ _ _).trans ((mean_congr _ fun b _ => ih b T).trans (mean_bind _ _ _).symm)
    | ask x k ih =>
      cases x with
      | inl y =>
        refine (mean_bind _ _ _).trans ((mean_map _ _ _).trans ((mean_pure _ _).trans ((ih _ T).trans (Eq.symm ?_))))
        exact (mean_bind _ _ _).trans ((mean_map _ _ _).trans (mean_pure _ _))
      | inr z =>
        refine (mean_bind _ _ _).trans ((mean_map _ _ _).trans ((mean_congr _ fun r _ => ih _ _).trans (Eq.symm ?_)))
        exact (mean_bind _ _ _).trans (mean_map _ _ _)
  rw [one, Env.mean_law]
  exact Eq.symm ((mean_bind _ _ _).trans ((mean_pure _ _).trans ((mean_map _ _ _).trans (mean_pure _ _))))
theorem left_plain (τ : PMF Ω) (tab : Ω → (x : Q) → R x) (ν : (z : Z) → PMF (V z)) {p : Prog Q R α} (h : NoDraw p) (ω : Ω) (T) :
    lawWith (next (table τ tab) ν) (left p) (ω, T) = .pure (Hop.eval (tab ω) p, ω, T) := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact h.elim
  | ask x k ih => exact (PMF.bind_map ..).trans ((PMF.pure_bind ..).trans (ih _ (h _)))
variable [Fintype Y] [Nonempty Y] {t q d h : ℕ}
theorem picks_quantum (sel : Select.Tuples) (τ : PMF Ω) (tab : Ω → (x : Q) → R x) (D : PMF B) {p₀ : B → Prog Q R β}
    (h₀ : ∀ b, NoDraw (p₀ b)) {p : B → Prog (Q ⊕ Z) (Two R fun _ => Y) (List (Z × Y))}
    (hc : ∀ b, Counted all Sum.isRight 1 q d h (p b))
    (ht : ∀ b G, ∀ l ∈ (fixed G (p b)).support, ∀ e ∈ l, e.2 = G (.inr e.1)) (S : β → (Fin t → Y) → Prop) {ρ : ℝ}
    (hρ : ∀ c, mean (unif (Fin t → Y)) (fun v => ind (S c v)) ≤ .ofReal ρ) (t0 : 0 < t) :
    mean ((Core.beside (table τ tab) (.random fun _ => unif Y)).law
      (sample D >>= fun b => left (p₀ b) >>= fun c => (c, ·) <$> p b)) (fun r => ind (Picks (S r.1) r.2)) ≤
      .ofReal (work q d (h + 1) ^ t * ρ) := by
  cases isEmpty_or_nonempty Z with
  | inl _ => exact mean_le _ fun r _ => by rw [ind_neg fun ⟨j, _⟩ => isEmptyElim (j ⟨0, t0⟩).1]; exact zero_le
  | inr _ =>
  refine le_trans (le_of_eq ?_) <| sel (Ω × B) Z Q Y (β × List (Z × Y)) (fun _ => Y) R (fun _ => unif Y) (τ.bind fun ω => D.map (ω, ·))
    (fun w => .fixed (tab w.1)) all all t ⟨fun _ _ => True, fun _ _ v => v, fun _ => unif Y⟩
    (fun w => {v | S (Hop.eval (tab w.1) (p₀ w.2)) v}) (fun w => ((Hop.eval (tab w.1) (p₀ w.2), ·) <$> p w.2).via swap)
    (fun _ r => Picks (S r.1) r.2) (fun r => if e : Picks (S r.1) r.2 then fun i => (e.choose i).1 else fun _ => Classical.arbitrary Z)
    q d h ρ (fun i z _ => ⟨rfl, fun y => by rw [show (fun v : Y => v) = id from rfl, PMF.map_id]⟩) (fun w => ⟨?_, ?_, ?_⟩)
    (mean_le _ fun w _ => le_trans (le_of_eq ?_) (hρ (Hop.eval (tab w.1) (p₀ w.2))))
  · rw [mean_beside, mean_bind]
    refine mean_congr _ fun (ω : Ω) _ => ?_
    rw [mean_map, mean_lawWith_sample_seq]
    refine mean_congr _ fun b _ => ?_
    refine (mean_lawWith_seq _ _ _ _ _).trans ((congrArg (mean · _) (left_plain τ tab _ (h₀ b) ω _)).trans ((mean_pure _ _).trans ?_))
    rw [Select.passes, ← mean_ind_true, Env.law_map, mean_map]
    exact swap_law τ tab _ _ ω fun r : β × List (Z × Y) => ind (Picks (S r.1) r.2)
  · exact (Quantum.Lift.lift.1.1 _ _ _).1 _
  · have a := ((counting.2.1 _ _ _ (p w.2) all Sum.isRight).2 _ _ _ _ (hc w.2)).2.2.1 _
      (fun l => pure (Hop.eval (tab w.1) (p₀ w.2), l)) 0 fun _ => trivial
    have b := ((counting.2.1 _ _ _ _ all Sum.isRight).2 _ _ _ _ a).2.2.2 _ _ swap (Sum.elim all all) (Sum.elim all fun _ => false) 1
      (by rintro (x | z) <;> exact ⟨rfl, le_rfl, fun _ => trivial⟩)
    rw [one_mul, one_mul] at b; exact b
  · intro g _ y hy e
    rw [Env.law_fixed, Select.given, fixed_via (g' := fun x => match x with | .inl z => g z | .inr x => tab w.1 x)
      (by rintro (z | x) <;> rfl), fixed_via (g' := both (tab w.1) g) (by rintro (x | z) <;> rfl), Hop.fixed_map,
      PMF.mem_support_map_iff] at hy
    obtain ⟨l, hl, rfl⟩ := hy
    simp only [dif_pos e]
    obtain ⟨m, inj, s⟩ := e.choose_spec
    refine ⟨inj, fun _ => trivial, ?_⟩
    have : (fun i => g (e.choose i).1) = fun i => (e.choose i).2 := funext fun i => (ht _ _ l hl _ (m i)).symm
    exact this ▸ s
  · refine tsum_congr fun y => congrArg (· * _) ?_
    simp [ENNReal.inv_pow]
end Vrf.Symmetric.AesSum
