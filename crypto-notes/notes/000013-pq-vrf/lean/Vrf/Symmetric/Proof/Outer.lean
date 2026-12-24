import Vrf.Symmetric.Proof.OuterStep
/-! # The outer hash, from the start of the games -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vrf.Core Function Vrf.Math
open Common hiding right
open Nizk (World own)
open scoped ENNReal
namespace Frame
variable {G Z W P K Y α : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) {rel : F.St → W → Prop}
  (Γ : Nizk.System rel V P K) (g : (c : G ⊕ Z) → Two RG V c) (μ : PMF Y) (A : (F.user Γ Y).Tester)

def Won (r : Prop × F.Test Γ (Y := Y)) : Prop := r.1 ∧ ∀ e ∈ r.2.1.2.1, System.Fresh r.2.1.1.2.2 e
theorem test_eq (b : Bool) : fixed g (aside (fun _ => μ) (((F.user Γ Y).test (fun _ => μ) b).run A ())) True =
    mean (fixed g F.keygen) fun y => mean (lawWith (F.test Γ g μ b) (A fun _ => y.1)
      (F.at' Γ y.1 y.2 [] ∅ (fun _ => none) fun _ => none)) fun r => ind (F.Won Γ r) := by
  rw [fixed_aside_true]
  simp only [Quantum.Code.run, System.test, mean_lawWith_seq, mean_lawWith_map, each_succ, lazily_left, mean_lawWith_pure, mean_lawWith_serve]
  refine congrArg _ (funext fun y => ?_)
  rw [show (each 0 fun _ => left F.keygen : Prog _ (Two (Two RG V) fun _ : (F.PK × F.In) × F.Val => Y) _) = pure Fin.elim0 from rfl,
    mean_lawWith_pure]
  have e : (Fin.cons y Fin.elim0 : Fin 1 → F.PK × F.Key) = fun _ => y := funext fun i => by fin_cases i; rfl
  simp only [e]; rfl
def Seen (r : Prop × F.Spy Γ (Y := Y)) : Prop := F.Early Γ (r.2.1.1.2.1.map fun x => (x, F.v g r.2.1.2.1 r.2.1.2.2.1 x)) r.2.1.2.2.2
theorem spy_eq : fixed g (((F.proving Γ).guessing.game (F.shown Γ)).run ((F.spy Γ μ).run A) ()) True =
    mean (fixed g F.keygen) fun y => mean (lawWith (F.spied Γ g μ) (A fun _ => y.1)
      (F.by' Γ y.1 y.2 [] (fun _ => none) [] fun _ => none)) fun r => ind (F.Seen Γ g r) := by
  refine (congrArg (fixed g · True) (Qrom.Normal.run_aside ..)).trans ((fixed_aside_true g μ _).trans ?_)
  refine (mean_lawWith_seq ..).trans ((lazily_left ..).trans ((congrArg (mean · _) (fixed_map ..)).trans ((mean_map ..).trans
    (congrArg _ (funext fun y => ?_)))))
  refine (congrArg (mean · _) (congrArg (lawWith _ · _) (Qrom.Normal.serve_nest (A fun _ => y.1) (F.spy Γ μ).host
    (fun r => (F.spy Γ μ).last r.1 r.2) _ _ (y.1, [], fun _ => none) _))).trans ?_
  refine (mean_lawWith_seq ..).trans ((mean_lawWith_serve ..).trans (congrArg _ (funext fun r => ?_)))
  exact (lazily_left ..).trans ((congrArg (mean · _) (F.fixed_shown Γ g ..)).trans (mean_pure ..))
end Frame
theorem outer : Outer := fun G Z W P K RG V F rel Γ E hE Y μ A => by
  rw [System.pseudorandom, sub_le_iff_le_add', Qrom.Normal.beside_pr, Qrom.Normal.beside_pr, ← add_zero (_ + _)]
  refine hE.pr_le_add le_rfl fun g => ?_
  rw [ENNReal.ofReal_zero, add_zero, F.test_eq, F.test_eq, F.spy_eq]
  refine mean_le_add fun y _ => run_three (F.Rel Γ g y.1 y.2) (F.Dead Γ y.1 y.2) (F.Sure Γ g y.1 y.2) (F.dead_stays Γ g μ _ _)
    (F.sure_stays Γ g μ _ _) (F.step Γ g μ _ _) (fun _ => ind_le_one _) ?_ ?_ ?_ _ ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl,
      by simp, fun _ => rfl, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, by simp, fun _ _ h => absurd rfl h, by simp⟩
  · rintro a _ ⟨l, C, D, T, rfl, e, m, n⟩; exact ind_neg fun w => n (w.2 e m)
  · rintro a _ ⟨c, m, l, T, rfl, x, hx, l', s, n⟩
    exact (ind_pos ⟨x, _, l', s, n, .inl (List.mem_map.2 ⟨x, hx, rfl⟩)⟩).ge
  · rintro a _ _ _ ⟨l, C, D₀, D, T₁, T₂, c, m, l₃, T₃, rfl, rfl, rfl, -⟩; exact le_add_right le_rfl
end Vrf.Symmetric
