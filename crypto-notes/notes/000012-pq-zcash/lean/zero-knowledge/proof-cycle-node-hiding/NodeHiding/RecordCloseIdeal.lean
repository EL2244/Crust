import NodeHiding.SamplerStrategy
import NodeHiding.IdealLaw
import NodeHiding.PointIdealLaw
/-! The real record is close to the ideal record of the sampler. -/
open Finset Classical Polynomial
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding
variable {K F : Type} [Field K] [Field F] [Algebra K F] (S : Setup K F) (P : Circ F)
local notation "ι" => algebraMap K F

section
variable {X W Ω Ω' Msg C J Z : Type} [Finite K] [Fintype J] {a e : ℕ} (I : IOP X W Ω Msg C J (Fin a → K))
    (h : Hsh X Msg C J K Z a e) [Finite Ω] [Nonempty Ω] [Finite Z]

theorem run_law {μ : Law Ω} {ν : Law Ω'} {Q : Ω → List C → Msg} {Q' : Ω' → List C → Msg}
    (f : ∀ cs, μ.map (fun r => fed (Q r) cs) = ν.map fun r => fed (Q' r) cs) (Γ n) :
    μ.map (fun r => run (Q r) Γ n) = ν.map fun r => run (Q' r) Γ n := by
  ext v
  simp only [w_map, run_eq_iff]
  by_cases c : v.2.length = n ∧ chal Γ v.1 = v.2
  · simp only [c, true_and, ← w_map, f]
  · simp only [c, false_and, Pr, if_false, E_const]

theorem ideal_dv (hI : Hid' I) {x w} (hw : I.R x w) :
    DV ((unif (Dr Ω J K a e)).map (prec I h x w)) (ideal I h (unif Ω) (I.msg x w) x)
      (Nat.card J * (Nat.card Z / (Nat.card K : ℝ) ^ e)) := by
  have := Fintype.ofFinite (Fin a → K)
  let g := fun κ r t s => h.H t s (I.leaf x w r [] t + hankel κ s)
  let out := fun κ r (y : J → Z × (Fin e → K)) =>
    let v := run (I.msg x w r) (h.Γ x κ fun t => (y t).1) I.n
    ((κ, fun t => (y t).1, v, fun t => if I.opened x v.1 v.2.tail t then some (y t).2 else none) : PRec Msg C J K Z a e)
  have e1 : (unif (Dr Ω J K a e)).map (prec I h x w) = (unif _).bind fun κ => (unif Ω).bind fun r =>
      (pi fun t => ((unif _).map (g κ r t)).bind fun d => ((unif _).cond (g κ r t) d).map fun s => (d, s)).map (out κ r) := by
    refine ext_E fun f => ?_
    simp only [← disint, pi_map, pi_unif, E_map, E_bind, E_unif_prod]
    exact E_comm ..
  have an : ∀ r Γ t, let v := run (I.msg x w r) Γ I.n
      I.opened x v.1 v.2.tail t → I.ans x v.1 v.2.tail t = I.leaf x w r [] t := fun r Γ t => by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hI.pos.ne'
    have := I.honest x w r (run (I.msg x w r) Γ n).2 t hw (by simp [hI.rnd])
    rw [((run_eq_iff _ _ _ _).mp rfl).2, hI.rnd, pre, Nat.sub_zero, List.drop_length] at this
    rw [hn]; exact this
  have e2 : ideal I h (unif Ω) (I.msg x w) x = (unif _).bind fun κ => (unif Ω).bind fun r =>
      (pi fun t => (meanLaw (unif _) fun p => h.H t p.2 p.1).bind fun d =>
        ((unif _).cond (g κ r t) d).map fun s => (d, s)).map (out κ r) := by
    refine ext_E fun f => ?_
    simp only [ideal, pi_bind, pi_map, E_map, E_bind]
    refine E_congr _ fun κ => (E_comm ..).trans (E_congr _ fun r => E_congr _ fun dg => ?_)
    simp only [out]
    have an := an r (h.Γ x κ dg)
    generalize run (I.msg x w r) (h.Γ x κ dg) I.n = v at an ⊢
    rw [← E_map _ (fun (s : J → Fin e → K) t => if I.opened x v.1 v.2.tail t then some (s t) else none)
      fun so => f (κ, dg, v, so), ← pi_map _ fun t s => if I.opened x v.1 v.2.tail t then some s else none]
    refine congrArg (fun l => (Law.pi l).E _) (funext fun t => ?_)
    split_ifs with o
    · rw [an t o]
    · exact (bind_const _ _).symm
  rw [e1, e2]
  refine (DV.bindR _ fun κ _ => DV.bindR _ fun r _ => (DV.pi fun t => (DV.of_chi2
    (leaf_ac (unif _) (fun p => h.H t p.2 p.1) (hankel κ) (I.leaf x w r [] t))).bindL _).map _).mono ?_
  have s := sum_del (hankel_univ (F := K) (a := a) (e := e)) (unif (Fin e → K))
    (fun t (p : (Fin a → K) × (Fin e → K)) => h.H t p.2 p.1) (m := (Nat.card (Fin e → K) : ℝ)⁻¹) fun s => by simp
  rw [E_map] at s
  refine (le_of_eq (E_congr _ fun κ => ?_)).trans (s.trans (le_of_eq (by simp [Nat.card_pi, div_eq_mul_inv])))
  rw [E_sum]
  refine sum_congr rfl fun t _ => ?_
  have l := hI.leaf x w t hw
  rw [hI.coins] at l
  rw [del, ← l, E_map]
end

theorem msgs_opt {Msg : Type} (Q : List (Coin F) → Msg) (cs : List (Coin F)) (g : InCut S cs) :
    msgs (fun cs => if InCut S cs then some (Q cs) else none) cs = (msgs Q cs).map some := by
  induction cs with
  | nil => simp only [msgs, fed, if_pos g, List.map]
  | cons a cs ih =>
    have := ih (g.tail S)
    simp only [msgs, fed, List.map] at this ⊢
    rw [this, if_pos g]

variable [Finite K] [Finite F] [CharP F 2] {P} {W : ℕ → ℕ → K} {x : Fin 8 → K}
theorem fed_sim (hZ : P.Z) (h : Sat S P x W) (cs : List (Coin F)) :
    (unif (Mask K F)).map (fun μ => fed ((iop S P).msg x W μ) cs) = (unif (Core K F × F)).map fun q =>
      fed (fun cs => if InCut S cs then some (simP S P x q cs) else none) cs := by
  induction cs with
  | nil => exact ext_E fun f => by simp only [fed, E_map, E_const]
  | cons a cs ih =>
    by_cases g : InCut S cs
    · simp only [fed_cons, msgs_cut S _ cs g, msgs_opt S _ cs g]
      exact law_of' (List.map some) (sim_pre S hZ h cs g)
    · simp only [fed, iop_msg, if_neg g]
      exact law_of' (List.cons none) ih

theorem lawX_dv {Z : Type} [Finite Z] {e : ℕ} (hZ : P.Z) (h : Sat S P x W) (H) :
    DV ((unif (Dr (Mask K F) (Fin n0) K 55 e)).map (prec (iop S P) H x W)) (lawX (Z := Z) S P H x)
      (n0 * (Nat.card Z / (Nat.card K : ℝ) ^ e)) := by
  have := ideal_dv (iop S P) H ⟨iop_hid S P hZ, fun _ _ => rfl, Nat.succ_pos _⟩ (x := x) (w := W) h
  simp only [ideal, run_law (fed_sim S hZ h), Nat.card_fin] at this
  simpa only [lawX, ideal] using this
end NodeHiding
