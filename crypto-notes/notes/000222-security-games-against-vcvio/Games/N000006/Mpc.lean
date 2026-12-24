import Potluck.Threshold.Assemble
import Rep3.EndToEnd.Fixed
import Shamir.Spec.RealGame
import Games.Layer.Monad
import Games.N000006.Potluck
/-! Note 000006: the games with the two MPC protocols contain existential forgery for FAEST through the owner, for every fixed hash function. -/
open Sylvanite Faest Faest.Ctx Faest.Rep3
namespace Games.N000006

theorem subst_fixed {m α Q} {R : Q → Type} (H : Query → BitVec m) {p : Prog (RO m) α} (h : NoCoin p) :
    (dice p).subst (fun q => (.pure (H q) : Comp Q R _)) = .pure (withHash H p) := by
  induction p with
  | pure => rfl
  | unif => exact h.elim
  | query q k ih => exact ih _ (h _)

theorem sim_const {Q Q' α σ} {R : Q → Type} {R' : Q' → Type} (H : ∀ q, R q) (c : Comp Q R α) (s : σ) :
    c.sim (fun q s => (.pure (H q, s) : Comp Q' R' _)) s = (c.subst fun q => .pure (H q)).bind fun a => .pure (a, s) := by
  induction c <;> simp_all [Comp.sim, Comp.subst, Comp.bind]

theorem run_const {Q α σ} {R : Q → Type} (H : ∀ q, R q) (c : Comp Q R α) (s : σ) :
    c.run (fun q s => PMF.pure (H q, s)) s = ((c.run (fun q (s : Unit) => PMF.pure (H q, s)) ()).map Prod.fst).map (·, s) := by
  induction c <;> simp_all [Comp.run, PMF.pure_map, PMF.map_bind]

namespace Rep3
open Faest.Rep3.E2E
variable (D : Scenario) (det : Bool) (A : DiceForger D.C)

/-- A standard forger as an adversary: it computes the hash itself and asks the owner for signatures. -/
def adversary : Adversary D.C
  | none => .pure ([], [])
  | some (pk, _) => (through D.C det (fun q => .pure (D.H q)) (fun m ρ => Prog.ask (S := Api D.C) (.sign m ρ)) A pk).bind fun o => .pure (o.1, [o.2])

/-- If an owner deals the key and some party is honest, it wins as often as in the standard existential game. -/
theorem advantage_eq (dealt : D.dealt = true) (honest : ∃ i, D.corrupt ≠ some i) :
    (D.advantage false (adversary D det A) : ℝ) = (((scheme' D.C det).euf fun pk => dice (A pk)).eval D.H true).toReal := by
  have deal (k) : Quiet (S := Boxes D.C) (Group.deal (trio D.C) k) := Quiet.bind (Quiet.bind (Quiet.bits _) fun _ => Quiet.pure _) fun _ =>
    Quiet.bind (Quiet.vec (Quiet.vec (Quiet.bind (Quiet.bits _) fun _ => Quiet.pure _) _) _) fun _ => Quiet.pure _
  have run (o : Owner D.C) : (dice (adversary D det A (D.told (some o)))).sim (fun q s => dice (D.parties (some o) q s)) {} =
      (((dice (A o.pk)).sim (mid D.C det o.k o.pk) []).subst fun q => .pure (D.H q)).bind fun r =>
        .pure ((r.1.1, [r.1.2.getD []]), { signed := r.2 }) := by
    simp only [adversary, Scenario.told, Option.map, through, dice_bind, dice_lift, sim_bind, sim_subst, subst_sim, bind_assoc, dice, Comp.bind, Comp.sim]
    rw [show ({} : Memory D.C) = (fun l => { signed := l }) [] from rfl, sim_map _ fun q l => (mid D.C det o.k o.pk q l).subst fun q => .pure (D.H q), bind_assoc]
    · rfl
    · rintro (q | m) l
      · rfl
      · have sign (ρ) : (dice (D.C.sign' o.k o.pk m ρ)).subst (fun q => (.pure (D.H q) : Comp (Needs D.C).Q (Needs D.C).R _)) =
            .pure (withHash D.H (D.C.sign' o.k o.pk m ρ)) := subst_fixed _ (Rep3.E2E.Fixed.noCoin_sign _ _ _ _ _)
        cases det <;> simp [mid, dice_bind, pickRho, Prog.bits, Prog.ask, Scenario.parties, bind, pure, subst_bind, bind_assoc, Comp.bind, dice, Comp.sim,
          Comp.subst] <;> (try funext _) <;> erw [sign] <;>
          generalize withHash D.H _ = x <;> cases x <;> rfl
  have same : Same (dice (D.experiment false (adversary D det A))) (((scheme' D.C det).euf fun pk => dice (A pk)).subst fun q => .pure (D.H q)) := by
    rw [Scenario.experiment, Scenario.drawOwner, if_pos dealt, Scheme.euf, forge_mid, subst_bind]
    simp only [bind, pure]
    rw [dice_bind, dice_bind, bind_assoc]
    refine Same.bind (by exact .refl _) fun k => ?_
    rw [dice_bind, bind_assoc]
    refine .trans ((Same.refl _).bind fun sh => ?_) (deal _ _)
    simp only [dice, Comp.bind]
    rw [dice_bind, dice_sim, dice_sim, run, sim_bind, sim_subst, subst_bind]
    simp only [Comp.sim, sim_const, bind_assoc, Comp.bind, dice, subst_bind, subst_fixed D.H (Thr.Asm.noCoin_verify _ _ _ _), Comp.subst]
    refine (Same.refl _).bind fun r => congrArg Comp.pure (Bool.eq_iff_iff.2 ?_) ▸ .refl _
    obtain ⟨i, hi⟩ := honest
    have held : ((List.finRange _).any fun i => (D.holding (some ⟨k.1, k.2, sh⟩) { signed := r.2 } i).any fun h => [r.1.2.getD []].all fun σ =>
        withHash D.H (D.C.verifyBits' h.1 r.1.1 σ)) = withHash D.H (D.C.verifyBits' k.2 r.1.1 (r.1.2.getD [])) := by
      rw [Bool.eq_iff_iff, List.any_eq_true]
      exact ⟨fun ⟨a, _, h⟩ => by unfold Scenario.holding at h; split at h <;> simp_all, fun h => ⟨i, List.mem_finRange _, by simp [Scenario.holding, hi, h]⟩⟩
    rw [Bool.and_eq_true (withHash ..), @decide_eq_true_iff _ (_), Scenario.wins, held]
    have times : D.timesSigned { signed := r.2 } r.1.1 = r.2.countP (·.1 = r.1.1) := Nat.zero_add _
    simp [times, Group.singleUse, Group.complete, encoded]
    grind
  rw [Scenario.advantage, prob_eq, law_bind, law_simulate, same, run_subst, eval_eq_run]
  simp only [Comp.run]
  rw [run_const, PMF.bind_map]
  exact congrArg (fun p : PMF Bool => (p true).toReal) (PMF.bind_pure _)

/-- It makes no request and keeps the signing queries. -/
theorem adversary_bounded {qs} (h : ∀ pk, (dice (A pk)).Cost signs qs) : (adversary D det A).Bounded 0 qs := by
  have one (w : Call D.C → Bool) (v : Query ⊕ Bits → ℕ) (n) (hv : ∀ m ρ, (w (.sign m ρ)).toNat ≤ v (.inr m)) (h : ∀ pk, (dice (A pk)).Cost v n) (s) :
      (adversary D det A s).AtMost w n := by
    rcases s with _ | ⟨pk, _⟩
    · trivial
    · rw [dice_cost, adversary, through, dice_bind, dice_bind, dice_lift]
      refine (cost_map ..).2 ((cost_map ..).2 (cost_subst ?_ (h pk)))
      rintro (q | m)
      · exact .pure _ _
      · cases det
        exacts [.sample _ _ _ fun _ => cost_query.2 ⟨hv .., fun _ => .pure _ _⟩, cost_query.2 ⟨hv .., fun _ => .pure _ _⟩]
  exact fun s => ⟨one _ (fun _ => 0) _ (fun _ _ => le_rfl) (fun _ => cost_zero _) s, one _ _ _ (fun _ _ => le_rfl) h s⟩

end Rep3

namespace Shamir
open Faest.Shamir.E2E
variable (D : Scenario) (det : Bool) (A : DiceForger D.C)

/-- A standard forger as an adversary: it computes the hash itself and asks the owner for signatures. -/
def adversary : Adversary D.G
  | none => .pure ([], [])
  | some (pk, _) => (through D.C det (fun q => .pure (D.H q)) (fun m ρ => Prog.ask (S := Api D.G) (.sign m ρ)) A pk).bind fun o => .pure (o.1, [o.2])

/-- If an owner deals the key and some party is honest, it wins as often as in the standard existential game. -/
theorem advantage_eq (dealt : D.dealt = true) (honest : ∃ i, i ∉ D.corrupt) :
    (D.advantage false (adversary D det A) : ℝ) = (((scheme' D.C det).euf fun pk => dice (A pk)).eval D.H true).toReal := by
  have deal (k) : Quiet (S := Boxes D.G) (Group.deal D.G k) := Quiet.bind (Quiet.bind (Quiet.bits _) fun _ => Quiet.pure _) fun _ =>
    Quiet.bind (Quiet.vec (Quiet.vec (Quiet.bind (Quiet.bits _) fun _ => Quiet.pure _) _) _) fun _ => Quiet.pure _
  have run (o : Owner D.G) : (dice (adversary D det A (D.told (some o)))).sim (fun q s => dice (D.parties (some o) q s)) {} =
      (((dice (A o.pk)).sim (mid D.C det o.k o.pk) []).subst fun q => .pure (D.H q)).bind fun r =>
        .pure ((r.1.1, [r.1.2.getD []]), { signed := r.2 }) := by
    simp only [adversary, Scenario.told, Option.map, through, dice_bind, dice_lift, sim_bind, sim_subst, subst_sim, bind_assoc, dice, Comp.bind, Comp.sim]
    rw [show ({} : Memory D.G) = (fun l => { signed := l }) [] from rfl, sim_map _ fun q l => (mid D.C det o.k o.pk q l).subst fun q => .pure (D.H q), bind_assoc]
    · rfl
    · rintro (q | m) l
      · rfl
      · have sign (ρ) : (dice (D.C.sign' o.k o.pk m ρ)).subst (fun q => (.pure (D.H q) : Comp (Needs D.G).Q (Needs D.G).R _)) =
            .pure (withHash D.H (D.C.sign' o.k o.pk m ρ)) := subst_fixed _ (Rep3.E2E.Fixed.noCoin_sign _ _ _ _ _)
        cases det <;> simp [mid, dice_bind, pickRho, Prog.bits, Prog.ask, Scenario.parties, bind, pure, subst_bind, bind_assoc, Comp.bind, dice, Comp.sim,
          Comp.subst] <;> (try funext _) <;> erw [sign] <;>
          generalize withHash D.H _ = x <;> cases x <;> rfl
  have same : Same (dice (D.experiment false (adversary D det A))) (((scheme' D.C det).euf fun pk => dice (A pk)).subst fun q => .pure (D.H q)) := by
    rw [Scenario.experiment, Scenario.drawOwner, if_pos dealt, Scheme.euf, forge_mid, subst_bind]
    simp only [bind, pure]
    rw [dice_bind, dice_bind, bind_assoc]
    refine Same.bind (by exact .refl _) fun k => ?_
    rw [dice_bind, bind_assoc]
    refine .trans ((Same.refl _).bind fun sh => ?_) (deal _ _)
    simp only [dice, Comp.bind]
    rw [dice_bind, dice_sim, dice_sim, run, sim_bind, sim_subst, subst_bind]
    simp only [Comp.sim, sim_const, bind_assoc, Comp.bind, dice, subst_bind, subst_fixed D.H (Thr.Asm.noCoin_verify _ _ _ _), Comp.subst]
    refine (Same.refl _).bind fun r => congrArg Comp.pure (Bool.eq_iff_iff.2 ?_) ▸ .refl _
    obtain ⟨i, hi⟩ := honest
    have held : ((List.finRange _).any fun i => (D.holding (some ⟨k.1, k.2, sh⟩) { signed := r.2 } i).any fun h => [r.1.2.getD []].all fun σ =>
        withHash D.H (D.C.verifyBits' h.1 r.1.1 σ)) = withHash D.H (D.C.verifyBits' k.2 r.1.1 (r.1.2.getD [])) := by
      rw [Bool.eq_iff_iff, List.any_eq_true]
      exact ⟨fun ⟨a, _, h⟩ => by unfold Scenario.holding at h; split at h <;> simp_all, fun h => ⟨i, List.mem_finRange _, by simp [Scenario.holding, hi, h]⟩⟩
    rw [Bool.and_eq_true (withHash ..), @decide_eq_true_iff _ (_), Scenario.wins, held]
    have times : D.timesSigned { signed := r.2 } r.1.1 = r.2.countP (·.1 = r.1.1) := Nat.zero_add _
    simp [times, Group.singleUse, Group.complete, encoded]
    grind
  rw [Scenario.advantage, prob_eq, law_bind, law_simulate, same, run_subst, eval_eq_run]
  simp only [Comp.run]
  rw [run_const, PMF.bind_map]
  exact congrArg (fun p : PMF Bool => (p true).toReal) (PMF.bind_pure _)

/-- It makes no request and keeps the signing queries. -/
theorem adversary_bounded {qs} (h : ∀ pk, (dice (A pk)).Cost signs qs) : (adversary D det A).Bounded 0 qs := by
  have one (w : Call D.G → Bool) (v : Query ⊕ Bits → ℕ) (n) (hv : ∀ m ρ, (w (.sign m ρ)).toNat ≤ v (.inr m)) (h : ∀ pk, (dice (A pk)).Cost v n) (s) :
      (adversary D det A s).AtMost w n := by
    rcases s with _ | ⟨pk, _⟩
    · trivial
    · rw [dice_cost, adversary, through, dice_bind, dice_bind, dice_lift]
      refine (cost_map ..).2 ((cost_map ..).2 (cost_subst ?_ (h pk)))
      rintro (q | m)
      · exact .pure _ _
      · cases det
        exacts [.sample _ _ _ fun _ => cost_query.2 ⟨hv .., fun _ => .pure _ _⟩, cost_query.2 ⟨hv .., fun _ => .pure _ _⟩]
  exact fun s => ⟨one _ (fun _ => 0) _ (fun _ _ => le_rfl) (fun _ => cost_zero _) s, one _ _ _ (fun _ _ => le_rfl) h s⟩

end Shamir

end Games.N000006
