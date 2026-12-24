import NodeHiding.NodeSeededDraws
import NodeHiding.HostCut
/-! seeded_ops on operations, at the node. -/
open Classical
noncomputable section
namespace NodeHiding.HidingResults
open Reproofs Law MaskedHiding Adv NodeHiding
variable {K F Id Rt Pf Dt Z As : Type} [Field K] [Field F] [Algebra K F] [CharP F 2] [Finite K] [Finite F] [Finite Z]
  (S : Setup K F) (hZ : Nat.card Z = 2 ^ 256) {N : NodeFormat K F Id Rt Pf Dt Z As 8} (h : N.ZSC S)
  {Ω P V Rq Rq' Nm X Str Wd Dg Seed Sd Os Tb Key I J : Type}
  (R : Rows X Str Wd Dg Seed Sd Os Tb Key (Pads K F 8) (Dr (Mask K F) (Fin n0) K 55 8) 8)
  [Finite Nm] [Finite X] [Finite Str] [Finite Wd] [Nonempty Wd] [Finite Dg] [Finite Seed] [Nonempty Seed]
  [Finite Sd] [Nonempty Sd] [Finite Os] [Finite Tb] [Finite Key] [Nonempty Key] [Finite I] [Finite J]
  (dec : X → (Id × Rt) × Inp Id Rt F Pf Dt)
include hZ h

/-- σ: id and root of a class; c b q: the class of the last step of request q on side b -/
theorem seeded_ops_classes (G : OpGame Ω P V Rq Rq' _ _ Nm Str Os X I J) (σ : I → Id × Rt) (c : Bool → Rq' → I × J) (Q : ℕ) :
    let T := (N.node S).two
    let att := fun x => T.att (dec x).1 (dec x).2
    let res := fun q => T.res (dec (G.inp q)).1
    let g := G.side res 8
    (∀ q, σ (G.cls q).1 = (dec (G.inp q)).1 ∧ N.R.Valid (dec (G.inp q)).1 (dec (G.inp q)).2) →
    (∀ b q', (G.op b q').Last fun q => G.cls q = c b q') → (∀ q, σ (c true q).1 = σ (c false q).1) →
    (∀ ω, (G.A ω).Always (fun q' q => (c false q' = c false q ↔ c true q' = c true q) ∧
      (N.R.slots (σ (c false q).1).1 ≠ [] → ((c false q').1 = (c false q).1 ↔ (c true q').1 = (c true q).1))) []) →
    (∀ b ω, ((g b).A ω).Reqs Q) → (∀ ω, ∃ n, (G.A ω).Reqs n) →
    adv ((g false).real R att) ((g true).real R att)
      ≤ ε Q + ∑ b, (G.fail res R att b + (g b).prfs R att + ((g b).col R att + G.col res R att b)) := by
  intro T att res g hv hl hσ hp hQ hA
  let o : ∀ b, Ops (g b) (fun x => N.R.Valid (dec x).1 (dec x).2) (fun x => (dec x).1) (fun i : I × Fin 8 => σ i.1)
      (fun ω => steps (fun q => T.res (σ (c false q).1)) (List.finRange 8) (seenA (G.A ω)))
      fun q => (((c b q.1).1, q.2), (c b q.1).2) := fun b =>
    ⟨fun ω => mapR (fun q => ⟨q, (hv q.1).2⟩) (host res (List.finRange 8) (G.op b) (cutA (G.A ω))),
      fun q => (((G.cls q.1).1, q.2), (G.cls q.1).2), fun ω => by refine Runs.map _ ?_; exact host_cut _ _ _ _,
      fun ω => (host_seen _ _ _ _ (fun q' => (hl b q').mono fun q e => ⟨by
        simp only [res, ← (hv q).1, e]; cases b <;> simp only [hσ], fun i => by simp only [e]⟩) _).map _,
      fun q => (hv q.1).1⟩
  refine (seeded_ops_node S hZ h R dec g rfl rfl _ _ _ o Q (fun q => hσ q.1)
    (fun ω => always_mono (fun x y a => ?_) _ _ (steps_always _ _ _ (fun q => by simp) _ [] [] (by simp)
      ((seenA_ok _ _).2 _ (hp ω)))) (fun b ω => ((o b).cut ω).reqs Q (hQ b ω))
    fun ω => (hA ω).elim fun n a => ⟨_, steps_reqs _ _ _ n ((seenA_ok (fun _ _ => True) _).1 n a)⟩).trans
    (add_le_add le_rfl (Finset.sum_le_sum fun b _ => add_le_add (add_le_add ?_ le_rfl) (add_le_add le_rfl ?_)))
  · have := a.1
    simp only [Prod.ext_iff] at this ⊢
    exact ⟨by tauto, fun s => by rw [a.2 s]⟩
  · exact E_mono _ fun ω => Pr_le _ fun F e => (mapR_eval _ _ _ _).1.symm.trans e
  · refine E_mono _ fun ω => Pr_le _ fun F ⟨q, m, q', m', e⟩ => ?_
    rw [(mapR_eval _ _ _ _).2, List.mem_map] at m m'
    obtain ⟨q, m, rfl⟩ := m
    obtain ⟨q', m', rfl⟩ := m'
    refine ⟨q, m, q', m', fun a => e ⟨?_, ?_⟩⟩
    · rw [Prod.mk.injEq, a.1]; simp only [o, Prod.ext_iff]; tauto
    · rw [Prod.mk.injEq, a.2]; simp only [o, Prod.ext_iff]; rfl
end NodeHiding.HidingResults
