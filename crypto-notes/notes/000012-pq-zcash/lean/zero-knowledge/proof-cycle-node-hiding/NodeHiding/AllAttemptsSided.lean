import NodeHiding.SingleChanceHop
import NodeHiding.NodeBounds
import NodeHiding.NodeBoundInstances
import NodeHiding.AttemptStopChance
/-! seeded_ops with strings by side; an instance with a secret; a test of the tail bound. -/
open Classical
noncomputable section
namespace NodeHiding.HidingResults
open Reproofs Law MaskedHiding Adv NodeHiding
section
variable {K F Id Rt Pf Dt Z As : Type} [Field K] [Field F] [Algebra K F] [CharP F 2] [Finite K] [Finite F] [Finite Z]
  (S : Setup K F) (hZ : Nat.card Z = 2 ^ 256) {N : NodeFormat K F Id Rt Pf Dt Z As 8} (h : N.ZSC S)
  {Ω P V Rq Rq' Nm X Y Str Wd Dg Seed Sd Os Tb Key I J : Type}
  (R : Rows X Str Wd Dg Seed Sd Os Tb Key (Pads K F 8) (Dr (Mask K F) (Fin n0) K 55 8) 8) {pub : X → Y}
  (hs : R.Secret pub) [Finite Nm] [Finite X] [Finite Y] [Finite Str] [Finite Wd] [Nonempty Wd] [Finite Dg]
  [Finite Seed] [Nonempty Seed] [Finite Sd] [Nonempty Sd] [Finite Os] [Finite Tb] [Finite Key] [Nonempty Key]
  [Finite I] [Finite J] (dec : X → (Id × Rt) × Inp Id Rt F Pf Dt)
include hZ h hs

/-- each step carries its own strings, so they differ by side; the point does not read the secret (hp) -/
theorem seeded_ops_sided (hp : ∀ x x', pub x = pub x' → N.R.pt (dec x).1 (dec x).2 = N.R.pt (dec x').1 (dec x').2)
    (G : OpGame Ω P V Rq Rq' _ _ Nm Str Os X I J) (σ : I → Id × Rt) (c : Bool → Rq' → I × J) (Q : ℕ) {prf col : ℝ} :
    let T := (N.node S).two
    let att := fun x => T.att (dec x).1 (dec x).2
    let res := fun q => T.res (dec (G.inp q)).1
    let g := G.side res 8
    (∀ q, σ (G.cls q).1 = (dec (G.inp q)).1 ∧ N.R.Valid (dec (G.inp q)).1 (dec (G.inp q)).2) →
    (∀ b q', (G.op b q').Last fun q => G.cls q = c b q') → (∀ q, σ (c true q).1 = σ (c false q).1) →
    (∀ ω, (G.A ω).Always (fun q' q => (c false q' = c false q ↔ c true q' = c true q) ∧
      (N.R.slots (σ (c false q).1).1 ≠ [] → ((c false q').1 = (c false q).1 ↔ (c true q').1 = (c true q).1))) []) →
    (∀ b ω, ((g b).A ω).Reqs Q) → (∀ ω, ∃ n, (G.A ω).Reqs n) →
    (∀ b, (g b).prfs R att ≤ prf ∧ (g b).col1 R pub att + G.col' R pub att res b ≤ col) →
    adv ((g false).real R att) ((g true).real R att)
      ≤ ε Q + G.fail' R pub att res false + G.fail' R pub att res true + 2 * (prf + col) := by
  intro T att res g hv hl hσ ha hQ hA ht
  obtain ⟨L₂, ok⟩ := wi_two_levels (words_card S) hZ (Nat.card_fin _) _ (node_premises S h)
  let A := fun ω => steps (fun q => T.res (σ (c false q).1)) (List.finRange 8) (seenA (G.A ω))
  have s := fun b => (g b).opsB R pub T ok (by unfold δ; positivity) (by unfold δ; positivity)
    (fun s => N.R.slots s.1 ≠ [])
    (fun s i d _ c => (if_pos (not_not.mp c)).trans (congrArg _ (if_pos (not_not.mp c)).symm)) dec hp
    (fun s c => ⟨_, if_pos (not_not.mp c)⟩) (fun i : I × Fin 8 => σ i.1) (fun q => (((G.cls q.1).1, q.2), (G.cls q.1).2))
    (fun q => ⟨(hv q.1).1.symm, (hv q.1).2⟩) A (fun q => (((c b q.1).1, q.2), (c b q.1).2)) _
    (fun ω => host_cut res _ (G.op b) (G.A ω))
    (fun ω => host_seen _ _ _ _ (fun q' => (hl b q').mono fun q e => ⟨by
      simp only [res, ← (hv q).1, e]; cases b <;> simp only [hσ], fun i => by simp only [e]⟩) _)
    (fun q' q => ¬ (((g b).equal R q' = (g b).equal R q ↔ G.cls q'.1 = G.cls q.1) ∧
      ((g b).alike' R pub q' = (g b).alike' R pub q ↔ (G.cls q'.1).1 = (G.cls q.1).1)))
    (fun q' q n => ⟨by rw [Prod.mk.injEq, (not_not.mp n).1]; simp only [Prod.ext_iff]; tauto,
      by rw [Prod.mk.injEq, (not_not.mp n).2]; simp only [Prod.ext_iff]; rfl⟩) (hQ b)
    fun ω => (hA ω).elim fun n a => ⟨_, steps_reqs _ _ _ n ((seenA_ok (fun _ _ => True) _).1 n a)⟩
  have a := s false
  have b := s true
  simp only [hσ] at b
  simp only [fun ω => lz2_pat (g false).h (fun q : Rq' × Fin 8 => N.R.slots (σ (c false q.1).1).1 ≠ [])
    (fun q => ((c false q.1).1, q.2)) (fun q => (((c false q.1).1, q.2), (c false q.1).2))
    (fun q => ((c true q.1).1, q.2)) (fun q => (((c true q.1).1, q.2), (c true q.1).2))
    (fun q => (N.node S).R.L₁ (σ (c false q.1).1)) (fun q => L₂ (σ (c false q.1).1)) (A ω) [] [] (by simp)
    (always_mono (fun x y a => by
      have := a.1
      simp only [Prod.ext_iff] at this ⊢
      exact ⟨by tauto, fun s => by rw [a.2 s]⟩) _ _
      (steps_always _ _ _ (fun q => by simp) _ [] [] (by simp) ((seenA_ok _ _).2 _ (ha ω))))] at a
  have i : adv ((g false).fresh' R pub att) ((g true).fresh' R pub att) ≤ (_ + G.fail' R pub att res false
      + G.col' R pub att res false) + (_ + G.fail' R pub att res true + G.col' R pub att res true) :=
    (adv_tr _ _ _).trans (add_le_add a ((adv_comm _ _).trans_le b))
  have d := (g false).seed_hop1 R att hs
  have e := (g true).seed_hop1 R att hs
  have f := adv_three ((g false).real R att) ((g true).real R att) ((g false).fresh' R pub att) ((g true).fresh' R pub att)
  rw [show ε Q = √(2 * (Q * (δ + n0 * δ))) by unfold ε; ring_nf, ← two_sqrt]
  linarith [(ht false).1, (ht false).2, (ht true).1, (ht true).2]
end

/-- Secret and hp hold with a secret that matters: the toy's data under one child, if the fold's coins read
only the children and the masks read the data -/
theorem secret_instance {K F Z Str Wd Seed Sd Os Key D₁ D₂ : Type} [Field K] [Field F] [Algebra K F] {e cap : ℕ}
    (b) (R₀ : Reg K F Bool K F (K × K) Z e) (hn h) (hG : ∀ st l d d', R₀.G st (l, d) = R₀.G st (l, d'))
    (R : Rows (K × K) Str Wd Unit Seed Sd Os (K × K) Key D₁ D₂ cap) (ht : ∀ x d, R.tb x d = x) (o) :
    let N := Toy.node b R₀ hn h
    R.Secret (fun _ => ()) ∧ (∀ x x', N.R.pt (true, o.root) ([o], x) = N.R.pt (true, o.root) ([o], x')) ∧
      (N.R.Check o → ∀ x, N.R.Valid (true, o.root) ([o], x)) :=
  ⟨⟨fun _ _ _ => rfl, fun x x' d _ e => by rwa [ht, ht] at e⟩, fun x x' => funext fun d => by
      simp only [Reg.pt, Reg.fold, Reg.foldG, Toy.node, Toy.reg, hG _ _ x x'],
    fun c _ => ⟨trivial, .cons ⟨trivial, c⟩ .nil, rfl⟩⟩

/-- the first term of the tail bound is met -/
theorem stops_bound_tail_low {K F : Type} [Field K] [Field F] [Finite K] [Finite F] (hK : Nat.card K = 2 ^ 64)
    {n : ℕ} (wd : F ≃ (Fin 3 → K)) (i₀ : Fin n) : ((unif (Fin n → F)).Pr fun r => wd (r i₀) 2 = 0) = 1 / 2 ^ 64 := by
  rw [Pr_coord i₀ fun a => wd a 2 = 0, Pr_equiv wd fun a => a 2 = 0, Pr_coord 2 fun a : K => a = 0, MaskedHiding.Pr_eq, hK]
  norm_num
end NodeHiding.HidingResults
