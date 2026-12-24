import NodeHiding.SingleChanceHop
import NodeHiding.NodeBounds
/-! The seeded swap and the sharing bounds for steps of up to 8 attempts, strings by side, a branch secret outside in, col one chance. -/
open Classical
noncomputable section
namespace NodeHiding.HidingResults
open Reproofs Law MaskedHiding Adv NodeHiding
variable {K F Id Rt Pf Dt Z As : Type} [Field K] [Field F] [Algebra K F] [CharP F 2] [Finite K] [Finite F] [Finite Z]
  (S : Setup K F) (hZ : Nat.card Z = 2 ^ 256) {N : NodeFormat K F Id Rt Pf Dt Z As 8} (h : N.ZSC S)
  {Ω P V Rq Nm X Y Str Wd Dg Seed Sd Os Tb Key : Type}
  (R : Rows X Str Wd Dg Seed Sd Os Tb Key (Pads K F 8) (Dr (Mask K F) (Fin n0) K 55 8) 8) {pub : X → Y}
  (hs : R.Secret pub) [Finite Nm] [Finite X] [Finite Y] [Finite Str] [Finite Wd] [Nonempty Wd] [Finite Dg]
  [Finite Seed] [Nonempty Seed] [Finite Sd] [Nonempty Sd] [Finite Os] [Finite Tb] [Finite Key] [Nonempty Key]
  (dec : X → (Id × Rt) × Inp Id Rt F Pf Dt)
include hZ h hs

theorem seeded_swap_sided (hp : ∀ x x', pub x = pub x' → N.R.pt (dec x).1 (dec x).2 = N.R.pt (dec x').1 (dec x').2)
    (a : Asker Ω P V Rq _ Nm Str Os X) (raw : Bool → Rq → Str × Str) (st : Rq → Id × Rt) (Q : ℕ) {prf col : ℝ} :
    let T := (N.node S).two
    let att := fun x => T.att (dec x).1 (dec x).2
    let g := a.side' raw (fun q => T.res (st q)) 8
    (∀ b q, (dec (a.inp b q)).1 = st q ∧ N.R.Valid (st q) (dec (a.inp b q)).2) →
    (∀ ω, (a.A ω).Always (fun q' q =>
      ((g false).equal R (q', 0) = (g false).equal R (q, 0) ↔ (g true).equal R (q', 0) = (g true).equal R (q, 0)) ∧
      (N.R.slots (st q).1 ≠ [] → ((g false).alike' R pub (q', 0) = (g false).alike' R pub (q, 0) ↔
        (g true).alike' R pub (q', 0) = (g true).alike' R pub (q, 0)))) []) →
    (∀ ω, ((g false).A ω).Reqs Q) → (∀ b, (g b).prfs R att ≤ prf ∧ (g b).col1 R pub att ≤ col) →
    adv ((g false).real R att) ((g true).real R att) ≤ ε Q + 2 * (prf + col) := by
  intro T att g hv hA hQ ht
  obtain ⟨L₂, ok⟩ := wi_two_levels (words_card S) hZ (Nat.card_fin _) _ (node_premises S h)
  have s := fun b ω => (g b).tabB R pub T ok (by unfold δ; positivity) (by unfold δ; positivity)
    (fun s => N.R.slots s.1 ≠ [])
    (fun s i d _ c => (if_pos (not_not.mp c)).trans (congrArg _ (if_pos (not_not.mp c)).symm)) dec hp (fun q => st q.1)
    (fun q => ⟨(hv b q.1).1, by have := hv b q.1; rw [← this.1] at this; exact this.2⟩) _ Q (hQ ω)
  have c : adv ((g false).fresh' R pub att) ((g true).fresh' R pub att) ≤ √(2 * (Q * (δ + n0 * δ))) := by
    refine (adv_bind' _ _ _).trans (E_le _ fun ω => adv_two (s false ω) ?_)
    rw [lz2_pat _ _ _ _ (fun q => ((g true).alike' R pub q, q.2)) (fun q => ((g true).equal R q, q.2)) _ _
      ((g false).A ω) [] []
      (by simp) (always_mono (fun x y c => ?_) _ _ (steps_always _ _ _ (fun q => by simp) _ [] [] (by simp) (hA ω)))]
    · exact s true ω
    · simp only [Prod.mk.injEq]
      exact ⟨and_congr c.1 Iff.rfl, fun e => and_congr (c.2 e) Iff.rfl⟩
  have d := (g false).seed_hop1 R att hs
  have e := (g true).seed_hop1 R att hs
  have f := adv_three ((g false).real R att) ((g true).real R att) ((g false).fresh' R pub att) ((g true).fresh' R pub att)
  rw [show ε Q = √(2 * (Q * (δ + n0 * δ))) by unfold ε; ring_nf]
  linarith [(ht false).1, (ht false).2, (ht true).1, (ht true).2]

omit h in
/-- any attempts of two fixed requests share acc, or κ (so all bytes) -/
theorem seeded_share_sided (hF : Nat.card F = 2 ^ 192) (g : Side Ω P V Rq _ Nm Str Os X 8) (q₁ q₂ : Rq) :
    let att := fun x => (N.node S).two.att (dec x).1 (dec x).2
    let i := (dec (g.inp q₂)).1.1
    (g.alike' R pub q₁ ≠ g.alike' R pub q₂ ∧ N.R.slots i ≠ [] ∧ 0 < N.R.n i ∧
      ∀ ω, g.A ω = .req q₁ fun r₁ => .req q₂ fun r₂ => .done (decide (r₂.1 = r₁.1))) ∨
    (g.equal R q₁ ≠ g.equal R q₂ ∧
      ∀ ω, g.A ω = .req q₁ fun r₁ => .req q₂ fun r₂ => .done (decide (r₂.2.1 = r₁.2.1))) →
    (g.real R att).w true ≤ 1 / 2 ^ 128 + g.prfs R att + g.col1 R pub att := by
  intro att i c
  have a := (le_abs_self _).trans (g.seed_hop1 R att hs)
  suffices (g.fresh' R pub att).w true ≤ 1 / 2 ^ 128 by linarith
  rcases c with ⟨n, s, p, hA⟩ | ⟨n, hA⟩ <;> simp only [Side.fresh', hA, eval, bind_const, w_map, decide_eq_true_eq]
  · rw [Pr_prod']
    refine E_le _ fun G => Pr_two (fun e => n (congrArg Prod.fst e))
      (fun d e => (att (g.inp q₂) d (G _)).1 = (att (g.inp q₁) e (G _)).1) fun e => ?_
    generalize (att (g.inp q₁) e _).1 = a
    have := seeded_share_mass _ (by simpa only [δ, one_div] using (fold_point_close (words_card S) hZ N.R _ (dec (g.inp q₂)).2 s).1)
      (by rw [Nat.card_fun, hF, Nat.card_fin]; exact le_self_pow₀ (by norm_num) p.ne') fun j : Fin (N.R.n i) => a.1 j
    refine le_trans ?_ this
    unfold Pr; rw [E_map]
    exact Pr_le _ fun d (e : N.R.acc _ _ = a) => by rw [← e, Reg.acc, if_neg s]; rfl
  · rw [Pr_prod]
    refine E_le _ fun G => Pr_two (fun e => n (congrArg Prod.fst e))
      (fun d e : Dr (Mask K F) (Fin n0) K 55 8 => d.2.1 = e.2.1) fun e => ?_
    refine ((Pr_snd fun w : _ × (Fin n0 → Fin 8 → K) => w.1 = e.2.1).trans
      ((Pr_fst fun w => w = e.2.1).trans (Pr_eq _))).trans_le ?_
    rw [Nat.card_fun, words_card S, Nat.card_fin, one_div, ← pow_mul]
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by norm_num))
end NodeHiding.HidingResults
