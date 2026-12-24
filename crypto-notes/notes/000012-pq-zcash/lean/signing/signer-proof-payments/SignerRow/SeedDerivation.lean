import SignerRow.IdealCipherStep
/-! SEEDS: ask and all secrets of a device are KM(seed; .), KM a random function that A may call. The hop costs N q / |seeds| + N^2 / |seeds|. -/
open Finset Classical Function
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq Leaf.instDecidableEqD TowerProofs.BlakeCipher.finK
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
namespace TowerProofs.SqueezeOracle
open TowerProofs.CosetLeafHiding Leaf TowerField Sq
open BlakeCipher (ρ rho1)
attribute [local irreducible] fK fD
/-- GmP with calls of KM (one call shows all values under a seed); a leak shows the seed -/
inductive GmK (ι Se X Rq Rl α : Type) : Type
  | ret (a : α)
  | ask (q : Qy) (k : En → GmK ι Se X Rq Rl α)
  | sign (i : ι) (r : Rq) (k : Rl → GmK ι Se X Rq Rl α)
  | km (s : Se) (k : X → GmK ι Se X Rq Rl α)
  | leak (i : ι) (k : Se → GmK ι Se X Rq Rl α)
variable {Key Tk Rq Rl Sd Se X ι α : Type} {IM J : Rq → Type}
namespace GmK
/-- a calls of the cipher, n requests, q calls of KM -/
inductive Bd : GmK ι Se X Rq Rl α → ℕ → ℕ → ℕ → Prop
  | ret {x a n q} : Bd (.ret x) a n q
  | ask {z k a n q} : (∀ e, Bd (k e) a n q) → Bd (.ask z k) (a + 1) n q
  | sign {i r k a n q} : (∀ l, Bd (k l) a n q) → Bd (.sign i r k) a (n + 1) q
  | km {s k a n q} : (∀ l, Bd (k l) a n q) → Bd (.km s k) a n (q + 1)
  | leak {i k a n q} : (∀ x, Bd (k x) a n q) → Bd (.leak i k) a n q
variable (se : ι → Se)
/-- KM answered from H; at a leak H takes the device's values (in the real game it has them already) -/
noncomputable def tr : GmK ι Se X Rq Rl α → (Se → X) → GmP ι X Rq Rl α
  | .ret a, _ => .ret a
  | .ask z k, H => .ask z fun e => tr (k e) H
  | .sign i r k, H => .sign i r fun l => tr (k l) H
  | .km s k, H => tr (k (H s)) H
  | .leak i k, H => .leak i fun y => tr (k (se i)) (update H (se i) y)
theorem Bd.tr {A : GmK ι Se X Rq Rl α} {a n q} (h : A.Bd a n q) : ∀ H, (tr se A H).Bd a n := by
  induction h with
  | ret => exact fun _ => .ret
  | ask _ ih => exact fun _ => .ask fun _ => ih ..
  | sign _ ih => exact fun _ => .sign fun _ => ih ..
  | km _ ih => exact fun _ => ih ..
  | leak _ ih => exact fun _ => .leak fun _ => ih ..
variable (an : Qy → En) (sg : ι → Rq → Rl) (x : ι → X) (i : ι)
/-- the calls of KM before device i is leaked -/
noncomputable def qs : GmK ι Se X Rq Rl α → (Se → X) → List Se
  | .ret _, _ => []
  | .ask z k, H => qs (k (an z)) H
  | .sign j r k, H => qs (k (sg j r)) H
  | .km s k, H => s :: qs (k (H s)) H
  | .leak j k, H => if j = i then [] else qs (k (se j)) (update H (se j) (x j))
variable {se an sg x i}
theorem qs_ok {A : GmK ι Se X Rq Rl α} {a n q} (h : A.Bd a n q) (s) : ∀ H, qs (update se i s) an sg x i A H = qs se an sg x i A H ∧ (qs se an sg x i A H).length ≤ q := by
  induction h with
  | ret => exact fun _ => ⟨rfl, Nat.zero_le _⟩
  | ask _ ih | sign _ ih => exact fun _ => ih ..
  | km _ ih => exact fun _ => (ih ..).imp (congrArg _) Nat.succ_le_succ
  | leak _ ih => intro H; simp only [qs]; split; exact ⟨rfl, Nat.zero_le _⟩; rw [update_of_ne ‹_›]; exact ih ..
end GmK
variable [∀ r, DecidableEq (IM r)] [∀ r, DecidableEq (J r)] [∀ r, Fintype (IM r)] [∀ r, Fintype (J r)] [Fintype Sd] [Nonempty Sd] [Fintype Key] [Nonempty Key] [Fintype ι] [Fintype Rq] [Fintype Se] [Nonempty Se] {S : Sgn Key Rq Rl IM J Sd}
theorem tr_eq {se : ι → Se} {x ω} (A : GmK ι Se _ Rq Rl α) : ∀ H H' R L D0 D, (∀ s, (∀ i ∉ L, se i ≠ s) → H s = H' s) → (∀ i ∉ L, se i ∉ A.qs se ((SC.cip ff).ans ω) (fun j r => (fwd (S.run (x j).1 r ((x j).2 r))).run ((SC.cip ff).ans ω)) x i H) →
    let P := fun H => S.gameP x (A.tr se H) R L D0; (P H).run ((SC.cip ff).ans ω) = (P H').run ((SC.cip ff).ans ω) ∧ (SC.cip ff).log ω (P H) D = (SC.cip ff).log ω (P H') D := by
  induction A with
  | ret => exact fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩
  | ask _ _ ih => exact fun _ _ _ _ _ _ => ih _ _ _ _ _ _ _
  | sign _ _ _ ih => intro H H' R L D0 D u v; simp only [GmK.tr, Sgn.gameP, run_bnd, Ideal.log_bnd]; exact ih _ _ _ _ _ _ _ u v
  | km s k ih => intro H H' R L D0 D u v; simp only [GmK.tr]; rw [← u s fun i m e => v i m (e ▸ .head _)]; exact ih _ _ _ _ _ _ _ u fun i m y => v i m (.tail _ y)
  | leak j k ih =>
    refine fun H H' R L D0 D u v => ih _ _ _ _ _ _ _ (fun s w => ?_) fun i m => by have := v i (m <| .tail _ ·); rwa [GmK.qs, if_neg fun e : j = i => m (e ▸ .head _)] at this
    rw [update_apply, update_apply]; exact if_ctx_congr Iff.rfl (fun _ => rfl) fun n => u s fun i m => if e : i = j then e ▸ Ne.symm n else w i (List.not_mem_cons_of_ne_of_not_mem e m)
theorem pr_in {l : List Se} {q} (h : l.length ≤ q) : pr (· ∈ l) ≤ q / Fintype.card Se :=
  div_le_div_of_nonneg_right (Nat.cast_le.2 ((card_le_card fun _ m => by simpa using m).trans ((List.toFinset_card_le _).trans h))) (by positivity)
attribute [local irreducible] pr Sgn.gameP OP.run Ideal.log GmK.tr GmK.qs in
/-- THE HOP: E = any event on keys, result and log -/
theorem seeds (F : Key → Tk) (E : (ι → Key × (Rq → Sd)) → _ → _ → Prop) {A : (ι → Tk) → GmK ι Se _ Rq Rl α} {a n q} (h : ∀ e, (A e).Bd a n q) {β : ℝ} : let I := SC.cip ff
    let W := fun se H x ω => let P := S.gameP x ((A fun j => F (x j).1).tr se H) [] [] ∅; E x (P.run (I.ans ω)) (I.log ω P ∅)
    (∀ se H, pr (fun z : _ × Cw => W se H z.1 z.2) ≤ β) → pr (fun z : (ι → Se) × (Se → _) × Cw => W z.1 z.2.1 (z.2.1 ∘ z.1) z.2.2) ≤ β + Fintype.card ι * ((Fintype.card ι + q) / Fintype.card Se) := by
  intro I W g
  let B := fun (se : ι → Se) (z : (Se → _) × (ι → Key × (Rq → Sd)) × Cw) => ∃ i, se i ∈ ({j | j ≠ i} : Finset ι).toList.map se ++ (A fun j => F (z.2.1 j).1).qs se (I.ans z.2.2) (fun j r => (fwd (S.run (z.2.1 j).1 r ((z.2.1 j).2 r))).run (I.ans z.2.2)) z.2.1 i z.1
  refine le_trans ((pr_avg _).trans_le ((av_le fun se => ?_).trans (pr_avg fun z => W z.1 z.2.1 z.2.2.1 z.2.2.2 ∨ B z.1 z.2).ge)) ((pr_or fun _ => id).trans (add_le_add ?_ (pr_any fun i => pr_upd i fun se => ?_)))
  · by_cases c : Injective se; swap
    · obtain ⟨i, j, e, d⟩ := not_injective_iff.1 c
      exact (pr_le_one _).trans (le_trans (by rw [pr_eq, if_pos trivial, av_const]) (pr_mono (p := fun _ => True) fun _ _ => .inr ⟨j, List.mem_append_left _ (List.mem_map.2 ⟨i, by simpa using d, e⟩)⟩))
    let e : (Se → Key × (Rq → Sd)) × (ι → Key × (Rq → Sd)) × Cw ≃ _ := Involutive.toPerm (fun z => (extend se z.2.1 z.1, z.1 ∘ se, z.2.2)) fun z => Prod.ext (funext fun s => by
      by_cases y : ∃ i, se i = s; (obtain ⟨i, rfl⟩ := y; exact c.extend_apply ..); exact (extend_apply' _ _ _ y).trans (extend_apply' _ _ _ y)) (Prod.ext (extend_comp c ..) rfl)
    refine le_trans (le_of_eq ?_) ((pr_equiv e fun z => W se z.1 (z.1 ∘ se) z.2.2).ge.trans (pr_mono fun z w => or_iff_not_imp_right.2 fun b => ?_))
    · rw [pr_avg, pr_avg]; exact congrArg av (funext fun H => ((pr_avg fun z : _ × Cw => W se H (H ∘ se) z.2).trans (av_const (pr (W se H (H ∘ se))))).symm)
    · have := tr_eq (A fun j => F (z.2.1 j).1) z.1 (extend se z.2.1 z.1) [] [] ∅ ∅ (fun s u => (extend_apply' _ _ _ fun ⟨i, y⟩ => u i nofun y).symm) fun i _ m => b ⟨i, List.mem_append_right _ m⟩
      change W se (extend se z.2.1 z.1) (extend se z.2.1 z.1 ∘ se) z.2.2 at w; rw [extend_comp c] at w; simp only [W] at w ⊢; exact this.1 ▸ this.2 ▸ w
  · have := (pr_nonneg _).trans (g (Classical.arbitrary _) (Classical.arbitrary _)); exact pr_prod this fun se => pr_prod this (g se)
  · rw [pr_swap, ← Nat.cast_add]; refine pr_prod (by positivity) fun z => ?_
    simp only [update_self, (GmK.qs_ok (h _) _ _).1, show ∀ s, ({j | j ≠ i} : Finset ι).toList.map (update se i s) = _ from fun s => List.map_congr_left fun j m => update_of_ne (by simpa using m) s se]
    exact pr_in (List.length_append.trans_le (add_le_add ((List.length_map _).trans_le ((length_toList _).trans_le (card_le_univ _))) (GmK.qs_ok (h _) (se i) _).2))
end TowerProofs.SqueezeOracle
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open TowerProofs TowerProofs.SqueezeOracle LedgerRules.ChainCircuits CompiledCircuits.BlakeRowVerifier
open TowerProofs.BlakeCipher (ρ)
attribute [-instance] Sigma.instDecidableEqSigma instDecidableEqSigma
attribute [local irreducible] fK fD fR pr Sgn.gameP okD SqueezeOracle.all priv OP.run Ideal.log GoodX GmK.tr
/-- step_C from seeds of 32 bytes; r = requests to one device, q = calls of KM -/
theorem step_K {ι B α : Type} [Fintype ι] [Fintype B] {c net chid m φ G a n r q l d M C} {κ : B → CompiledCircuits.BlakeRowVerifier.Par × ℕ} (t : okD c net chid m = true) (y : ∀ g < G, (c.at (φ g).1).lay = true) (g0 : 0 < G)
    (k : ∀ b, let c := (κ b).1; (okD c net chid (κ b).2 = true ∧ priv c ≤ l ∧ c.s.w = 5 ∧ nM c < M ∧ c.s.t * 2 ^ c.s.d ≤ C) ∧ SqueezeOracle.all c ≤ d) {A : _ → GmK ι Leaf.Dg _ _ _ α} (h : ∀ e, (A e).Bd a n q ∧ ∀ se H i, ((A e).tr se H).Per i r) :
    let S := Sgn.sum fun b => (signerB (κ b).1 net chid (κ b).2).sgn; let Q := a + n * d; let I := SC.cip ff; let N : ℝ := Fintype.card ι; Q ≤ 2 ^ 131 →
    pr (fun z : (ι → Leaf.Dg) × (Leaf.Dg → _ × ((Σ _ : B, TowerProofs.SqueezeOracle.Req) → _)) × Cw => let x := z.2.1 ∘ z.1; let P := S.gameP x ((A fun j => tkB net chid (x j).1).tr z.1 z.2.1) [] [] ∅; let y := P.run (I.ans z.2.2)
      ¬ GoodX (fun j => (x j).1) (y.2.1.map fun x => (x.1, x.2.2)) y.2.2.1 c net chid m φ G y.2.2.2 (back (I.log z.2.2 P ∅))) ≤ ρ * (Q * (G * (1 / 2 ^ (128 + c.s.x))) + 3 / 2 * Q ^ 2 / 2 ^ 256) +
    ρ ^ (4 * Q) * (N * (r * (2 * (a * (M + 2 * C + 1) + n * d : ℕ) + r * l) * (1 / 2 ^ 256) + G * Q / 2 ^ 256) + a * ((ρ + 1) / 2 ^ 192)) + N * ((N + q) / 2 ^ 256) := fun u =>
  (seeds (tkB net chid) (fun x y D => ¬ GoodX (fun j => (x j).1) (y.2.1.map fun x => (x.1, x.2.2)) y.2.2.1 c net chid m φ G y.2.2.2 (back D)) (fun e => (h e).1) fun se H =>
    step_C t y g0 k (fun e => ⟨(h e).1.tr se H, (h e).2 se H⟩) u).trans_eq (by rw [cD, Nat.cast_pow, Nat.cast_ofNat])
/-- step_K at fixed net and chain id; B = builds and draws -/
def StepAtRow (net : UInt64) (chid : W4) : Prop := ∀ (ι B α : Type) [Fintype ι] [Fintype B] (A : _ → GmK ι Leaf.Dg _ _ _ α) (a n r q : ℕ), (∀ e, (A e).Bd a n q ∧ ∀ se H i, ((A e).tr se H).Per i r) →
  let c := pinU cidH; let S := Sgn.sum fun _ : B => (signerB c net chid 332).sgn; let Q : ℕ := a + n * 2 ^ 21; let I := SC.cip ff; let N : ℝ := Fintype.card ι; Q ≤ 2 ^ 131 →
  pr (fun z : (ι → Leaf.Dg) × (Leaf.Dg → _ × ((Σ _ : B, TowerProofs.SqueezeOracle.Req) → _)) × Cw => let x := z.2.1 ∘ z.1; let P := S.gameP x ((A fun j => tkB net chid (x j).1).tr z.1 z.2.1) [] [] ∅; let y := P.run (I.ans z.2.2)
    ¬ GoodX (fun j => (x j).1) (y.2.1.map fun x => (x.1, x.2.2)) y.2.2.1 c net chid 332 (phiU cidH) 15 y.2.2.2 (back (I.log z.2.2 P ∅))) ≤ ρ * (Q * ((15 : ℕ) * (1 / 2 ^ 132)) + 3 / 2 * Q ^ 2 / 2 ^ 256) +
  ρ ^ (4 * Q) * (N * (r * (2 * (a * 4221 + n * 2 ^ 21 : ℕ) + r * (4220 : ℕ)) * (1 / 2 ^ 256) + (15 : ℕ) * Q / 2 ^ 256) + a * ((ρ + 1) / 2 ^ 192)) + N * ((N + q) / 2 ^ 256)
attribute [local irreducible] cidH Par.lay nM in
theorem step_at_row {net chid} (t : okD (pinU cidH) net chid 332 = true ∧ ∀ j < 15, ((pinU cidH).at (phiU cidH j).1).lay = true) : StepAtRow net chid := fun _ B _ _ _ _ _ _ _ _ h =>
  have ⟨_, a, b, c, d, e, _⟩ := pin_nums; step_K (κ := fun _ : B => (pinU cidH, 332)) (M := 636) (C := 1792) t.1 t.2 (by omega) (fun _ => ⟨⟨t.1, b.le, c, d, e.le⟩, a⟩) h
#print axioms step_K
#print axioms step_at_row
end LedgerRules.RecursiveRows.RecursiveSoundness
