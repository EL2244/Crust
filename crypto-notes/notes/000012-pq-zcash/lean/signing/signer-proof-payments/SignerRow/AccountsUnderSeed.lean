import SignerRow.SeedDerivation
/-! MANY ACCOUNTS UNDER ONE SEED (ideal-model reading of KMAC): account (d, j) holds KM(seed of d; j, .); a leak of d opens all its accounts. The hop costs D (D + q) / |seeds| for D devices. -/
open Finset Classical Function
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq Leaf.instDecidableEqD TowerProofs.BlakeCipher.finK
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
namespace TowerProofs.SqueezeOracle
open TowerProofs.CosetLeafHiding Leaf TowerField Sq
attribute [local irreducible] fK fD
variable {Key Tk Rq Rl Sd Se X δ L α : Type} {IM J : Rq → Type}
noncomputable def leakL [Nonempty X] (d : δ) : List L → ((L → X) → GmP (δ × L) X Rq Rl α) → GmP (δ × L) X Rq Rl α
  | [], k => k (Classical.arbitrary _)
  | j :: l, k => .leak (d, j) fun y => leakL d l fun g => k (update g j y)
/-- devices as keys of keys: a request names the account -/
def Sgn.acc (S : Sgn Key Rq Rl IM J Sd) (L : Type) : Sgn (L → Key) (L × Rq) Rl (IM ·.2) (J ·.2) Sd := ⟨(S.lab ·.2), (S.ix ·.2), (S.mp ·.2), fun a r => S.cb (a r.1) r.2, fun a r => S.pub (a r.1) r.2⟩
def sp : (L → Key × (Rq → Sd)) ≃ (L → Key) × (L × Rq → Sd) := ⟨fun x => (fun j => (x j).1, fun r => (x r.1).2 r.2), fun x j => (x.1 j, fun r => x.2 (j, r)), fun _ => rfl, fun _ => rfl⟩
variable [Fintype L] [Nonempty Key] [Nonempty Sd]
/-- the same attacker, account by account -/
noncomputable def GmP.flat : GmP δ ((L → Key) × (L × Rq → Sd)) (L × Rq) Rl α → GmP (δ × L) (Key × (Rq → Sd)) Rq Rl α
  | .ret a => .ret a
  | .ask q k => .ask q fun e => (k e).flat
  | .sign d r k => .sign (d, r.1) r.2 fun l => (k l).flat
  | .leak d k => leakL d univ.toList fun g => (k (sp g)).flat
theorem GmP.Bd.flat {A : GmP δ ((L → Key) × (L × Rq → Sd)) (L × Rq) Rl α} {a n} (h : A.Bd a n) : A.flat.Bd a n := by
  have : ∀ {a n} d l (k : _ → GmP (δ × L) (Key × (Rq → Sd)) Rq Rl α), (∀ g, (k g).Bd a n) → (leakL d l k).Bd a n := fun d l => by
    induction l with
    | nil => exact fun _ h => h _
    | cons _ _ ih => exact fun _ h => .leak fun _ => ih _ fun _ => h _
  induction h; exacts [.ret, .ask ‹_›, .sign ‹_›, this _ _ _ fun _ => ‹∀ _, (GmP.flat _).Bd ..› _]
/-- requests and leaks, account by account -/
noncomputable def flAccounts (y : α × List (δ × L × Rq) × List δ × Finset Ent) : α × List ((δ × L) × Rq) × List (δ × L) × Finset Ent := (y.1, y.2.1.map fun r => ((r.1, r.2.1), r.2.2), y.2.2.1.flatMap fun d => (univ.toList.map (d, ·)).reverse, y.2.2.2)
variable [∀ r, DecidableEq (IM r)] [∀ r, DecidableEq (J r)] [∀ r, Fintype (IM r)] [∀ r, Fintype (J r)] [Fintype Sd] [Fintype Key] [Fintype δ] [Fintype Rq] [Fintype Se] [Nonempty Se] {S : Sgn Key Rq Rl IM J Sd}
theorem flat_eq (x : δ × L → Key × (Rq → Sd)) (A : GmP δ _ (L × Rq) Rl α) : ∀ R Z D, let y := flAccounts ((), R, Z, D); S.gameP x A.flat y.2.1 y.2.2.1 D = ((S.acc L).gameP (fun d => sp fun j => x (d, j)) A R Z D).bind fun y => .ret (flAccounts y) := by
  have as : ∀ {α β γ} (p : OP Qy En α) (f : α → OP _ _ β) (g : β → OP _ _ γ), (p.bind f).bind g = p.bind fun a => (f a).bind g := fun p _ _ => by induction p <;> simp only [OP.bind, *]
  have lk : ∀ d R D l (k : _ → GmP (δ × L) _ Rq Rl α) Z, ∃ g, (∀ j ∈ l, g j = x (d, j)) ∧ S.gameP x (leakL d l k) R Z D = S.gameP x (k g) R ((l.map (d, ·)).reverse ++ Z) D := fun d R D l => by
    induction l with
    | nil => exact fun _ _ => ⟨_, nofun, rfl⟩
    | cons j l ih => exact fun k Z => have ⟨g, u, e⟩ := ih (fun g => k (update g j (x (d, j)))) ((d, j) :: Z); ⟨update g j (x (d, j)), fun s m => by rw [update_apply]; split; (subst s; rfl); exact u s ((List.mem_cons.1 m).resolve_left ‹_›), e.trans (by simp)⟩
  induction A with
  | ret => exact fun _ _ _ => rfl
  | ask q _ ih => exact fun R Z D => congrArg (OP.ask q) (funext fun e => ih e R Z (ins e D))
  | sign d r k ih => exact fun R Z D => (congrArg _ (funext fun l => ih l ((d, r) :: R) Z D)).trans (as ..).symm
  | leak d k ih => intro R Z D; obtain ⟨g, u, e⟩ := lk d _ D univ.toList (fun g => (k (sp g)).flat) _; rw [funext fun j => u j (by simp)] at e; exact e.trans (ih _ R (d :: Z) D)
attribute [local irreducible] pr Sgn.gameP GmK.tr GmP.flat in
/-- THE HOP: E = any event on the accounts' keys, result and log -/
theorem seedsM (F : Key → Tk) (E : (δ × L → Key × (Rq → Sd)) → _ → _ → Prop) {A : (δ → L → Tk) → GmK δ Se _ (L × Rq) Rl α} {a n q} (h : ∀ e, (A e).Bd a n q) {β : ℝ} : let I := SC.cip ff
    let W := fun se H x ω => let P := S.gameP x ((A fun d j => F (x (d, j)).1).tr se H).flat [] [] ∅; E x (P.run (I.ans ω)) (I.log ω P ∅)
    (∀ se H, pr (fun z : _ × Cw => W se H z.1 z.2) ≤ β) → pr (fun z : (δ → Se) × (Se → _) × Cw => W z.1 z.2.1 (fun i => sp.symm (z.2.1 (z.1 i.1)) i.2) z.2.2) ≤ β + Fintype.card δ * ((Fintype.card δ + q) / Fintype.card Se) := by
  intro I W g
  have e : ∀ se H (x : δ → _) ω, W se H (fun i => sp.symm (x i.1) i.2) ω = let P := (S.acc L).gameP x ((A fun d j => F ((x d).1 j)).tr se H) [] [] ∅; E (fun i => sp.symm (x i.1) i.2) (flAccounts (P.run (I.ans ω))) (I.log ω P ∅) := fun se H x ω => by
    simp only [W]; rw [show S.gameP _ _ [] [] ∅ = _ from flat_eq _ _ [] [] ∅, run_bnd, Ideal.log_bnd]; rfl
  exact (congrArg pr (funext fun z : (δ → Se) × (Se → _) × Cw => e z.1 z.2.1 (z.2.1 ∘ z.1) z.2.2)).trans_le (seeds (S := S.acc L) (F ∘ ·) (fun x y => E (fun i => sp.symm (x i.1) i.2) (flAccounts y)) h fun se H =>
    (congrArg pr (funext fun z => (e ..).symm)).trans_le ((pr_equiv (((Equiv.piCongrRight fun _ => sp.symm).trans (Equiv.curry ..).symm).prodCongr (.refl Cw)) fun z => W se H z.1 z.2).trans_le (g se H)))
end TowerProofs.SqueezeOracle
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open TowerProofs TowerProofs.SqueezeOracle LedgerRules.ChainCircuits CompiledCircuits.BlakeRowVerifier
open TowerProofs.BlakeCipher (ρ)
attribute [-instance] Sigma.instDecidableEqSigma instDecidableEqSigma
attribute [local irreducible] fK fD fR pr Sgn.gameP okD SqueezeOracle.all priv OP.run Ideal.log GoodX GmK.tr GmP.flat
/-- step_K for D devices with the accounts L each; r = requests to one account; N = D |L| -/
theorem step_KM {δ L B α : Type} [Fintype δ] [Fintype L] [Fintype B] {c net chid m φ G a n r q l d M C} {κ : B → CompiledCircuits.BlakeRowVerifier.Par × ℕ} (t : okD c net chid m = true) (y : ∀ g < G, (c.at (φ g).1).lay = true) (g0 : 0 < G)
    (k : ∀ b, let c := (κ b).1; (okD c net chid (κ b).2 = true ∧ priv c ≤ l ∧ c.s.w = 5 ∧ nM c < M ∧ c.s.t * 2 ^ c.s.d ≤ C) ∧ SqueezeOracle.all c ≤ d) {A : _ → GmK δ Leaf.Dg _ (L × _) _ α} (h : ∀ e, (A e).Bd a n q ∧ ∀ se H i, ((A e).tr se H).flat.Per i r) :
    let S := Sgn.sum fun b => (signerB (κ b).1 net chid (κ b).2).sgn; let Q := a + n * d; let I := SC.cip ff; let N : ℝ := Fintype.card (δ × L); let D : ℝ := Fintype.card δ; Q ≤ 2 ^ 131 →
    pr (fun z : (δ → Leaf.Dg) × (Leaf.Dg → _ × (L × (Σ _ : B, TowerProofs.SqueezeOracle.Req) → _)) × Cw => let x := fun i : δ × L => sp.symm (z.2.1 (z.1 i.1)) i.2
      let P := S.gameP x ((A fun d j => tkB net chid (x (d, j)).1).tr z.1 z.2.1).flat [] [] ∅; let y := P.run (I.ans z.2.2)
      ¬ GoodX (fun j => (x j).1) (y.2.1.map fun x => (x.1, x.2.2)) y.2.2.1 c net chid m φ G y.2.2.2 (back (I.log z.2.2 P ∅))) ≤ ρ * (Q * (G * (1 / 2 ^ (128 + c.s.x))) + 3 / 2 * Q ^ 2 / 2 ^ 256) +
    ρ ^ (4 * Q) * (N * (r * (2 * (a * (M + 2 * C + 1) + n * d : ℕ) + r * l) * (1 / 2 ^ 256) + G * Q / 2 ^ 256) + a * ((ρ + 1) / 2 ^ 192)) + D * ((D + q) / 2 ^ 256) := fun u =>
  (seedsM (tkB net chid) (fun x y D => ¬ GoodX (fun j => (x j).1) (y.2.1.map fun x => (x.1, x.2.2)) y.2.2.1 c net chid m φ G y.2.2.2 (back D)) (fun e => (h e).1) fun se H =>
    step_C t y g0 k (A := fun e => ((A (curry e)).tr se H).flat) (fun e => ⟨((h _).1.tr se H).flat, (h _).2 se H⟩) u).trans_eq (by rw [cD, Nat.cast_pow, Nat.cast_ofNat])
#print axioms step_KM
end LedgerRules.RecursiveRows.RecursiveSoundness
