import SignerRow.CipherUnforgeability
import SignerRow.KeyHiding
import SignerRow.GoodLogInstance
/-! step_F with BLAKE3's block cipher modeled as an ideal cipher, with forward and inverse queries. -/
open Finset Classical Function
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq Leaf.instDecidableEqD TowerProofs.BlakeCipher.finK
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open TowerProofs TowerProofs.SqueezeOracle LedgerRules.ChainCircuits CompiledCircuits.BlakeRowVerifier
open TowerProofs.BlakeCipher (ρ)
attribute [-instance] Sigma.instDecidableEqSigma instDecidableEqSigma
attribute [local irreducible] fK fD fR pr Sgn.gameP okD SqueezeOracle.all priv Fm.Acc Fm.dec OP.run Ideal.log SqueezeOracle.Good GoodX Sgn.Hid ctrs
/-- THE STEP with inverse calls. Key = block, state = chaining value, IV, counter, length and flags; the logs are those of the slice; w = 5; M + 2C private counters; n requests in all, r to each device -/
theorem step_C {ι B α : Type} [Fintype ι] [Fintype B] {c net chid m φ G a n r l d M C} {κ : B → CompiledCircuits.BlakeRowVerifier.Par × ℕ} (t : okD c net chid m = true) (y : ∀ g < G, (c.at (φ g).1).lay = true) (g0 : 0 < G)
    (k : ∀ b, let c := (κ b).1; (okD c net chid (κ b).2 = true ∧ priv c ≤ l ∧ c.s.w = 5 ∧ nM c < M ∧ c.s.t * 2 ^ c.s.d ≤ C) ∧ SqueezeOracle.all c ≤ d) {A : _ → GmP ι _ _ _ α} (h : ∀ e, (A e).Bd a n ∧ ∀ i, (A e).Per i r) :
    let S := Sgn.sum fun b => (signerB (κ b).1 net chid (κ b).2).sgn; let Q := a + n * d; let I := SC.cip ff; Q ≤ 2 ^ 131 →
    pr (fun z : (ι → _ × ((Σ _ : B, TowerProofs.SqueezeOracle.Req) → _)) × Cw => let P := S.gameP z.1 (A fun j => tkB net chid (z.1 j).1) [] [] ∅; let y := P.run (I.ans z.2)
      ¬ GoodX (fun j => (z.1 j).1) (y.2.1.map fun x => (x.1, x.2.2)) y.2.2.1 c net chid m φ G y.2.2.2 (back (I.log z.2 P ∅))) ≤ ρ * (Q * (G * (1 / 2 ^ (128 + c.s.x))) + 3 / 2 * Q ^ 2 / 2 ^ 256) +
    ρ ^ (4 * Q) * (Fintype.card ι * (r * (2 * (a * (M + 2 * C + 1) + n * d : ℕ) + r * l) * (1 / 2 ^ 256) + G * Q / 2 ^ 256) + a * ((ρ + 1) / 2 ^ 192)) := by
  intro S Q I q; have u := t; unfold okD at u; simp only [Bool.and_eq_true] at u
  obtain ⟨_, _, _, o⟩ := Sgn.sum_ok (F := tkB net chid) (l := l) _ (by positivity) fun b => ⟨_, _, _, (Dev.sgn_ok (signerB_ok (k b).1.1)).le (by have := (k b).1.2.1; unfold priv at this; exact this)⟩
  have x : c.s.x ≤ 29 := (of_decide_eq_true (y 0 g0)).2.2.2.2.2.2.2.1
  have := Sgn.eufC (R := fmB c net chid m ∘ φ) (φ := fun _ => True) (d := d) o (fun _ => askB m) (hidC fun b => (k b).1) (fun z m => by have := ctrs_kind z m; omega) (by positivity)
    ((one_div_pow_le_one_div_pow_of_le one_le_two (by omega)).trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast g0))) (fun g l => fmB_ok u.1.1 u.2.1 (y g l)) (fun a r s => by
    rw [Sgn.sum_run fun b => (signerB (κ b).1 net chid (κ b).2).sgn]; exact ((run_only (k r.1).1.1 a r.2 s).bind (m := 0) fun _ => .ret).mono (fun _ => id) ((zero_add _).trans_le (k _).2)) h q
  rw [Fintype.card_prod, cD, Nat.cast_mul (2 ^ 256), mul_div_mul_left _ _ (by positivity), Nat.cast_mul G, Nat.cast_pow, Nat.cast_ofNat, ctrs_len] at this
  refine le_trans (pr_mono fun z => mt fun g => goodX (f := fo z.2) (forall_mem_image.2 fun e m => ?_) g) this
  obtain ⟨v, w⟩ := mem_filter.1 m
  exact (congrArg (SC.cell (Sq.fn ff z.2)) w).trans (I.log_gr _ _ _ (fun _ m => (notMem_empty _ m).elim) e v)
#print axioms step_C
end LedgerRules.RecursiveRows.RecursiveSoundness
