import SignerRow.StatelessSecrets
import SignerRow.GoodLogInstance
/-! Unforgeability of key proofs with a random function: a forgery decodes to a collision of one of the relation's two hashes.
The bound is also evaluated for the fixed format, whose mechanical check is run in the kernel. -/
open Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq Leaf.instDecidableEqD
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open TowerProofs TowerProofs.SqueezeOracle LedgerRules.ChainCircuits CompiledCircuits.BlakeRowVerifier
open TowerProofs.SlotPrograms (lane)
/-- two different inputs with one value, under the tag t -/
def Clash (net : UInt64) (chid : W4) (t : ℕ) (x y : List W4) : Prop := x ≠ y ∧ hashT net chid t x = hashT net chid t y
section
variable {ι : Type} (b : ι → Leaf.Dg × Leaf.Dg) (U : List (ι × TowerProofs.SqueezeOracle.Req)) (Z : List ι) (c : CompiledCircuits.BlakeRowVerifier.Par) (net : UInt64) (chid : W4) (m : ℕ)
  (φ : ℕ → (ℕ × List TowerField.K) × ℕ) (G : ℕ) (D0 D1 : Finset Ent)
/-- A forgery: the attacker's calls D0 accept a key proof on the message f, under a blinding by al of the key of an unleaked device i that was never asked to sign f. All calls D1 decode it to y. -/
def Forged (i : ι) (f al : W4) (y : ℕ → TowerField.K) : Prop :=
  i ∉ Z ∧ (∀ r, (i, r) ∈ U → r.f ≠ f) ∧ RecU c net chid m φ G D0 D1 f (hashT net chid 202 [al, decW (tkB net chid (b i))]) y
/-- The decoded witness y collides with the device's own opening, in the blinding hash or in the key hash. -/
def Collides (i : ι) (al : W4) (y : ℕ → TowerField.K) : Prop := let s := [lane y 0 m, lane y 0 (m + 8)]
  Clash net chid 202 [lane y 32 m, hashT net chid 201 s] [al, decW (tkB net chid (b i))] ∨ Clash net chid 201 s [decW (b i).1, decW (b i).2]
variable {b U Z c net chid m φ G D0 D1}
theorem GoodX.collides (w : GoodX b U Z c net chid m φ G D0 D1) {i f al y} (h : Forged b U Z c net chid m φ G D0 D1 i f al y) : Collides b net chid m i al y := by
  obtain ⟨n, q, r⟩ := h; obtain ⟨e, u⟩ := r.good w.2
  refine or_iff_not_imp_left.2 fun x => ?_
  have a : [lane y 32 m, hashT net chid 201 [lane y 0 m, lane y 0 (m + 8)]] = [al, decW (tkB net chid (b i))] := by_contra fun a => x ⟨a, e.symm⟩
  refine ⟨fun s => u i n (fun r j t => q r j (congrArg decW t)) ?_, (List.cons.inj (List.cons.inj a).2).1⟩
  exact Prod.ext (congrArg encW (List.cons.inj s).1) (congrArg encW (List.cons.inj (List.cons.inj s).2).1)
end
/-- a request names a build or draw b; a device holds a key and a mask secret for each request -/
abbrev ReqB (B : Type) := Σ _ : B, TowerProofs.SqueezeOracle.Req
abbrev DevB (B : Type) := (Leaf.Dg × Leaf.Dg) × (ReqB B → Leaf.Dg × Leaf.Dg)
/-- The attacker A wins against the signer S on keys, mask secrets and random function z: the game ends with a forgery whose decoding is no collision. -/
def Wins {ι B Rl α : Type} {IM J : ReqB B → Type} [∀ r, DecidableEq (IM r)] [∀ r, DecidableEq (J r)] [∀ r, Fintype (IM r)] [∀ r, Fintype (J r)]
    (c : CompiledCircuits.BlakeRowVerifier.Par) (net : UInt64) (chid : W4) (m : ℕ) (φ : ℕ → (ℕ × List TowerField.K) × ℕ) (G : ℕ) (S : Sgn (Leaf.Dg × Leaf.Dg) (ReqB B) Rl IM J (Leaf.Dg × Leaf.Dg)) (A : (ι → Leaf.Dg) → GmN ι (DevB B) (ReqB B) Rl α)
    (z : (ι → DevB B) × ro.Ω) : Prop := let P := S.gameF z.1 (A fun j => tkB net chid (z.1 j).1) [] [] ∅; let y := P.run (ro.ans z.2)
  ∃ i f al w, Forged (fun j => (z.1 j).1) (y.2.1.map fun x => (x.1, x.2.2)) y.2.2.1 c net chid m φ G y.2.2.2 (ro.log z.2 P ∅) i f al w ∧ ¬ Collides (fun j => (z.1 j).1) net chid m i al w
attribute [-instance] Sigma.instDecidableEqSigma instDecidableEqSigma
attribute [local irreducible] fK fD fR pr Sgn.gameF okD SqueezeOracle.all priv Fm.Acc Fm.dec OP.run Ideal.log GoodX Forged Collides
/-- UNFORGEABILITY in the game of step_F: a forgery whose decoding is no collision is rare. -/
theorem forgery_F {ι B α : Type} [Fintype ι] [Fintype B] {c net chid m φ G a n l d} {κ : B → CompiledCircuits.BlakeRowVerifier.Par × ℕ} (t : okD c net chid m = true) (y : ∀ g < G, (c.at (φ g).1).lay = true)
    (k : ∀ b, okD (κ b).1 net chid (κ b).2 = true ∧ priv (κ b).1 ≤ l ∧ SqueezeOracle.all (κ b).1 ≤ d) {A : _ → GmN ι _ _ _ α} (h : ∀ e, (A e).Bd a n) : let Q := a + n * d
    pr (Wins c net chid m φ G (Sgn.sum fun b => (signerB (κ b).1 net chid (κ b).2).sgn) A) ≤
    Q * (G * (1 / 2 ^ (128 + c.s.x))) + 3 / 2 * Q ^ 2 / 2 ^ 256 + Fintype.card ι * (n * (2 * Q + n * l) * (1 / 2 ^ 384) + G * Q / 2 ^ 256) :=
  le_trans (pr_mono fun _ ⟨_, _, _, _, f, x⟩ g => x (g.collides f)) (step_F t y k h)
set_option maxRecDepth 100000 in
theorem pin_check : pin.P.checkB 332 (tagCv 1 chid 201) (tagCv 1 chid 202) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem pin_full : pin.P.fullB 332 (tagCv 1 chid 201) (tagCv 1 chid 202) = true := by decide +kernel
/-- The fixed program and shape pass the check, on the test network. -/
theorem okD_pin (k) : okD (pinU k) 1 chid 332 = true := by
  unfold okD; exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨pin_ok, (by decide +kernel : pin.hz = true)⟩, Bool.and_eq_true_iff.2 ⟨pin_check, pin_full⟩⟩
theorem lay_pinned (k j) : ((pinU k).at (phiU k j).1).lay = true := by
  have y : ∀ G ∈ [10, 4], ({ pin with G } : CompiledCircuits.BlakeRowVerifier.Par).lay = true := by decide +kernel
  unfold phiU; split; exacts [y 10 (.head _), y 4 (.tail _ (.head _))]
attribute [local irreducible] cidH Par.lay in
/-- forgery_F for the fixed format, with no hypothesis on it: Ver and the 14 slots, a calls and n requests, B builds and draws. -/
theorem forgery_pin {ι B α : Type} [Fintype ι] [Fintype B] {a n} {A : _ → GmN ι _ _ _ α} (h : ∀ e, (A e).Bd a n) : let Q : ℕ := a + n * 2 ^ 21
    pr (Wins (pinU cidH) 1 chid 332 (phiU cidH) 15 (Sgn.sum fun _ : B => (signerB (pinU cidH) 1 chid 332).sgn) A) ≤
    Q * ((15 : ℕ) * (1 / 2 ^ 132)) + 3 / 2 * Q ^ 2 / 2 ^ 256 + Fintype.card ι * (n * (2 * Q + n * (4220 : ℕ)) * (1 / 2 ^ 384) + (15 : ℕ) * Q / 2 ^ 256) :=
  have ⟨_, x, y, _⟩ := pin_nums; forgery_F (κ := fun _ : B => (pinU cidH, 332)) (okD_pin _) (fun _ _ => lay_pinned ..) (fun _ => ⟨okD_pin _, y.le, x⟩) h
attribute [local irreducible] cidH Par.lay in
/-- The good event can hold on a log with an accepted key proof of the fixed format, for every key and request. -/
theorem good_pin (a : Leaf.Dg × Leaf.Dg) (r : TowerProofs.SqueezeOracle.Req) : ∃ D w, GoodX (fun _ : Unit => a) [((), r)] [()] (pinU cidH) 1 chid 332 (phiU cidH) 15 D D ∧
    RecU (pinU cidH) 1 chid 332 (phiU cidH) 15 D D r.f (hashT 1 chid 202 [r.al, decW (tkB 1 chid a)]) w :=
  have ⟨u, x, _, _, _, _, _, l⟩ := pin_nums; good_inst (j := 14) (okD_pin _) (fun _ _ => lay_pinned ..) ⟨by decide, le_refl 4⟩ u ⟨x.trans (by norm_num), by norm_num, l.trans (by norm_num)⟩ a r
#print axioms forgery_F
#print axioms forgery_pin
#print axioms good_pin
end LedgerRules.RecursiveRows.RecursiveSoundness
