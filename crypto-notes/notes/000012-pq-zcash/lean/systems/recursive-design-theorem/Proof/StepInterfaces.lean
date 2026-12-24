import Statement.KeyedStatement
import Validator.OuterCodes
import Validator.AcceptedShows
import UnpinnedLevels.HonestVerifierOutput
import RecursiveGate.CipherLift
/-! Interfaces of Step. -/
open Classical
namespace ReadStatement
open RecursiveGate RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren TowerProofs
/-- A call seen as an input of the ledger model's cipher. -/
def zc (u : Call) : Rows.In := CipherLift.zi (toCu u)
def eW : W ≃ Rows.D := ⟨fun x => RecursiveGate.cD (toD x), fun x => ofD (RecursiveGate.uD x), fun _ => rfl, fun _ => rfl⟩
def eO : Blk ≃ Rows.Out := ⟨fun x => ⟨eW x.1, eW x.2⟩, fun x => (eW.symm x.lo, eW.symm x.hi), fun _ => rfl, fun _ => rfl⟩
section
variable {X : Type} {J : ℕ} (b : Bun ((Rows.D × Rows.D) ⊕ X) Rows.Out Rows.In J)
def res (ω : Ci ((Rows.D × Rows.D) ⊕ X) Rows.Out) : Ciph := fun m => eO.symm.permCongr (ω (.inl (eW m.1, eW m.2)))
def ow (z : Rows.In) := b.own (.inl (z.m0, z.m1), ⟨z.cv, z.ct⟩)
/-- D shows the bundles of the calls C of E, and of points that are no calls. -/
def Sees (E : Ciph) (C : Set Call) (D : Finset (Rows.In × (Fin J → Rows.Out))) : Prop := ∃ ω, res ω = E ∧ (∀ e ∈ D, b.cell ω e.1 = e.2) ∧
  (∀ u ∈ C, ∃ s, ((ow b (zc u)).1, s) ∈ D) ∧ ∀ e ∈ D, ∃ z, e.1 = (ow b z).1 ∧ ∀ u, zc u = z → u ∈ C
end
abbrev Adv2 := Pg (List ByteArray × (W → Pg Unit))
/-- For every adversary and Q ≤ 2^120, the share of ciphers and keys on which the game ends with B of its files, the key, the cipher and the compression log is at most Q·u + Q^2·v. -/
def Le (B : List ByteArray → W → Ciph → Set Call → Prop) (u v : ℝ) : Prop := ∀ (P : Adv2) (Q : ℕ), Q ≤ 2 ^ 120 → (Nat.card {x : Ciph × W // ∃ o ∈ (P.log x.1 Q).2,
  B o.1 x.2 x.1 ((P.log x.1 Q).1 ∪ ((o.2 x.2).log x.1 Q).1)} : ℝ) ≤ (Q * u + Q ^ 2 * v) * Nat.card (Ciph × W)
/-- An unasked call g u has a digest that no asked call reads. -/
def Early (g : Call → Call) (f : Cf) (C : Set Call) : Prop := ∀ u ∈ C, ∀ v ∈ C, (f (g u)).1 ∈ [v.k, v.p, v.q] → g u ∈ C
/-- WORLD: R has a step bound for all files and keys; off R0 few keys meet it. -/
def World : Prop := (∀ (X : Type) [Fintype X] J (b : Bun ((Rows.D × Rows.D) ⊕ X) Rows.Out Rows.In J), (∀ k, b.Real (.inl k)) → ∀ R0 (R : List ByteArray → W → _ → Prop) (u v : ℝ) (c : ℕ), 0 ≤ u → 0 ≤ v →
    ¬ R0 ∅ → b.ideal.Step R0 (2 ^ 131) u v → (∀ fl κ, b.ideal.Step (R fl κ) (2 ^ 131) u v) → (∀ D fl, ¬ R0 D → ∃ S : Finset W, S.card ≤ c * D.card ∧ ∀ κ ∉ S, ¬ R fl κ D) →
    Le (fun fl κ E C => ∀ D, Sees b E C D → R fl κ D) (2 * u + c / 2 ^ 256) (2 * v)) ∧
  Le (fun _ _ E C => ¬ C.InjOn (cmp (E ·) · |>.1)) (1 / 2 ^ 126) (1 / 2 ^ 250) ∧ ∀ g, Le (fun _ _ E C => ¬ Early g (cmp (E ·)) C) (1 / 2 ^ 126) (1 / 2 ^ 250)
variable (V : Validator)
def Gives (f : Cf) (C : Set Call) (fl : List ByteArray) (y : Item) (z : Shown) : Prop := ∃ v, Reads V f C z z.ds 0 v ∧ V.sat fl.tail ⟨y, z.kind, v⟩
/-- Step for inner proofs -/
def InStep : Prop := Le (fun fl κ E C => C.InjOn (cmp (E ·) · |>.1) ∧ ∃ y z, ¬ y.headD 0 < 3 ∧ Acc V (cmp (E ·)) C κ fl y z ∧ ¬ Gives V (cmp (E ·)) C fl y z) (1 / 2 ^ 122) (1 / 2 ^ 243)
/-- Step for folds, for all files and keys -/
def FoldStep : Prop := Le (fun fl κ E C => let R := (dec fl.tail).rg κ; R.Ok ∧ ¬ R.Last (WB (cf (cmp (E ·))) (ofCu · ∈ C))) (1 / 2 ^ 123) (1 / 2 ^ 243)
/-- The verifier's text of circuit i holds under f on calls of C, for the statement x; its claims are true; z is read off its history. -/
def Text (R : Rg) (f : Cf) (C : Set Call) (i : ℕ) (x : List TowerField.K) (z : Shown) : Prop := let w := shw i
  ∃ (ρ : CompiledCircuits.Env) (l : Lit) (o d : ℕ) (tw : CompiledCircuits.Tm) (ky : Leaf.D CompiledCircuits.Tm) (xs : List CompiledCircuits.Tm) (s0 : S) (t : List U), let s := NodeText.sp w.s d; let L := lq w.l0; let ls := w.ls.map lq
    let y := (verUL (qU w) w.s.gf s L ls (hpL l o tw) (stp (sgU (qU w) w.s.gf s L ls)) ky xs).run s0
    ρ.c = cf f ∧ Sat ρ (fun _ u => ofCu u ∈ C) y.2 ∧ R.key.l = vk ρ ky.l ∧ vk ρ xs = x ∧ lenOk i (y.1.2.map (·.1.length)) ∧ z = shown i (y.1.2.map fun u => (vk ρ u.1, ofD (V4 ρ u.2.1))) t ∧
    ∀ B m h G, let n : Nm := ⟨m, h, G, vk ρ y.1.1.v1.l, vk ρ y.1.1.v2.l⟩; n.id = i → y.1.1.Ok ρ R B n → R.Tru n
/-- Step for outer proofs -/
def OutStep : Prop := Le (fun fl κ E C => let R := (dec fl.tail).rg κ; let f := cmp (E ·); C.InjOn (f · |>.1) ∧ R.Ok ∧ ∃ (n : Nm) (z : Shown), n.id ∈ R.ids ∧ Text R f C n.id n.x z ∧
  ¬ ∃ v, Reads V f C z z.ds 0 v ∧ RowsW (R.s n.id) (R.kl n.id) (ProductDecider.Gm (R.C n.id)) n.x (tabA n.id (v.getD · 0))) (1 / 2 ^ 123) (1 / 2 ^ 243)
/-- what an accepted outer item gives -/
def AccModel : Prop := ∀ f C κ fl y z, y.headD 0 < 3 → Acc V f C κ fl y z → let R := (dec fl.tail).rg κ; let B := WB (cf f) (ofCu · ∈ C); R.Ok ∧ ∃ i ∈ R.ids,
  (∃ n : Nm, n.id = i ∧ shB (shapeE i) ∧ Text R f C i n.x z ∧ ∀ v : Table, RowsW (R.s i) (R.kl i) (ProductDecider.Gm (R.C i)) n.x (tabA i (v.getD · 0)) → V.sat fl.tail ⟨y, kd i, v⟩) ∨
  z.ds = [] ∧ ∃ ks m, List.Forall₂ (R.Kid B) (R.kids i) ks ∧ R.Fold B i ks m ∧ R.Dec i m ∧ ((∀ n ∈ ks, R.Dec n.id n.m ∧ R.Tru n) → V.sat fl.tail ⟨y, z.kind, []⟩)
/-- V takes our codes for outer kinds (rfl for mkR) -/
def Coded : Prop := ∀ z : Shown, z.kind.1 < 192 → V.code z.kind = codeN z.kind ∧ V.pass z = passN z
end ReadStatement
