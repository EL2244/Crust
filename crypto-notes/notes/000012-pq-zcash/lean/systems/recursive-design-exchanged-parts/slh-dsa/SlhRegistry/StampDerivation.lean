import SlhRegistry.ClosedTestLinks
import SlhRegistry.WideBlocks
import LedgerRules.RegistryEndChecked
/-! What a stamp of the SLH-DSA registry (stock SLH-DSA-SHA2-128f, pk = the leaf's key) or of the row-file registry gives: a derivation whose rows are judged on the leaf. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.SlhRegistry
variable [S : CompiledCircuits.SlhRegistry.Shp]
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List LedgerRules.ChainCircuits.TransparentLane LedgerRules.ChainCircuits.DevicePress LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits.FrameRows CompiledCircuits.Cfg
/-- what a filled place (leaf ws, message y) means: a LISTED table w of sl gives a string that FIPS 205 slh_verify accepts on y under the leaf's key -/
def Stock (c : CompiledCircuits.Cfg) (b : ℕ → ByteArray) (d : AdP) (A : List (ℕ × Asg)) (ws : List W4) (y : W4) : Prop := ∃ w k, (14, w) ∈ A ∧ ws.head? = some k ∧ SlhRows.verify (bitW y) (sigU c b d w) SlhRows.ctx0 (bitW k) = true
omit S in
attribute [local irreducible] kA RecursiveSoundness.valid in
theorem derH {I : Inst} {P H sg d net chid n m x} {O : List O2} (ti : LedgerRules.RecursiveRows.RecursiveSoundness.Tied net chid O) (l : 16 < n) (nl : ¬ LostP net chid (n, m) O) (g : ∀ x ∈ O, FrameRows.GoodFrame I P H sg ff ff d 1 kA x) (k : Links (O.map (·.1))) (u : x ∈ O.map (·.1))
    (e : kh (fV realC) 0 n m kA = Leaf.d4 x.2 169) (f : Files I.o P H sg d 1 [] (O.flatMap (·.2.2))) (a : d < 64) : RowPred.Der I.o P H (fun ws y => sg (ws.headD (zero I.o)) y) d (O.flatMap (·.2.2)) (decW (Leaf.d4 m 6)) :=
  have v := (derivedHeader (m := (n, m)) g k u (by rw [kx, ite_eq_right (by omega)]; exact e)).resolve_left fun v => nl (ti.lost rfl l v)
  ⟨⟨_, v.1⟩, v.2, fun s i => ⟨fun y w q => (let ⟨_, _, _, _, _, j, _⟩ := f y w (q ▸ i) _ ⟨.refl, Nat.pow_lt_pow_right (by decide) a⟩; nomatch j), RowPred.valid_sg v.1 s i⟩⟩
omit S in
attribute [local irreducible] kA RecursiveSoundness.valid in
theorem derS {I : Inst} {P H ρ d net chid n m x} {O : List O2} (ti : LedgerRules.RecursiveRows.RecursiveSoundness.Tied net chid O) (l : 16 < n) (nl : ¬ LostP net chid (n, m) O) (g : ∀ x ∈ O, GoodLeaf I P H d kA x) (k : Links (O.map (·.1))) (u : x ∈ O.map (·.1))
    (e : kh (fV realC) 0 n m kA = Leaf.d4 x.2 169) (j : nr (x.2 173)) (f : (∀ a ∈ heads2 O, ∀ b ∈ heads2 O, kx (fV realC) 0 a.1 a.2 kA = kx (fV realC) 0 b.1 b.2 kA → Leaf.d4 a.2 6 = Leaf.d4 b.2 6) → (∀ x ∈ O, ¬ x.1.Hit) →
    ∀ s ∈ O.flatMap (·.2.2), (∀ y w, s ≠ .baseStep (.s y w)) ∧ ∀ x ∈ RowPred.rws s, ρ x.2.1.ws x.2.2) : RowPred.Der I.o P H ρ d (O.flatMap (·.2.2)) (decW (Leaf.d4 m 6)) :=
  have n2 := fun v => nl (ti.lost rfl l v)
  have inj := fun a p b q v => Classical.byContradiction fun w => n2 (.inl ⟨a, p, b, q, v, w⟩)
  have dn := downTop inj _ (fun x m => ⟨g x m, fun v => n2 (.inr ⟨_, m, v⟩)⟩) k (subset_cons_self ..)
  ⟨⟨_, dn.1⟩, dn.2 _ (.head _) x u (by rw [kx, ite_eq_right (by omega)]; exact e) j, f (fun a p b q => inj a (.tail _ p) b (.tail _ q)) fun _ m v => n2 (.inr ⟨_, m, v⟩)⟩
end CompiledCircuits.SlhRegistry
