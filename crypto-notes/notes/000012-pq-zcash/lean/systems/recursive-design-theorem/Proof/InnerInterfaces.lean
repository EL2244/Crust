import Proof.StepInterfaces
import Proof.ReadPrimitives
import Validator.InnerProofs
/-! Interfaces of the inner proofs. -/
namespace ReadStatement
open CompiledCircuits LedgerRules.ChainCircuits
variable (pk : W) (V : Validator)
/-- V takes these parts for inner kinds (unfolding of mkR) -/
def Inned : Prop := (∀ f κ fl y, ¬ y.headD 0 < 3 → V.acc f κ fl y = accI pk f y) ∧ V.lanes = lanesI pk ∧ ∀ i : Fin 512, 192 ≤ i.1 → V.code i = codeI i ∧ (∀ fl, V.rows fl i = rowsI pk i) ∧
  (∀ fl ad v, V.more fl ad i v = (moreI pk i (v.getD · 0)).take v.length) ∧ ∀ z : Shown, z.kind = i → V.pass z = passI z
/-- the port words be are bits -/
def Bits (σ : ℕ → TowerField.K) : Prop := ∀ j < 8, σ (204 + 6 * j) = 0 ∨ σ (204 + 6 * j) = 1
/-- The parent's rows hold on w, its block calls are in C, the item is owed, the nodes of L meet their rows. -/
def Par (form : ℕ) (T : Array RowChecker.Row) (cap : ℕ) (m : HiddenVerifierText.Map) (w : ℕ → TowerField.K) (fl : List ByteArray) (L : List Node) : Prop := MaskedVerifierText.Tb Leaf.RealLg T cap w ∧ ∃ C : Set Call,
  (∀ j < cap, (w (256 * j + 167)).getLsbD 56 → InnerProofs.cal (RowChecker.blk w j) ∈ C) ∧ Owed V C fl [InnerProofs.item form (w ∘ m.c)] L ∧ ∀ e ∈ L, V.sat fl e
/-- Then a table t meets the relation if be are bits, and the calls of its rows are in lanes0 or the lanes of L; in InEndS a flagged service row's calls are in the lanes of L and its links are in more. -/
def InEndH : Prop := okI pk = true → ∀ T cap find pv m p Ly w fl L, HiddenChild.checkAsk (HiddenChild.SP (toW pk)) T cap find pv m p Ly = true → Par V 3 T cap m w fl L → ∃ t,
  let Y : ChildWeights.Tab := ⟨16384, t, fun i => ⟨w (m.c (193 + i))⟩, toW pk, QuadByteHash.p12⟩; (Bits (w ∘ m.c) → Y.Holds) ∧
  ∀ n q, ∀ i < 16384, ∀ c ∈ rowCQuad (opsQuadK n q (toW pk) QuadByteHash.p12) 13 (Y.row i), lanesQuad (toW pk) c.1 c.2 ∈ lanes0 pk ++ L.flatMap V.ins
def InEndS : Prop := okI pk = true → ∀ T cap find pv m p Ly w fl ad L, ServiceTables.checkAsk (ServiceTables.SP (toW pk)) T cap find pv m p Ly = true → Par V 4 T cap m w fl L → ∃ t,
  let Y : ChildRows.Tab := ⟨4096, t, fun i => ⟨w (m.c (193 + i))⟩, toW pk, QuadByteHash.p12⟩; (Bits (w ∘ m.c) → Y.Holds) ∧ ∀ i < 4096, Y.s2 i 24 = true →
    (link (t i) ⊆ L.flatMap fun e => V.more fl ad e.kind e.v) ∧
    ∀ n q, ∀ c ∈ rowCQuad (opsQuadK n q (toW pk) QuadByteHash.p12) 13 (Y.row i), lanesQuad (toW pk) c.1 c.2 ∈ L.flatMap V.ins
/-- For the test: an item with bits and a table that holds meet the rows. -/
def InMet : Prop := ∀ fl (y v : List U) (i : Fin 512), (∀ j < 8, y.getD (54 + 6 * j) 0 ≤ 1) →
  (256 ≤ i.1 ∧ ChildWeights.Tab.Holds ⟨16384, HistoryProof.T (v.getD · 0), fun j => y.getD (43 + j) 0, toW pk, QuadByteHash.p12⟩ ∨ 192 ≤ i.1 ∧ i.1 < 256 ∧ ChildRows.Tab.Holds ⟨4096, ServiceProof.T (v.getD · 0), fun j => y.getD (43 + j) 0, toW pk, QuadByteHash.p12⟩) → V.sat fl ⟨y, i, v⟩
def InLow : Prop := ∀ i, (∀ r ∈ rowsI pk i, Deg 2 r) ∧ (∀ g ∈ lanesI pk i, ∀ j, Deg 1 (g j)) ∧ ∀ l q j, Deg 1 ((codeI i l).enc q j) ∧ Deg 2 ((codeI i l).dec j)
def InFew : Prop := ∀ i l, let K := codeI i l; (K.n ≤ 2 ^ 26 ∧ K.k ≤ 2 ^ 30 ∧ K.w ≤ 2 ^ 12 ∧ K.route K.n ≠ []) ∧
  ∀ s : ℕ → List U, {v : Table | v.length = K.k ∧ K.a ≤ {q < K.n | K.at v q = s q}.encard}.encard ≤ 2 ^ 30
def ShortListsI : Prop := ∀ A i j v, (kidsI pk A j v).length ≤ 1 ∧ (kidsI pk A j v).flatten.length ≤ 2 ^ 19 ∧ (lanesI pk i).length ≤ 2 ^ 20 ∧ (rowsI pk i).length ≤ 2 ^ 36
end ReadStatement
