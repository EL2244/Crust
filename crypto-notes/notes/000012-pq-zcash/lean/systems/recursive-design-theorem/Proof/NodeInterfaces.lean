import Proof.StepInterfaces
import Validator.OuterProofs
import RecursiveGate.RegistryJoin
/-! Interfaces of the node texts. -/
namespace ReadStatement
open RecursiveGate RecursiveVerifier.WholeMessageStep CompiledCircuits CompiledCircuits.DerivationTables
/-- The blocks of a node's table, read as a narrow file's. -/
def tb (A : Adv) (e : Node) : ℕ × Asg := (e.kind.1, NodeTexts.nar A e.kind (tabA e.kind (e.v.getD · 0)))
/-- Two headers of one length with one digest under ka, all calls in C. -/
def HdPair (ka : W) (C : Set Call) : Prop := ∃ m m' : List TowerField.K, m ≠ m' ∧ m.length = m'.length ∧ (128 < m.length ∧ m.length ≤ 256) ∧ (xof realC (toD ka) m 0).1 = (xof realC (toD ka) m' 0).1 ∧
  ∀ n ∈ [m, m'], let y := top realC (toD ka) n; ∀ u ∈ y.1 :: y.2, ofCu u ∈ C
/-- outer codes hold their tables -/
def CodeK : Prop := ∀ i ∈ ids, shB (shapeE i) → 256 * capR i ≤ (codeN (kd i) 0).k
variable (V : Validator)
/-- V takes our code for outer kinds (for mkR: by unfolding, and CodeK) -/
def Noded : Prop := (∀ f κ fl y, y.headD 0 < 3 → V.acc f κ fl y = accN (fl.headD .empty) (dec fl.tail) f κ y) ∧ (∀ fl i, i.1 < 192 → V.rows fl i = rowsN (dec fl) i) ∧
  (∀ fl (i : Fin 512) j, i.1 < 66 → j < capR i → V.live fl i j) ∧ (∀ fl ad (i : Fin 512) v, ∀ A ∈ adv (dec fl) ad, i.1 < 66 → kidsN (dec fl) A i (v.getD · 0) ⊆ V.kids fl ad i v) ∧
  ∀ i ∈ ids, shB (shapeE i) → 256 * capR i ≤ (V.code (kd i) 0).k
/-- A node of L with a true table; its on blocks are among its calls; what it owes is served in L. -/
def Fine (fl : List ByteArray) (ad : ByteArray) (A : Adv) (L : List Node) (e : Node) : Prop := let x := tb A e
  e ∈ L ∧ x.1 ∈ ids ∧ Rows (S := shpR) (dec fl).b A.d.xb x.1 x.2 ∧ (∀ u, GenericNodeText.On (RecursiveGate.Blk (capR x.1) x.2) u → ofCu u ∈ V.calls fl e) ∧
    Owed V {u | u ∈ V.calls fl e} fl (V.kids fl ad e.kind e.v) L ∧ 256 * capR x.1 ≤ e.v.length
def TreeI : Prop := ∀ fl ad A L (U : List Call) y c, let F := dec fl; A ∈ adv F ad → okN F A → Ext V fl ad L → rootOk F (keyOf fl) y → callsN F (keyOf fl) y ⊆ U → Owed V {u | u ∈ U} fl [y] L →
  HdPair F.ka {u | u ∈ L.flatMap (V.calls fl) ++ U} ∨ ∃ X : List Node, (∀ e ∈ X, Fine V fl ad A L e) ∧ FrameRows.Links ((X.map (tb A)).map (DerivationTables.ob (S := shpR) c F.b A.d.f true)) ∧
    ∃ w, (65, w) ∈ X.map (tb A) ∧ toD (ReadStatement.w4 y 3) = Leaf.d4 w 169
/-- Every node of L meets its rows. -/
theorem Ext.sat {V fl ad} : ∀ {L}, Ext V fl ad L → ∀ e ∈ L, V.sat fl e
  | _ :: _, h, _, .head _ => h.1
  | _ :: _, h, e, .tail _ m => h.2.2.sat e m
/-- Sizes. -/
def ShortListsN : Prop := ∀ F A i v, (kidsN F A i v).length ≤ 33 ∧ (kidsN F A i v).flatten.length ≤ 2 ^ 29 + 2 ^ 25 ∧ ∀ j, (rowsN F j).length ≤ 2 ^ 36
end ReadStatement
