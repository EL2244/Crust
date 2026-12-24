import TowerProofs.TreePrograms
/-! The digests of the prototype's close are not those of the model's registry. Words have 64 bits. -/
namespace OneProof.Layout
open TowerProofs TowerField Leaf
variable {c : Cfg} {Is : String → List K → Dg → Prop}
/-- no two evaluated hashes have one value -/
def One (Is : String → List K → Dg → Prop) : Prop := ∀ n m n' m' y, Is n m y → Is n' m' y → m = m'
/-- The prototype's cut and list step hash the bits first. The model's cut then needs a list digest that starts with these bits. -/
theorem cut_order (o : One Is) {n b0 b1 r cd g d S p} (i : Is n (b0 :: b1 :: r) cd) (h : Regy.CutP c Is g d S cd p) : d.a = b0 ∧ d.b = b1 := by
  obtain ⟨b, j, -⟩ := h
  have := o _ _ _ _ _ j i
  simp only [D.l, List.cons_append, List.cons.injEq] at this
  exact ⟨this.1, this.2.1⟩
/-- The model's product over k ≥ 2 children hashes at least 4 + 4 k words. The prototype hashes 2 + 4 k for k = 4, 16 and 32, and 16 for the four parts of a block. -/
theorem product_short (o : One Is) {X : Type} {n m d rk p} {chs : List X} {ch l} (i : Is n m d) (k : 2 ≤ l.length) (s : m.length < 4 + 4 * l.length) :
    ¬ Regy.Fold c Is rk chs ch l d p := by
  rintro ⟨bw, sw, a, -, j, -⟩
  have e := congrArg List.length (o _ _ _ _ _ j i)
  simp only [List.length_append, flat_len, List.length_map, a, hb, if_neg (show l.length ≠ 1 by omega)] at e
  omega
/-- One hash of 66 words, two with all bits set and then zeros: it has one reading, and is neither a cut over the zero digest nor a product over 16 children. -/
theorem met (c : Cfg) (y g p : Dg) (S) (l : List (Dg × Dg)) (k : l.length = 16) : let m : List K := -1 :: -1 :: List.replicate 64 0
    let Is : String → List K → Dg → Prop := fun _ w z => w = m ∧ z = y
    One Is ∧ Is "" m y ∧ ¬ Regy.CutP c Is g ⟨0, 0, 0, 0⟩ S y p ∧ ¬ Regy.Fold c Is 2 [()] () l y p := by
  intro m Is
  have o : One Is := fun _ _ _ _ _ a b => a.1.trans b.1.symm
  have i : Is "" m y := ⟨rfl, rfl⟩
  exact ⟨o, i, fun h => absurd (cut_order (n := "") o i h).1 (by decide), product_short (n := "") o i (by omega) (by rw [k]; decide)⟩
#print axioms cut_order
#print axioms product_short
#print axioms met
end OneProof.Layout
