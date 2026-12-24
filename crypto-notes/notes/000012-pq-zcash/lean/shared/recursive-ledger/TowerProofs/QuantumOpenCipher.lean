import TowerProofs.CipherCallers
import TowerProofs.SealTopOracle
/-! G with its cipher open both ways, quantum: G(z) is a part of E_z(p); the slice has one point a key. -/
open Finset Classical Function
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
namespace TowerProofs
open HashProofs.CompressedOracleModel
section
variable {X X' Y Y' W : Type} [Fintype X] [Fintype X'] [Fintype Y] [Fintype Y'] [Fintype W] [Nonempty Y'] (ι : X → X') (r : Y' ≃ Y × W)
/-- the database of the cells ι x, each value cut to its first part -/
def dn (D : DB X' Y') : DB X Y := fun x => (D (ι x)).map fun y => (r y).1
/-- more cells and longer values keep the premises -/
theorem QI.map (i : Injective ι) {T E e n} (h : QI T E e n) : QI T (fun D => E (dn ι r D)) e n := by
  obtain ⟨P, Bd, p0, p1, p2, p3, e0, n0⟩ := h
  obtain ⟨y0, w0⟩ := r (Classical.arbitrary _); have : Nonempty Y := ⟨y0⟩; have : Nonempty W := ⟨w0⟩
  have N : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have M : (1 : ℝ) ≤ Fintype.card W := by exact_mod_cast Fintype.card_pos
  have c : (Fintype.card Y' : ℝ) = Fintype.card Y * Fintype.card W := by rw [Fintype.card_congr r, Fintype.card_prod, Nat.cast_mul]
  have k : ∀ L : Finset Y, (#{y | (r y).1 ∈ L} : ℝ) = #L * Fintype.card W := fun L => by
    rw [← Nat.cast_mul, ← card_univ, ← card_product]; exact congrArg _ (card_equiv r (by simp))
  have z : 0 ≤ n := le_trans (by positivity) n0
  have s : ∀ D, size (dn ι r D) ≤ size D := fun D => card_le_card_of_injOn ι (fun a m => by simpa [dn] using m) i.injOn
  have u : ∀ D x c, dn ι r (update D (ι x) c) = update (dn ι r D) x (c.map fun y => (r y).1) := fun D x c => funext fun a => by by_cases e : a = x <;> simp [dn, e, i.eq_iff]
  have v : ∀ D x c, (¬ ∃ a, ι a = x) → dn ι r (update D x c) = dn ι r D := fun D x c m => funext fun a => by rw [dn, update_of_ne fun e => m ⟨a, e⟩]; rfl
  refine ⟨fun D => P (dn ι r D), fun D g => ∃ x, ι x = g.1 ∧ Bd (dn ι r D) (x, (r g.2).1), p0, fun _ => p1 _, fun D x a b => ?_, ⟨fun D g a ⟨x, b, d⟩ => p3.1 _ _ (by simp [dn, b, a]) d, fun D x a b => ?_⟩, e0,
    le_trans (by rw [c]; gcongr; exact le_mul_of_one_le_right N.le M) n0⟩ <;> by_cases m : ∃ a, ι a = x
  · obtain ⟨x, rfl⟩ := m
    refine le_trans (le_of_eq ?_) (p2 _ x (by simp [dn, a]) ((s D).trans_lt b))
    rw [c, ← mul_div_mul_right _ (Fintype.card Y : ℝ) (zero_lt_one.trans_le M).ne', flips, flips, ← k]; simp only [u, mf, mem_univ, true_and]; rfl
  · simp only [v D x _ m, flips, not_true, filter_false, card_empty, Nat.cast_zero, zero_div]; split <;> positivity
  · obtain ⟨x, rfl⟩ := m
    obtain ⟨L, l, f⟩ := p3.2 _ x (by simp [dn, a]) ((s D).trans_lt b)
    refine ⟨univ.filter fun y => (r y).1 ∈ L, by rw [k, c, ← mul_assoc]; gcongr, fun y m => ?_⟩
    have f := f (r y).1 (by simpa using m); simp only [u]
    exact ⟨fun p => (f.1 p).imp_right fun b => ⟨x, rfl, b⟩, fun g a => exists_congr fun x => and_congr_right fun b => f.2 _ (by simp [dn, b, a])⟩
  · exact ⟨∅, by simp; positivity, fun y _ => by simp only [v D x _ m]; exact ⟨.inl, fun _ _ => trivial⟩⟩
end
namespace GSeal
open Rows (In Out)
attribute [-instance] Rows.instDecidableEqD Rows.instDecidableEqIn Rows.instDecidableEqOut
variable {W R : Type} [Fintype W] [Fintype R] (p : W) (φ : W ≃ Out × R)
/-- the place of a call in its cell -/
def plc (z : In) : Option (Fin 1024) := if kind z = 2 ∧ jj z ≠ 0 then some ⟨jj z - 1, by unfold jj; omega⟩ else none
theorem own_plc (z : In) : (plc z).elim (own z) (fun j => setJ (own z) (j + 1)) = z := by
  unfold own plc; split_ifs with a b b
  · show setJ (setJ z 0) (jj z - 1 + 1) = z; rw [setJ_setJ z (by omega), Nat.sub_add_cancel (by omega), setJ_self]
  · omega
  · show setJ z 0 = z; rw [← show jj z = 0 by omega, setJ_self]
  · rfl
noncomputable def mG : Slc In W (In ⊕ In × W) (Option (Fin 1024) → W) (Option (Fin 1024)) Unit where
  S x := x.2 = p
  ow x := if x.2 = p then (.inl (own x.1), plc x.1) else (.inr x, none)
  inj x y e := by
    dsimp only at e; split_ifs at e with a b b <;> simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and] at e
    exacts [Prod.ext (by rw [← own_plc x.1, e.1, e.2, own_plc]) (a.trans b.symm), e.1]
  J _ := False
  ρ := (Equiv.prodUnique _ _).symm
  po _ := .refl _
/-- a cell of states = a cell of G and the parts that G drops -/
def rG : (Option (Fin 1024) → W) ≃ Cell × (Option (Fin 1024) → R) := ((Equiv.piCongrRight fun _ => φ).trans (Equiv.arrowProdEquivProdArrow ..)).trans (Equiv.piOptionEquivProd.prodCongr (.refl _))
/-- q forward, b backward queries and c calls to E: the measured record of G is off Ev and holds the called pairs of the slice -/
theorem qe [Nonempty W] {q b c : ℕ} {Ev : Finset (In × Cell) → Prop} {e n : ℝ} (h : QI (q + c) (fun D => Ev (db ∅ D)) e n) : let ν : ℝ := 1 / Fintype.card W
    (mG p).QE q b c (fun _ L D => let Z := db ∅ (dn .inl (rG φ) D); ¬ Ev Z ∧ ∀ k v, L ((k, p), v) → prim (· ∈ Z) (k, (φ v).1)) (2 * (q + b + c) * √ν)
      ((amp q c e n + b * (4 * √(2 * ν))) ^ 2 + 2 * c / Fintype.card (Option (Fin 1024) → W)) := by
  have := (mG p).cipher (q := q) (b := b) (c := c) (e := e) (n := n) (ν := 1 / Fintype.card W) (fun k => by simpa [mG] using card_le_one.2 fun _ x _ y => (mf.1 x).2.trans (mf.1 y).2.symm) (Ev := fun _ D => Ev (db ∅ (dn .inl (rG φ) D))) (β := 0) (div_nonpos_of_nonpos_of_nonneg (Nat.cast_nonpos.2 (card_eq_zero.2 (eq_empty_of_forall_notMem fun _ m => (mf.1 m).2 (h.map _ (rG φ) Sum.inl_injective)))) (Nat.cast_nonneg _))
    (Gd := fun _ L D => let Z := db ∅ (dn .inl (rG φ) D); ¬ Ev Z ∧ ∀ k v, L ((k, p), v) → prim (· ∈ Z) (k, (φ v).1)) fun _ L D a g => ⟨a, fun k v l => by
      obtain ⟨y, a, d⟩ := g _ l rfl
      obtain rfl : y (plc k) = v := by simpa [mG, Slc.rd] using d
      simp only [mG, if_true] at a
      exact ⟨(rG φ y).1, by simp [db, dn, a], by unfold val plc; split <;> rfl⟩⟩
  rwa [add_zero] at this
#print axioms qe
end GSeal
end TowerProofs
