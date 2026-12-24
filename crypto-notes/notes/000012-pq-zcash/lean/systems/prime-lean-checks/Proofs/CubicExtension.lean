import Proofs.GaloisField64
import LedgerSpec.SetNames
/-! BitVec 192 with xor and fmul is a field: y^3 + y + 1 has no root in GF(2^64). -/
open Polynomial
namespace PrimeDesign.F192
abbrev V := BitVec 192
abbrev K := F64.G
@[ext] structure G where w : V deriving DecidableEq
instance : Add G := ⟨fun a b => ⟨a.w ^^^ b.w⟩⟩
instance : Mul G := ⟨fun a b => ⟨fmul a.w b.w⟩⟩
instance : Zero G := ⟨⟨0⟩⟩
instance : One G := ⟨⟨1⟩⟩
instance : Neg G := ⟨id⟩
def G.l (a : G) (i : ℕ) : K := ⟨a.w.extractLsb' (64 * i) 64⟩
theorem l_ext {a b : G} (h0 : a.l 0 = b.l 0) (h1 : a.l 1 = b.l 1) (h2 : a.l 2 = b.l 2) : a = b := by
  have h0 := congrArg (·.w.toNat) h0; have h1 := congrArg (·.w.toNat) h1; have h2 := congrArg (·.w.toNat) h2
  simp only [G.l, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at h0 h1 h2
  have := a.w.isLt; have := b.w.isLt
  exact G.ext (BitVec.eq_of_toNat_eq (by omega))
theorem add_l (a b : G) (i) : (a + b).l i = a.l i + b.l i := F64.G.ext BitVec.extractLsb'_xor
theorem cat (x y z : BitVec 64) : (x ++ y ++ z).extractLsb' (64 * 0) 64 = z ∧ (x ++ y ++ z).extractLsb' (64 * 1) 64 = y ∧ (x ++ y ++ z).extractLsb' (64 * 2) 64 = x := by
  refine ⟨?_, ?_, ?_⟩ <;> refine BitVec.eq_of_getLsbD_eq fun i h => ?_ <;> simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, h, decide_true, Bool.true_and]
  · rw [Nat.mul_zero, Nat.zero_add, ite_eq_left h]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), show 64 * 2 + i - 64 - 64 = i by omega]
theorem mul_l (a b : G) : (a * b).l 0 = a.l 0 * b.l 0 + a.l 1 * b.l 2 + a.l 2 * b.l 1 ∧
    (a * b).l 1 = a.l 0 * b.l 1 + a.l 1 * b.l 0 + a.l 1 * b.l 2 + a.l 2 * b.l 1 + a.l 2 * b.l 2 ∧
    (a * b).l 2 = a.l 0 * b.l 2 + a.l 1 * b.l 1 + a.l 2 * b.l 0 + a.l 2 * b.l 2 :=
  ⟨F64.G.ext (cat _ _ _).1, F64.G.ext (cat _ _ _).2.1, F64.G.ext (cat _ _ _).2.2⟩
noncomputable def f : K[X] := X ^ 3 - X - 1
theorem f_deg : f.natDegree = 3 := by unfold f; compute_degree!
theorem f_irr : Irreducible f := irreducible_of_degree_le_three_of_not_isRoot (by rw [f_deg]; decide) fun r hr => by
  have h1 : r ^ 3 = r + 1 := by simp only [f, IsRoot, eval_sub, eval_pow, eval_X, eval_one] at hr; linear_combination hr
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have h7 : r ^ 7 = 1 := by linear_combination (r ^ 4 + r ^ 2 + r + 1) * h1 + (r ^ 2 + r) * h2
  have h3 := FiniteField.pow_card r
  rw [F64.card, show 2 ^ 64 = 7 * 2635249153387078802 + 2 by norm_num, pow_add, pow_mul, h7, one_pow, one_mul] at h3
  exact one_ne_zero (α := K) (by linear_combination (r + 1) * h3 - h1)
instance : Fact (Irreducible f) := ⟨f_irr⟩
noncomputable def ev (a : G) : AdjoinRoot f := AdjoinRoot.mk f (C (a.l 0) + C (a.l 1) * X + C (a.l 2) * X ^ 2)
theorem ev_add (a b : G) : ev (a + b) = ev a + ev b := by simp only [ev, add_l, map_add, map_mul]; ring
theorem ev_mul (a b : G) : ev (a * b) = ev a * ev b := by
  rw [ev, ev, ev, ← map_mul, AdjoinRoot.mk_eq_mk, (mul_l a b).1, (mul_l a b).2.1, (mul_l a b).2.2]
  exact ⟨-(C (a.l 1) * C (b.l 2) + C (a.l 2) * C (b.l 1) + C (a.l 2) * C (b.l 2) * X), by simp only [f, map_add, map_mul]; ring⟩
theorem ev_zero : ev 0 = 0 := by rw [ev, show G.l 0 0 = 0 from rfl, show G.l 0 1 = 0 from rfl, show G.l 0 2 = 0 from rfl]; simp
theorem ev_one : ev 1 = 1 := by rw [ev, show G.l 1 0 = 1 from rfl, show G.l 1 1 = 0 from rfl, show G.l 1 2 = 0 from rfl]; simp
theorem ev_inj : Function.Injective ev := fun a b e => by
  have z := eq_zero_of_dvd_of_natDegree_lt (AdjoinRoot.mk_eq_mk.mp e) (by rw [f_deg, Nat.lt_succ_iff]; compute_degree)
  have z := sub_eq_zero.mp z
  have h0 := congrArg (coeff · 0) z; have h1 := congrArg (coeff · 1) z; have h2 := congrArg (coeff · 2) z
  simp [coeff_C, coeff_X, coeff_X_pow] at h0 h1 h2
  exact l_ext h0 h1 h2
instance ring : CommRing G := CommRing.ofMinimalAxioms (fun _ _ _ => ev_inj (by simp only [ev_add, add_assoc])) (fun _ => ev_inj (by rw [ev_add, ev_zero, zero_add]))
  (fun _ => G.ext BitVec.xor_self) (fun _ _ _ => ev_inj (by simp only [ev_mul, mul_assoc])) (fun _ _ => ev_inj (by simp only [ev_mul, mul_comm]))
  (fun _ => ev_inj (by rw [ev_mul, ev_one, one_mul])) fun _ _ _ => ev_inj (by simp only [ev_mul, ev_add, mul_add])
def finEquiv : G ≃ Fin (2 ^ 192) := ⟨fun a => a.w.toFin, fun n => ⟨.ofFin n⟩, fun _ => rfl, fun _ => rfl⟩
instance : Finite G := .of_equiv _ finEquiv.symm
noncomputable instance : Fintype G := .ofFinite G
instance : IsDomain G := Function.Injective.isDomain (⟨⟨⟨ev, ev_one⟩, ev_mul⟩, ev_zero, ev_add⟩ : G →+* AdjoinRoot f) ev_inj
noncomputable instance : Field G := (Finite.isField_of_domain G).toField
end PrimeDesign.F192
