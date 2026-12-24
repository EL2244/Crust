import TowerZeroKnowledge.LeafZkInstance
import TowerZeroKnowledge.SealedTreeCosets
/-! The built column: 8 (n + 3) symbols are n + 3 cells of K (what T s is added to) and also 8 n + 20 pinned symbols and one value of U0 in k (for one built shape, n = 39). -/
open Finset Classical Polynomial
set_option linter.constructorNameAsVariable false
namespace TowerProofs.CellTableRel
open TowerField
attribute [local irreducible] instFintypeQ
local notation "ι" => algebraMap F16 Q
theorem pw_ksq : ∀ n (x : Q), @Eq Q (x ^ 2 ^ n) (Q.ksq n x) := fun n => by
  induction n with
  | zero => exact pow_one
  | succ n ih => intro x; rw [pow_succ' 2, pow_mul, ih, sq, mul_k]; rfl
theorem th64 : thQ ∈ fix Q 64 := mem_fix.mpr ((pw_ksq 64 _).trans (show Q.ksq 64 0xda7b3ea2b391b4698187d87b4f75eff8#128 = 0xda7b3ea2b391b4698187d87b4f75eff8#128 by decide +kernel))
theorem th32 : thQ ∉ fix Q 32 := fun h => (show Q.ksq 32 0xda7b3ea2b391b4698187d87b4f75eff8#128 ≠ 0xda7b3ea2b391b4698187d87b4f75eff8#128 by decide +kernel) ((pw_ksq 32 _).symm.trans (mem_fix.mp h))
theorem ind4 {K : Type} [Field K] [Fintype K] [CharP K 2] {cb} (hC : Cantor (K := K) cb) (q : Fintype.card K = 2 ^ 128) {z : K} (h : z ∉ fix K 32) : LinearIndependent (fix K 16) fun j : Fin 4 => z ^ (j : ℕ) := by
  have r : Module.finrank (fix K 16) K = 8 := by
    have := Module.card_eq_pow_finrank (K := fix K 16) (V := K); rw [q, card16 hC, ← pow_mul] at this
    have := Nat.pow_right_injective (le_refl 2) this; omega
  have i : IsIntegral (fix K 16) z := Algebra.IsIntegral.isIntegral z
  have d : 4 ≤ (minpoly (fix K 16) z).natDegree := by
    by_contra n
    have dv : (minpoly (fix K 16) z).natDegree ∣ 8 := r ▸ minpoly.degree_dvd i
    have := Fintype.ofFinite (IntermediateField.adjoin (fix K 16) {z})
    have c := Module.card_eq_pow_finrank (K := fix K 16) (V := IntermediateField.adjoin (fix K 16) {z})
    have p := congrArg Subtype.val (FiniteField.pow_card (IntermediateField.AdjoinSimple.gen (fix K 16) z))
    rw [c, IntermediateField.adjoin.finrank i, card16 hC, ← pow_mul] at p
    generalize (minpoly (fix K 16) z).natDegree = d at *
    have := Nat.le_of_dvd (by norm_num) dv
    have := fix_mul (2 / d) (mem_fix.mpr (show z ^ 2 ^ (16 * d) = z by simpa using p))
    interval_cases d <;> first | exact h this | omega
  exact (linearIndependent_pow (K := fix K 16) z).comp (Fin.castLE d) (Fin.castLE_injective d)
theorem fix_le {K : Type} [Field K] [Fintype K] [CharP K 2] {n} (h : 0 < n) : Fintype.card (fix K n) ≤ 2 ^ n := by
  by_contra l
  have N1 : 1 < 2 ^ n := Nat.one_lt_two_pow h.ne'
  refine FiniteField.X_pow_card_sub_X_ne_zero K N1 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun x : fix K n => (x : K)) Subtype.val_injective (fun x => ?_) ?_)
  · simpa [sub_eq_zero] using mem_fix.mp x.2
  · rw [FiniteField.X_pow_card_sub_X_natDegree_eq K N1]; omega
theorem bij4 {K : Type} [Field K] [Fintype K] [CharP K 2] {cb} (hC : Cantor (K := K) cb) (q : Fintype.card K = 2 ^ 128) {z : K} (h : z ∉ fix K 32) (u : (Fin 4 → fix K 16) →+ fix K 64)
    (e : ∀ a, (u a : K) = ∑ j : Fin 4, z ^ j.1 * algebraMap _ K (a j)) : Function.Bijective u := by
  have i : Function.Injective u := (injective_iff_map_eq_zero _).mpr fun a y => funext (Fintype.linearIndependent_iff.mp (ind4 hC q h) a
    (Eq.trans (sum_congr rfl fun j _ => by rw [Algebra.smul_def, mul_comm]) ((e a).symm.trans (congrArg Subtype.val y))))
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨i, le_antisymm (Fintype.card_le_of_injective _ i) ((fix_le (by omega)).trans (le_of_eq ?_))⟩
  rw [Fintype.card_fun, card16 hC, Fintype.card_fin, ← pow_mul]
noncomputable def u4 : (Fin 4 → F16) →+ fix Q 64 := AddMonoidHom.mk' (fun a => ⟨∑ j, thQ ^ j.1 * ι (a j), sum_mem fun j _ => mul_mem (pow_mem th64 _) (f16_64 _)⟩)
  fun a b => Subtype.ext (by simp [mul_add, sum_add_distrib])
/-- four uniform symbols give a uniform value of U0 -/
theorem u4_bij : Function.Bijective u4 := bij4 cantorQ card_Q th32 u4 fun _ => rfl
variable (n : ℕ)
noncomputable def cells : (Fin (8 * n + 24) → F16) →+ (Fin (n + 3) → Q) := AddMonoidHom.mk' (fun y i => ∑ j : Fin 8, Q.of 2 ^ j.1 * ι (y ⟨8 * i + j, by omega⟩))
  fun a b => funext fun i => by simp [mul_add, sum_add_distrib]
noncomputable def colm : (Fin (8 * n + 24) → F16) →+ (Fin (8 * n + 4 + 16) → F16) × fix Q 64 :=
  AddMonoidHom.mk' (fun y => (fun i => y ⟨if i.1 < 8 * n + 4 then i else i + 4, by split_ifs <;> omega⟩, u4 fun j => y ⟨8 * n + 4 + j, by omega⟩))
  fun a b => Prod.ext rfl (u4.map_add _ _)
theorem cells_bij : Function.Bijective (cells n) := by
  obtain ⟨b, hb⟩ := basis8 cantorQ card_Q X_out
  have e : ∀ y i, cells n y i = ∑ j : Fin 8, y ⟨8 * i + j, by omega⟩ • b j := fun y i => by
    simp only [cells, AddMonoidHom.mk'_apply, hb, Algebra.smul_def, mul_comm]
  refine ⟨(injective_iff_map_eq_zero _).mpr fun y z => funext fun k => ?_, fun c => ⟨fun k => b.repr (c ⟨k / 8, by omega⟩) ⟨k % 8, by omega⟩, funext fun i => ?_⟩⟩
  · have := Fintype.linearIndependent_iff.mp b.linearIndependent _ ((e y ⟨k / 8, by omega⟩).symm.trans (congrFun z _)) ⟨k % 8, by omega⟩
    simp only [Nat.div_add_mod] at this; exact this
  · rw [e, ← b.sum_repr (c i)]
    exact sum_congr rfl fun j _ => by simp only [show (8 * i.1 + j.1) / 8 = i by omega, show (8 * i.1 + j.1) % 8 = j by omega]
theorem colm_bij : Function.Bijective (colm n) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun y z => funext fun k => ?_, fun ⟨e, v⟩ => ?_⟩
  · have a := congrFun (congrArg Prod.fst z)
    have b := congrFun ((injective_iff_map_eq_zero _).mp u4_bij.1 _ (congrArg Prod.snd z))
    by_cases p : k.1 < 8 * n + 4
    · exact Eq.trans (congrArg y (Fin.ext (by simp [p]))) (a ⟨k, by omega⟩)
    by_cases q : k.1 < 8 * n + 8
    · exact Eq.trans (congrArg y (Fin.ext (by simp; omega))) (b ⟨k - (8 * n + 4), by omega⟩)
    · exact Eq.trans (congrArg y (Fin.ext (by simp only; split_ifs <;> omega))) (a ⟨k - 4, by omega⟩)
  · obtain ⟨a, rfl⟩ := u4_bij.2 v
    refine ⟨fun k => if k.1 < 8 * n + 4 then ex0 e k else if k.1 < 8 * n + 8 then ex0 a (k - (8 * n + 4)) else ex0 e (k - 4), Prod.ext (funext fun i => ?_) (congrArg u4 (funext fun j => ?_))⟩
    · show (if _ then _ else _) = e i
      by_cases p : i.1 < 8 * n + 4
      · simp only [p, if_true, ex0, dif_pos i.2]
      · simp only [p, if_false, if_neg (show ¬ i.1 + 4 < 8 * n + 4 by omega), if_neg (show ¬ i.1 + 4 < 8 * n + 8 by omega), Nat.add_sub_cancel, ex0, dif_pos i.2]
    · simp only [if_neg (show ¬ 8 * n + 4 + j.1 < 8 * n + 4 by omega), if_pos (show 8 * n + 4 + j.1 < 8 * n + 8 by omega), Nat.add_sub_cancel_left, ex0, dif_pos j.2]
/-- cells to column -/
noncomputable def Ec : (Fin (n + 3) → Q) ≃+ (Fin (8 * n + 4 + 16) → F16) × fix Q 64 := (AddEquiv.ofBijective _ (cells_bij n)).symm.trans (AddEquiv.ofBijective _ (colm_bij n))
theorem Ec_cells (y) : Ec n (cells n y) = colm n y := congrArg (colm n) ((AddEquiv.ofBijective _ (cells_bij n)).symm_apply_apply y)
#print axioms Ec_cells
end TowerProofs.CellTableRel
