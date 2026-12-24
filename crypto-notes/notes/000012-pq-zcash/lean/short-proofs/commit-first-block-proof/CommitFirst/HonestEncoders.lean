import CommitFirst.CheckerTreeWalk
import CommitFirst.LevelRoutineRefinement
import CommitFirst.SymbolicFront
/-! Encoders for the honest prover: every element, symbol, polynomial and table has lanes, columns and paths. -/
set_option autoImplicit false
set_option linter.deprecated false
open Finset Polynomial
namespace CommitFirst.ByteVerifier
open TerminalVerifier (F D4)
open SampledLists SampledLists.BuiltInstances
theorem enc_el (f : ℕ → F) (n) : ∃ m : Ln, m.size = 2 * n ∧ ∀ i < n, mL m i = f i :=
  ⟨tab (2 * n) fun j => if j % 2 = 0 then (f (j / 2)).lo else (f (j / 2)).hi, tab_size _ _, fun i h => by
    rw [mL, tab_get _ (by omega), tab_get _ (by omega), if_pos (by omega), if_neg (by omega), show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega]⟩
theorem enc_d4 (f : ℕ → D4) (n) : ∃ m : Ln, m.size = 4 * n ∧ ∀ j < n, d4 m (4 * j) = f j :=
  ⟨tab (4 * n) fun i => Lane4.at (f (i / 4)) (i % 4), tab_size _ _, fun j h => by
    simp (disch := omega) only [d4, tab_get, Nat.mul_add_mod, Nat.mul_mod_right, Nat.mul_add_div, Nat.mul_div_cancel_left]; rfl⟩
theorem pol_onto {p : E[X]} {n : ℕ} (h : p.degree < n) : ∃ f : ℕ → E, ∑ e ∈ Finset.range n, f e • XX E e = p := by
  obtain ⟨a, e⟩ := span_X (Xc := fun c : Fin n => XX E c) (fun c => XX_degree c) p h
  exact ⟨fun i => if k : i < n then a ⟨i, k⟩ else 0, by rw [e, Finset.sum_range]; simp⟩
section
variable (G : In → Out) (lane id w : ℕ) (col : ℕ → Ln)
def dgs : ℕ → ℕ → D4
  | 0, y => (wk G (colB lane id y w (col y)) ⟨d4 (pad (col y) 4) 0, {}⟩).d
  | h + 1, y => (G ⟨tg lane 3 (id + h + 1) y 0, iv, dgs h (2 * y), dgs h (2 * y + 1)⟩).d
def trm' : ℕ → ℕ → Tm
  | 0, y => tw G [] (colB lane id y w (col y)) ⟨d4 (pad (col y) 4) 0, {}⟩ .leaf
  | h + 1, y => .node ⟨0, iv, iv, iv⟩ (cel G ⟨0, iv, iv, iv⟩) .leaf (trm' h (2 * y)) (trm' h (2 * y + 1))
lemma sh2 (x h : ℕ) : if x.testBit h then 2 * x >>> (h + 1) + 1 = x >>> h ∧ 2 * x >>> (h + 1) = x >>> h ^^^ 1
    else 2 * x >>> (h + 1) = x >>> h ∧ 2 * x >>> (h + 1) + 1 = x >>> h ^^^ 1 := by
  rw [Nat.shiftRight_succ, Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
  generalize x >>> h = y
  have a : (y ^^^ 1) / 2 = y / 2 := by simp [Nat.xor_div_two]
  have b := Nat.xor_mod_two_eq_one (a := y) (b := 1)
  generalize y ^^^ 1 = z at *
  split <;> rename_i c <;> simp only [decide_eq_true_eq, iff_true] at c b <;> omega
lemma down_tr (x) : ∀ h, down x h (trm' G lane id w col h (x >>> h)) = trm' G lane id w col 0 x
  | 0 => rfl
  | h + 1 => by
    have := sh2 x h
    rw [← down_tr x h, trm'.eq_2, down]
    split at this <;> rename_i c <;> simp [c, this.1]
lemma climb_dg {β} (k : D4 → OP β) (x) : ∀ n h, (climb lane k id x ((List.range' h n).map fun h => dgs G lane id w col h (x >>> h ^^^ 1)) h
    (dgs G lane id w col h (x >>> h))).run G = (k (dgs G lane id w col (h + n) (x >>> (h + n)))).run G
  | 0, _ => rfl
  | n + 1, h => by
    have := sh2 x h
    rw [List.range'_succ, List.map_cons, climb, OP.run, show h + (n + 1) = h + 1 + n by omega, ← climb_dg k x n, dgs, node]
    split at this <;> rename_i c
    · rw [if_pos c, if_pos c, this.1, this.2]
    · rw [if_neg c, if_neg c, this.2, this.1]
lemma tb_tr (d x) : tb (trm' G lane id w col d (x >>> d)) d w x = some (pad (col x) w) := by
  obtain ⟨c, bl, z⟩ := List.exists_cons_of_length_pos (l := colB lane id x w (col x)) (by simp [colB])
  have y := congrArg List.length z
  have e := congrArg (List.flatMap fun b => [b.2.1, b.2.2]) z
  rw [colB, List.flatMap_map, show List.flatMap _ _ = _ from pairs (d4 _) 4 _] at e
  simp only [colB, List.length_map, List.length_range, List.length_cons] at y
  rw [tb, down_tr, trm', z, tw, y, Nat.add_sub_cancel, ← Nat.zero_add bl.length, rdc_tw _ _ _ _ _ rfl, Option.map_some,
    ← flat_eq (col x) (w := w) (n := 2 * max 1 ((w + 3) / 8) + 1) (N := 8 * max 1 ((w + 3) / 8) + 4) (by omega) (by omega), List.range_succ_eq_map, List.map_cons, List.map_map]
  exact congrArg (fun l => some (flat l w)) (List.cons_eq_cons.2 ⟨by simp [d4, pad], e.symm⟩)
end
lemma byte (a : UInt64) {s} (h : s < 8) (j) : ((a >>> (8 * s).toUInt64) &&& 255).toBitVec.getLsbD j = (decide (j < 8) && a.toBitVec.getLsbD (8 * s + j)) := by
  rw [UInt64.toBitVec_and, BitVec.getLsbD_and, UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight,
    show BitVec.toNat _ = 8 * s by simp; omega, Bool.and_comm]
  exact congrArg (· && _) (Nat.testBit_two_pow_sub_one 8 j)
variable [Fact (cOk = true)]
/-- the 32 bits of a symbol -/
lemma sv_onto (e : E) : ∃ β : ℕ → Bool, ∀ x : UInt64, (∀ c < 32, x.toBitVec.getLsbD c = β c) → toE (sv x) = e := by
  have li := LinearIndependent.of_comp (IsScalarTower.toAlgHom (ZMod 2) E F).toLinearMap (v := fun i : Fin 32 => toE BS[i.1]!) (by
    convert (li_dual du).comp (Fin.castLE (show 32 ≤ 128 by omega)) (Fin.castLE_injective _) using 1
    funext i
    have := i.2
    show algebraMap E F _ = EB[i.1]!
    rw [toE_eq (cs.1 _ i.2), EB_eq (by omega), Nat.div_eq_of_lt i.2, Nat.mod_eq_of_lt i.2]
    exact (one_mul _).symm)
  let b := basisOfLinearIndependentOfCardEqFinrank li (by simp [rk32])
  refine ⟨fun c => b.repr e (Fin.ofNat 32 c) = 1, fun x h => (algebraMap E F).injective ?_⟩
  rw [toE_eq (sv_mem x), ← b.sum_repr e, map_sum, sv, svm, map_eq, show BS.size = 32 from tab_size _ _, Finset.sum_range]
  refine sum_congr rfl fun c _ => ?_
  rw [TerminalVerifier.F.bit_eq, if_pos (show c.1 < 64 by omega), h c c.2]
  simp only [Fin.ofNat_val_eq_self]
  obtain y | y := (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) (b.repr e c) <;> rw [y]
  · simp
  · rw [one_smul, if_pos (by simp), coe_basisOfLinearIndependentOfCardEqFinrank, toE_eq (cs.1 _ c.2)]
theorem enc_sy (f : ℕ → E) (w) : ∃ m : Ln, m.size = w ∧ ∀ n i, i < n → i < 2 * w → toE (syL m n)[i]! = f i := by
  choose β h using fun i => sv_onto (f i)
  refine ⟨tab w fun j => ⟨mk64 fun b => β (2 * j + b / 32) (b % 32)⟩, tab_size _ _, fun n i a b => ?_⟩
  rw [syL, tab_get _ a, tab_get _ (by omega)]
  refine h i _ fun c l => ?_
  rw [Tx.h32]; split
  · rw [UInt64.toBitVec_and, BitVec.getLsbD_and, mk64_bit _ (by omega), show (0xffffffff : UInt64).toBitVec.getLsbD c = _ from Nat.testBit_two_pow_sub_one 32 c, decide_eq_true l, Bool.and_true]
    congr 1 <;> omega
  · rw [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, show BitVec.toNat _ = 32 from rfl, mk64_bit _ (by omega)]
    congr 1 <;> omega
theorem enc_col (f : ℕ → E) (r) : ∃ c : Ln, ∀ i < r, toE (cols c r)[i]! = f i := by
  choose β h using fun i => sv_onto (f i)
  refine ⟨tab (lanes r) fun l => ⟨mk64 fun b => β (l / 4 * 8 + b / 8) (8 * (l % 4) + b % 8)⟩, fun i a => ?_⟩
  rw [cols, tab_get _ a]
  refine h i _ fun c l => ?_
  have : ∀ k < 4, ∀ j, (((pad (tab (lanes r) fun l => (⟨mk64 fun b => β (l / 4 * 8 + b / 8) (8 * (l % 4) + b % 8)⟩ : UInt64)) (lanes r))[i / 8 * 4 + k]! >>>
      (8 * (i % 8)).toUInt64) &&& 255).toBitVec.getLsbD j = (decide (j < 8) && β i (8 * k + j)) := fun k p j => by
    have q : i / 8 * 4 + k < lanes r := by unfold lanes; omega
    rw [byte _ (by omega), show (pad _ _)[_]! = _ from (tab_get (fun i => Array.getD _ i 0) q).trans (Array.getElem!_eq_getD.symm.trans (tab_get _ q))]
    by_cases u : j < 8; swap; · simp [u]
    rw [mk64_bit _ (by omega)]; congr 2 <;> omega
  simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft, this 0 (by omega), this 1 (by omega),
    this 2 (by omega), this 3 (by omega)]
  interval_cases c <;> simp
theorem commit (G : In → Out) (lane id o d mt r : ℕ) (v : Fin (mt * 2 ^ d) → Fin r → E) :
    ∃ (top : ℕ → D4) (nm : ℕ → Tm) (col : ℕ → Ln) (path : ℕ → List D4), dTb toE o d r _ nm = (v, fun _ => True) ∧ ∀ x < mt * 2 ^ d,
      tb (nm (o + x >>> d)) d (lanes r) x = some (pad (col x) (lanes r)) ∧ ∀ {β : Type} (k : Bool → OP β) l,
        (opens lane k (⟨id, x, lanes r, col x, dz d (path x), top (x >>> d)⟩ :: l)).run G = (opens lane k l).run G := by
  choose col h using fun x => enc_col (fun i => if k : x < mt * 2 ^ d ∧ i < r then v ⟨x, k.1⟩ ⟨i, k.2⟩ else 0) r
  refine ⟨dgs G lane id (lanes r) col d, fun j => trm' G lane id (lanes r) col d (j - o), col,
    fun x => (List.range' 0 d).map fun h => dgs G lane id (lanes r) col h (x >>> h ^^^ 1), ?_, fun x _ => ⟨by simp only [Nat.add_sub_cancel_left, tb_tr], fun k l => ?_⟩⟩
  · simp only [dTb, Nat.add_sub_cancel_left, tb_tr, Option.getD_some, Option.isSome_some, cols, pad_pad]
    exact Prod.ext (funext₂ fun x i => (h x i i.2).trans (dif_pos ⟨x.2, i.2⟩)) rfl
  · rw [opens, leaf, walk_run, show dz d _ = (List.range' 0 d).map fun h => dgs G lane id (lanes r) col h (x >>> h ^^^ 1) from
      List.ext_getElem (by simp [dz]) fun i a b => by simp [dz] at a ⊢; simp [a]]
    exact (climb_dg G lane id _ col _ x d 0).trans (by rw [Nat.zero_add, if_pos rfl])
end CommitFirst.ByteVerifier
#print axioms CommitFirst.ByteVerifier.commit
#print axioms CommitFirst.ByteVerifier.enc_sy
