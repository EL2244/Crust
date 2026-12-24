import TowerProofs.CircuitPrograms
import WordProgramProof.WordPrograms
import TowerProofs.IopToolkit
/-! The rows of a word program on bits, as one linear form in the bits of the witness. -/
open Finset Classical
namespace TowerProofs.SlotPrograms
variable {K : Type} [Field K]
def bK (b : Bool) : K := if b then 1 else 0
/-- weight of bit l of a word under one piece; g a x = weight of bit x of operand a -/
def Pc.kern (p : Pc) (g : ℕ → ℕ → K) (l : ℕ) : K := let x := (l + p.r) % 64; let q := (x + 63) % 64
  if p.m0.testBit x then (if p.m1.testBit x then ∑ a ∈ range 3, if p.f.testBit a then g a x else 0 else 0) + if p.f.testBit 3 ∧ p.m2.testBit q then g 2 q else 0 else 0
/-- word i of a table of bits (symbol j, bit I) -/
noncomputable def wds (b : ℕ → ℕ → K) (i : ℕ) : W := .ofNat 64 (Nat.ofBits fun l : Fin 64 => b (i / 2) (64 * (i % 2) + l) = 1)
namespace Prog
variable (P : Prog)
def kern (g : ℕ → ℕ → K) (k l : ℕ) : K := ((P.kinds.getD k []).map (·.kern g l)).sum
def row (c : ℕ) : List (ℕ × ℕ) := P.rows.getD c []
/-- bit l of operand a of row c -/
noncomputable def opK (a : ℕ) (b : ℕ → ℕ → K) (u : ℕ → W) (c l : ℕ) : K := bK ((P.op a (P.env (wds b) u) (P.row c)).getLsbD l)
/-- the part on public inputs and constants; e c = weight of row c -/
def pubK (e : ℕ → K) (g : ℕ → ℕ → K) (u : ℕ → W) : K :=
  ∑ c ∈ range 512, e c * ((P.row c).map fun t => if P.NW ≤ t.1 then ∑ l ∈ range 64, P.kern g t.2 l * bK ((P.env (fun _ => 0) u t.1).getLsbD l) else 0).sum
/-- weight of bit I of symbol j -/
def lamK (e : ℕ → K) (g : ℕ → ℕ → K) (j I : ℕ) : K := ∑ c ∈ range 512, e c * ((P.row c).map fun t => if t.1 = 2 * j + I / 64 then P.kern g t.2 (I % 64) else 0).sum
def ok : Bool := P.NW % 2 = 0 && P.rows.length ≤ 512 && P.kinds.all (·.all (·.r < 64))
end Prog
theorem bK_bit (b : Bool) : (bK b : K) = 0 ∨ (bK b : K) = 1 := by cases b <;> simp [bK]
theorem bK_and (a b : Bool) : (bK (a && b) : K) = bK a * bK b := by cases a <;> cases b <;> simp [bK]
theorem bK_inj {a b : Bool} (h : (bK a : K) = bK b) : a = b := by cases a <;> cases b <;> simp [bK] at h ⊢
theorem Prog.opK_bit (P : Prog) (a) (b : ℕ → ℕ → K) (u c l) : P.opK a b u c l = 0 ∨ P.opK a b u c l = 1 := bK_bit _
theorem Prog.holds_of {P : Prog} (o : P.ok = true) {b : ℕ → ℕ → K} {u} (h : ∀ c < 512, ∀ l < 64, P.opK 0 b u c l * P.opK 1 b u c l = P.opK 2 b u c l) : P.Holds (wds b) u := fun r m => by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at o
  obtain ⟨c, l, rfl⟩ := List.getElem_of_mem m
  refine BitVec.eq_of_getLsbD_eq fun i x => ?_
  have := h c (by omega) i x
  simp only [opK, row, List.getD_eq_getElem _ _ l, ← bK_and] at this
  rw [BitVec.getLsbD_and]; exact bK_inj this
theorem sum_rot (r : ℕ) (h : r ≤ 64) (F : ℕ → K) : ∑ p ∈ range 64, F p = ∑ l ∈ range 64, F ((l + r) % 64) :=
  (sum_nbij' (fun l => (l + r) % 64) (fun p => (p + 64 - r) % 64) (fun _ _ => by simp only [mem_range] at *; omega) (fun _ _ => by simp only [mem_range] at *; omega)
    (fun _ m => by simp only [mem_range] at m; omega) (fun _ m => by simp only [mem_range] at m; omega) fun _ _ => rfl).symm
theorem rotl_bit (x : W) {r l} (h : r < 64) (k : l < 64) : (x.rotateLeft r).getLsbD ((l + r) % 64) = x.getLsbD l := by
  rw [BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt h]
  by_cases c : (l + r) % 64 < r
  · rw [if_pos c]; congr 1; omega
  · rw [if_neg c, decide_eq_true (by omega), Bool.true_and]; congr 1; omega
theorem rotr_bit (y : W) {x} (k : x < 64) : (y.rotateRight 1).getLsbD ((x + 63) % 64) = y.getLsbD x := by
  rw [BitVec.getLsbD_rotateRight]
  by_cases c : (x + 63) % 64 < 64 - 1 % 64
  · rw [if_pos c]; congr 1; omega
  · rw [if_neg c, decide_eq_true (by omega), Bool.true_and]; congr 1; omega
theorem nat_bit (m : ℕ) {p} (k : p < 64) : (BitVec.ofNat 64 m).getLsbD p = m.testBit p := by rw [BitVec.getLsbD_ofNat, decide_eq_true k, Bool.true_and]
variable [CharP K 2]
theorem bK_xor (a b : Bool) : (bK (a ^^ b) : K) = bK a + bK b := by cases a <;> cases b <;> simp [bK, CharTwo.add_self_eq_zero]
theorem bK_xs (p) : ∀ l : List W, (bK ((xor l).getLsbD p) : K) = (l.map fun x => bK (x.getLsbD p)).sum
  | [] => by simp [xor, bK]
  | x :: l => by have := bK_xs p l; simp only [xor, List.foldr_cons, BitVec.getLsbD_xor, bK_xor, List.map_cons, List.sum_cons] at this ⊢; rw [this]
theorem Pc.lin (p : Pc) (h : p.r < 64) (g : ℕ → ℕ → K) (x : W) : ∑ a ∈ range 3, ∑ l ∈ range 64, g a l * bK ((p.w a x).getLsbD l) = ∑ l ∈ range 64, p.kern g l * bK (x.getLsbD l) := by
  simp only [w, BitVec.getLsbD_xor, bK_xor, mul_add, sum_add_distrib]
  have e2 : ∑ a ∈ range 3, ∑ l ∈ range 64, g a l * bK ((if a = 2 ∧ p.f.testBit 3 then (x.rotateLeft p.r &&& .ofNat 64 p.m0).rotateRight 1 &&& .ofNat 64 p.m2 else 0).getLsbD l) =
      ∑ l ∈ range 64, g 2 l * bK ((if p.f.testBit 3 then (x.rotateLeft p.r &&& .ofNat 64 p.m0).rotateRight 1 &&& .ofNat 64 p.m2 else 0).getLsbD l) := by
    simp [sum_range_succ (n := 2), sum_range_succ (n := 1), bK]
  rw [e2, sum_rot 63 (by omega), sum_comm, ← sum_add_distrib, sum_rot p.r h.le]
  refine sum_congr rfl fun l m => ?_
  have m := mem_range.1 m; have y : (l + p.r) % 64 < 64 := by omega
  have z : ((l + p.r) % 64 + 63) % 64 < 64 := by omega
  have gi : ∀ (c : Prop) [Decidable c] (v : W) i, (if c then v else 0).getLsbD i = (decide c && v.getLsbD i) := fun c _ v i => by split <;> simp [*]
  simp only [kern, gi, BitVec.getLsbD_and, rotr_bit _ y, rotl_bit x h m, nat_bit _ y, nat_bit _ z]
  cases x.getLsbD l <;> cases p.m0.testBit _ <;> cases p.m1.testBit _ <;> cases p.f.testBit 3 <;> cases p.m2.testBit _ <;> simp [bK]
omit [CharP K 2] in
theorem wds_bit {b : ℕ → ℕ → K} (hb : ∀ j I, b j I = 0 ∨ b j I = 1) (i) {l} (k : l < 64) : (bK ((wds b i).getLsbD l) : K) = b (i / 2) (64 * (i % 2) + l) := by
  rw [wds, nat_bit _ k, Nat.testBit_ofBits_lt _ _ k]
  rcases hb (i / 2) (64 * (i % 2) + l) with e | e <;> simp [e, bK]
omit [CharP K 2] in
theorem sum_ls {α : Type} (l : List α) (s : Finset ℕ) (F : α → ℕ → K) : ∑ i ∈ s, (l.map fun x => F x i).sum = (l.map fun x => ∑ i ∈ s, F x i).sum := by induction l <;> simp [sum_add_distrib, *]
/-- The linear form -/
theorem Prog.lin {P : Prog} (o : P.ok = true) (e : ℕ → K) (g : ℕ → ℕ → K) {b : ℕ → ℕ → K} (hb : ∀ j I, b j I = 0 ∨ b j I = 1) (u) :
    ∑ c ∈ range 512, e c * ∑ a ∈ range 3, ∑ l ∈ range 64, g a l * P.opK a b u c l = P.pubK e g u + ∑ j ∈ range (P.NW / 2), ∑ I ∈ range 128, P.lamK e g j I * b j I := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at o
  simp only [pubK, lamK, sum_mul, mul_assoc]
  rw [sum_congr rfl fun j _ => sum_comm, sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  simp only [← mul_sum, ← mul_add]; congr 1
  simp only [opK, op, bK_xs, ← List.sum_map_mul_right, sum_ls, ← List.sum_map_add]
  induction P.row c with
  | nil => simp
  | cons t r ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, mul_add, sum_add_distrib, List.map_cons, List.sum_cons, ih]; congr 1
    have k : ∑ a ∈ range 3, ∑ l ∈ range 64, g a l * (((P.kinds.getD t.2 []).map (·.w a (P.env (wds b) u t.1))).map fun x => bK (x.getLsbD l)).sum = ∑ l ∈ range 64, P.kern g t.2 l * bK ((P.env (wds b) u t.1).getLsbD l) := by
      simp only [kern, List.map_map, Function.comp_def, ← List.sum_map_mul_left, ← List.sum_map_mul_right, sum_ls]
      refine congrArg _ (List.map_congr_left fun p m => Pc.lin p ?_ g _)
      rw [List.getD_eq_getElem?_getD] at m
      cases q : P.kinds[t.2]? <;> simp only [q, Option.getD_none, Option.getD_some, List.not_mem_nil] at m
      exact o.2 _ (List.mem_of_getElem? q) p m
    rw [k]
    by_cases n : t.1 < P.NW
    · rw [if_neg (by omega), zero_add, sum_eq_single_of_mem (t.1 / 2) (mem_range.2 (by omega)) fun j _ d => sum_eq_zero fun I m => by rw [if_neg (by have := mem_range.1 m; omega), zero_mul],
        show 128 = 64 + 64 from rfl, sum_range_add, ← sum_add_distrib]
      refine sum_congr rfl fun l m => ?_
      have m := mem_range.1 m
      rw [env, if_pos n, wds_bit hb _ m, Nat.mod_eq_of_lt m, show (64 + l) % 64 = l by omega]
      rcases Nat.mod_two_eq_zero_or_one t.1 with d | d
      · rw [if_pos (by omega), if_neg (by omega), d]; simp
      · rw [if_neg (by omega), if_pos (by omega), d]; simp
    · rw [if_pos (by omega), sum_eq_zero (s := range (P.NW / 2)) fun j x => sum_eq_zero fun I m => by rw [if_neg (by have := mem_range.1 m; have := mem_range.1 x; omega), zero_mul], add_zero]
      simp only [env, if_neg n]
#print axioms Prog.lin
#print axioms Prog.holds_of
end TowerProofs.SlotPrograms
