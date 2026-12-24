import TowerProofs.NlTensors
import TowerProofs.ReferencePcs
/-! NL: the glue rows (Cx.HG). -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open CellTableRel NL Cx
attribute [local irreducible] instFintypeQ
/-- decidable facts on the glue rows -/
def NL.GOk (s : NL) : Prop := s.kb ≤ s.NI ∧ s.NI ≤ 128 ∧ ∀ q ∈ s.rows, q.kind < 3 ∧ q.slot < 44 ∧ (36 ≤ q.slot → q.kind = 2) ∧ q.I < 2 ^ s.NI ∧
  ∀ x ∈ q.e, x.1 < 2 ^ s.NI ∧ 44 ≤ x.2.1 ∧ x.2.1 < 108 ∧ (x.2.2.1 = 0 ∨ x.2.2.1 = 1 ∧ q.rep = true) ∧ x.2.2.2.length ≤ 3
namespace GlueRows
variable {Msg Cell : Type} [Fintype Cell] {C : Cx Msg Cell}
theorem ten_add : ∀ (n) (F : List (Q × Q)) i h, n ≤ F.length → i < 2 ^ n → ten F (i + 2 ^ n * h) = ten (F.take n) i * ten (F.drop n) h
  | 0, _, i, _, _, u => by obtain rfl : i = 0 := by omega
                           simp [ten]
  | n + 1, p :: F, i, h, l, u => by
    rw [List.take_succ_cons, List.drop_succ_cons, ten, ten, pow_succ', mul_assoc 2, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ two_pos, ten_add n F _ h (by simpa using l) (by rw [pow_succ] at u; omega), mul_assoc]
theorem tabs {f : List LV} {F : List (Q × Q)} (h : List.Forall₂ (fun x y => C.dl x = [y.1, y.2]) f F) {k n} (a : k ≤ n ∧ n ≤ 128) (l : f.length = n) :
    let hi := tn (bt f ((k + n) / 2) n) (bt f k ((k + n) / 2)); (bt f 0 k).length = 2 ^ k ∧ (∀ i < 2 ^ k, C.D (g (bt f 0 k) i) = ten (F.take k) i) ∧
    ∀ i < 2 ^ n, C.D (hi.toArray.getD (i / 2 ^ k) 0) = ten (F.drop k) (i / 2 ^ k) ∧ C.D ((tn hi (bt f 0 k)).toArray.getD i 0) = ten F i := by
  have x := bt_eq h 7 0 k (by omega) (by omega); have y := bt_eq h 7 k ((k + n) / 2) (by omega) (by omega); have z := bt_eq h 7 ((k + n) / 2) n (by omega) (by omega)
  have e := h.length_eq
  rw [show btF (7 + 1) = bt from rfl] at x y z
  rw [Nat.sub_zero] at x
  refine ⟨x.1, x.2, fun i u => ?_⟩
  have v : i / 2 ^ k < 2 ^ ((k + n) / 2 - k) * 2 ^ (n - (k + n) / 2) := Nat.div_lt_of_lt_mul (by rwa [← pow_add, ← pow_add, show k + ((k + n) / 2 - k + (n - (k + n) / 2)) = n by omega])
  have w : C.D (g (tn (bt f ((k + n) / 2) n) (bt f k ((k + n) / 2))) (i / 2 ^ k)) = ten (F.drop k) (i / 2 ^ k) := by
    rw [D_tn _ y.1 (by positivity), z.2 _ (Nat.div_lt_of_lt_mul v), y.2 _ (Nat.mod_lt _ (by positivity)), List.take_of_length_le (by simp; omega)]
    conv_rhs => rw [← Nat.mod_add_div (i / 2 ^ k) (2 ^ ((k + n) / 2 - k)), ten_add _ _ _ _ (by simp; omega) (Nat.mod_lt _ (by positivity)), List.drop_drop, mul_comm]
    congr 3; omega
  refine ⟨by simpa [g] using w, Eq.trans (by simp [g]) ((D_tn (C := C) (tn (bt f ((k + n) / 2) n) (bt f k ((k + n) / 2))) x.1 (by positivity) i).trans ?_)⟩
  rw [w, x.2 _ (Nat.mod_lt _ (by positivity))]
  conv_rhs => rw [← Nat.mod_add_div i (2 ^ k), ten_add _ _ _ _ (by omega) (Nat.mod_lt _ (by positivity)), mul_comm]
  rfl
theorem ten_one : ∀ r : List Q, ∑ i ∈ range (2 ^ r.length), ten (eqP r) i = 1
  | [] => by simp [ten, eqP]
  | x :: r => by
    rw [List.length_cons, pow_succ', sum_split, ← ten_one r]
    refine sum_congr rfl fun j _ => ?_
    simp only [sum_range_succ, range_zero, sum_empty, eqP, List.map_cons, ten, show (0 + 2 * j) % 2 = 0 by omega, show (1 + 2 * j) % 2 = 1 by omega, show (0 + 2 * j) / 2 = j by omega, show (1 + 2 * j) / 2 = j by omega]
    simp; linear_combination (x * ten (r.map fun x => (1 + x, x)) j) * Cx.tw
def tq (y z : Q) : Q × Q := ((y + 1) * (1 * (z * (z + 1))⁻¹ * z), y * (1 * (z * (z + 1))⁻¹ * (z + 1)))
theorem ten_tq : ∀ (a b : List Q) i, a.length = b.length → i < 2 ^ b.length → (∀ z ∈ b, z * (z + 1) ≠ 0) → ten (List.zipWith tq a b) i = eqT a i / eqT b i
  | [], [], i, _, u, _ => by obtain rfl : i = 0 := by simpa using u
                             simp [ten, eqT]
  | y :: a, z :: b, i, l, u, n => by
    have := mul_ne_zero_iff.mp (n z (.head _))
    rw [List.zipWith_cons_cons, ten, ten_tq a b _ (by simpa using l) (by rw [List.length_cons, pow_succ] at u; omega) fun _ m => n _ (.tail _ m), eqT, eqT, ← div_mul_div_comm]
    congr 1; simp only [tq, CharTwo.sub_eq_add, add_comm (1 : Q)]; split_ifs <;> field_simp [this.1, this.2]
theorem ek_eq (c) : ek c = TowerField.io thQ (.ofNat 64 c) := by
  have t : ∀ i < 64, TH.getD i 0 = thQ ^ i := fun i => by
    have k : TH.getD 0 0 = 1 ∧ ∀ i < 63, TH.getD (i + 1) 0 = TH.getD i 0 * thQ := by decide +kernel
    induction i with
    | zero => exact fun _ => k.1
    | succ i ih => exact fun l => by rw [k.2 i (by omega), ih (by omega), pow_succ]
  refine List.sum_eq_foldl.symm.trans ((sum_R _ _).trans (sum_congr rfl fun i m => ?_))
  have m := mem_range.mp m
  rw [t i m, BitVec.getLsbD_ofNat, decide_eq_true m, Bool.true_and]
def ws (C : Cx Msg Cell) (W : ℕ → Q) (n : ℕ) (a : Array LV) : Q := ∑ i ∈ range n, W i * ((a.getD i []).map C.D).sum
theorem ws_mod (W) {n j} (a : Array LV) (x) (e : a.size = n) (l : j < n) : ws C W n (a.modify j (x :: ·)) = ws C W n a + W j * C.D x := by
  rw [ws, ws, ← sum_ite_eq_of_mem (range n) j (fun i => W i * C.D x) (mem_range.mpr l), ← sum_add_distrib]
  refine sum_congr rfl fun i m => ?_
  have m : i < a.size := e ▸ mem_range.mp m
  by_cases u : j = i <;> simp [m, Array.getElem_modify, u]; ring
theorem ws_fold {β} (W) {n} (ix : β → ℕ) (v : β → Tm) : ∀ (l : List β) (a : Array LV), a.size = n → (∀ t ∈ l, ix t < n) → let b := l.foldl (fun a t => a.modify (ix t) (v t :: ·)) a
    b.size = n ∧ ws C W n b = ws C W n a + (l.map fun t => W (ix t) * C.D (v t)).sum
  | [], _, e, _ => ⟨e, by simp⟩
  | t :: l, a, e, h => by
    have := ws_fold W ix v l (a.modify (ix t) (v t :: ·)) (by simpa using e) fun u m => h u (.tail _ m)
    exact ⟨this.1, this.2.trans (by rw [ws_mod W a _ e (h t (.head _)), List.map_cons, List.sum_cons, add_assoc])⟩
theorem fm {α} (p : α → Bool) (f : α → Tm) (z : ∀ x, p x → C.D (f x) = 0) (l : List α) : ((l.filterMap fun x => if p x then none else some (f x)).map C.D).sum = (l.map fun x => C.D (f x)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases h : p x <;> simp [List.filterMap_cons, h, ← ih]; exact z x h
theorem ls_comm {α} (T : Finset ℕ) (F : ℕ → α → Q) (l : List α) : ∑ t ∈ T, (l.map (F t)).sum = (l.map fun x => ∑ t ∈ T, F t x).sum := by induction l <;> simp [sum_add_distrib, *]
theorem fl_sum {α β} (F : α → List β) (φ : β → Q) (l : List α) : ((l.flatMap F).map φ).sum = (l.map fun x => ((F x).map φ).sum).sum := by induction l <;> simp [*]
/-- the two tables of pending terms, read against their weights -/
theorem rows_sum {cs : LV} (oi : ℕ → Tm) (en : GRow → List (Q × Tm × ℕ)) (eq : GRow → Tm) : ∀ (l : List GRow) (z : Array LV × Array LV), z.1.size = 132 ∧ z.2.size = 4096 →
    (∀ q ∈ l, q.kind < 3 ∧ q.slot < 44 ∧ (36 ≤ q.slot → q.kind = 2) ∧ ∀ e ∈ en q, e.2.2 < 512) →
    let Φ := fun z : Array LV × Array LV => ws C (fun i => if i < 124 then C.D (g cs i) else 0) 132 z.1 + ws C (fun p => C.D (g cs (124 + p / 512)) * C.D (oi (p % 512))) 4096 z.2
    let y := l.foldl (fun (z : Array LV × Array LV) q => if q.slot < 36 then (z.1.modify (44 * q.kind + q.slot) (sm ((en q).map fun e => .sc e.1 (e.2.1 * oi e.2.2)) * eq q :: ·), z.2)
      else (z.1, (en q).foldl (fun y e => y.modify (512 * (q.slot - 36) + e.2.2) (.sc e.1 (e.2.1 * eq q) :: ·)) z.2)) z
    y.1.size = 132 ∧ Φ y = Φ z + (l.map fun q => C.D (g cs (44 * q.kind + q.slot)) * ((en q).map fun e => C.D (eq q) * (e.1 * (C.D e.2.1 * C.D (oi e.2.2)))).sum).sum
  | [], _, e, _ => ⟨e.1, by simp⟩
  | q :: l, z, e, h => by
    obtain ⟨a, b, c, d⟩ := h q (.head _)
    have ih := fun z e => rows_sum (cs := cs) oi en eq l z e fun u m => h u (.tail _ m)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons] at ih ⊢
    split_ifs with u
    · refine And.imp_right (fun x => Eq.trans x ?_) (ih (z.1.modify _ _, z.2) ⟨by simpa using e.1, e.2⟩)
      simp only [ws_mod _ _ _ e.1 (show 44 * q.kind + q.slot < 132 by omega), if_pos (show 44 * q.kind + q.slot < 124 by omega), D_mul, D_sm, List.map_map, Function.comp_def, D_sc, List.sum_map_mul_left]; ring
    · have w := ws_fold (C := C) (fun p => C.D (g cs (124 + p / 512)) * C.D (oi (p % 512))) (fun e : Q × Tm × ℕ => 512 * (q.slot - 36) + e.2.2) (fun e => .sc e.1 (e.2.1 * eq q)) (en q) z.2 e.2 fun t m => by have := d t m; omega
      refine And.imp_right (fun x => Eq.trans x ?_) (ih (z.1, List.foldl _ z.2 (en q)) ⟨e.1, w.1⟩)
      simp only [w.2, ← List.sum_map_mul_left, add_assoc]
      refine congrArg (fun x => _ + (_ + (List.sum x + _))) (List.map_congr_left fun t m => ?_)
      have := d t m; have := c (by omega)
      rw [show 124 + (512 * (q.slot - 36) + t.2.2) / 512 = 44 * q.kind + q.slot by omega, show (512 * (q.slot - 36) + t.2.2) % 512 = t.2.2 by omega, D_sc, D_mul]; ring
theorem read_sum {cs : LV} (l : cs.length = 132) (oi : ℕ → Tm) (z : Array LV × Array LV) (e : z.1.size = 132) :
    C.D (sm ((cs.zip z.1.toList).zipIdx.filterMap fun (y, i) => let l := if i < 124 then y.2 else (NL.R 512).filterMap fun k => let u := z.2.getD (512 * (i - 124) + k) []; if u.isEmpty then none else some (sm u * oi k)
      if l.isEmpty then none else some (y.1 * sm l))) =
    ws C (fun i => if i < 124 then C.D (g cs i) else 0) 132 z.1 + ws C (fun p => C.D (g cs (124 + p / 512)) * C.D (oi (p % 512))) 4096 z.2 := by
  rw [D_sm, fm _ _ fun x h => by rw [List.isEmpty_iff.mp h]; simp, show (cs.zip z.1.toList).zipIdx = (List.range 132).map fun i => ((g cs i, z.1.getD i []), i) from
    List.ext_getElem (by simp [l, e]) fun i a b => by have : i < 132 := by simpa using b
                                                      simp [g, l, e, this], List.map_map]
  refine (sum_R _ _).trans ?_
  rw [ws, ws, show 132 = 124 + 8 from rfl, sum_range_add, sum_range_add, show 4096 = 512 * 8 from rfl, sum_split, add_assoc, ← sum_add_distrib]
  refine congrArg₂ _ (sum_congr rfl fun i m => by simp only [Function.comp, if_pos (mem_range.mp m), D_mul, D_sm]) (sum_congr rfl fun j _ => ?_)
  simp only [Function.comp, if_neg (show ¬ 124 + j < 124 by omega), D_mul, D_sm, zero_mul, zero_add, Nat.add_sub_cancel_left]
  rw [fm (fun k => (z.2.getD (512 * j + k) []).isEmpty) _ fun x h => by rw [List.isEmpty_iff.mp h]; simp, ← List.sum_map_mul_left]
  refine (sum_R _ _).trans (sum_congr rfl fun k m => ?_)
  have m := mem_range.mp m
  rw [show (k + 512 * j) / 512 = j by omega, show (k + 512 * j) % 512 = k by omega, add_comm k, D_mul, D_sm]; ring
theorem coef (et ka : Tm) (o0 : LV) (T : Tm) (E : Q) {w sh} (a : 44 ≤ w ∧ w < 108) (b : sh ≤ 1) (c : List ℕ) (l : c.length ≤ 3) :
    ((c.zipIdx.filterMap fun (c, j) => if c = 0 then none else some (ek c, T, 64 * (2 * j + sh) + w - 44)).map fun e => E * (e.1 * (C.D e.2.1 *
      C.D (((#[1, ka, et, ka * et, fr et 1, ka * fr et 1].map fun z => (o0.map (· * z)).toArray).getD (e.2.2 / 64 % 8) #[]).getD (e.2.2 % 64) 0)))).sum =
    CellTableRel.ev thQ (C.D et) ⟨.ofNat 64 (c.getD 0 0), .ofNat 64 (c.getD 1 0), .ofNat 64 (c.getD 2 0)⟩ * C.D (g o0 (w - 44)) * (E * (C.D T * if sh = 1 then C.D ka else 1)) := by
  have z : ek 0 = 0 := by rw [ek_eq]; exact TowerField.io_zero _
  have o : ∀ y k, C.D ((o0.map (· * y)).toArray.getD k 0) = C.D (g o0 k) * C.D y := fun y k => by by_cases h : k < o0.length <;> simp [g, h]
  have k : ∀ (φ : Q × Tm × ℕ → Q) (l : List (ℕ × ℕ)), (∀ y, φ (0, y) = 0) → ((l.filterMap fun (c, j) => if c = 0 then none else some (ek c, T, 64 * (2 * j + sh) + w - 44)).map φ).sum =
      (l.map fun x => φ (ek x.1, T, 64 * (2 * x.2 + sh) + w - 44)).sum := fun φ l h => by
    induction l with
    | nil => rfl
    | cons x l ih => by_cases u : x.1 = 0 <;> simp [List.filterMap_cons, u, ← ih, z, h]
  have A : ∀ j < 6, (#[1, ka, et, ka * et, fr et 1, ka * fr et 1].map fun z => (o0.map (· * z)).toArray).getD j #[] = (o0.map (· * g [1, ka, et, ka * et, fr et 1, ka * fr et 1] j)).toArray := fun j l => by
    interval_cases j <;> simp [g]
  have d : ∀ j < 3, (64 * (2 * j + sh) + w - 44) / 64 % 8 = 2 * j + sh ∧ (64 * (2 * j + sh) + w - 44) % 64 = w - 44 := fun j _ => by omega
  rw [k _ _ (by simp), CellTableRel.ev, ← ek_eq, ← ek_eq, ← ek_eq]
  rcases c with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | _⟩⟩⟩ <;> try (simp at l; omega)
  all_goals
    simp only [List.zipIdx, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceAdd, d 0 (by omega), d 1 (by omega), d 2 (by omega), List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, z,
      A (2 * 0 + sh) (by omega), A (2 * 1 + sh) (by omega), A (2 * 2 + sh) (by omega), o]
    generalize C.D (g o0 (w - 44)) = y
    interval_cases sh <;> simp [g] <;> ring
end GlueRows
open GlueRows in
attribute [local irreducible] bt tn sm ipk ek in
theorem Cx.hG {Msg Cell : Type} [Fintype Cell] (C : Cx Msg Cell) {s : NL} (h : s.GOk) {pm inst : ℕ → ℕ} (p : ∀ b < 2 ^ s.NI, inst (pm b) = b) : C.HG s pm inst := by
  intro a et o0 r3 r2 e3 e2 l3 l2 nz _ lc lp tt
  obtain ⟨h1, h2, h⟩ := h
  obtain ⟨a1, a2, a3⟩ := tabs (C := C) (f := r3.map fun y => [y + 1, y]) (F := eqP (C.dl r3)) (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (List.forall₂_map_right_iff.mpr
    (List.forall₂_same.mpr fun _ _ => by simp [dl, add_comm])))) ⟨h1, h2⟩ (by simp [l3])
  obtain ⟨b1, b2, b3⟩ := tabs (C := C) (f := List.zipWith (fun y z => let q := Tm.div 1 (z * (z + 1)); [(y + 1) * (q * z), y * (q * (z + 1))]) r2 r3) (F := List.zipWith tq (C.dl r2) (C.dl r3))
    (by clear * -; induction r2 generalizing r3 <;> cases r3 <;> first | exact .nil | exact .cons (by simp [dl, tq]) (by apply_assumption)) ⟨h1, h2⟩ (by simp [l3, l2])
  have t1 : ∀ i < 2 ^ s.NI, ten (eqP (C.dl r3)) i = eqT (C.dl r3) i := fun i u => by
    have := ten_eq (C.dl r3) [] i; rwa [List.append_nil, ten, mul_one, dl_len, l3, Nat.mod_eq_of_lt u] at this
  have t2 : ∀ i < 2 ^ s.NI, ten (List.zipWith tq (C.dl r2) (C.dl r3)) i = tt i := fun i u => ten_tq _ _ i (by simp [dl, l2, l3]) (by rwa [dl_len, l3]) nz
  have one : ∑ i ∈ range (2 ^ s.kb), ten ((eqP (C.dl r3)).take s.kb) i = 1 := by
    have := ten_one ((C.dl r3).take s.kb); rwa [List.length_take, dl_len, l3, min_eq_left h1, eqP, List.map_take] at this
  have n1 : s.kb ≤ (eqP (C.dl r3)).length := by simp [eqP, dl]; omega
  have n2 : s.kb ≤ (List.zipWith tq (C.dl r2) (C.dl r3)).length := by simp [dl]; omega
  have ka := (D_ipk (C := C) _ _ (2 ^ s.kb) ((min_le_left _ _).trans a1.le)).trans (sum_congr rfl fun i m => congrArg₂ _ (a2 i (mem_range.mp m)) (b2 i (mem_range.mp m)))
  rw [NL.glue, e3, e2]
  dsimp only at a3 b3 ka ⊢
  generalize eqP (C.dl r3) = F1, List.zipWith tq _ _ = F2, ipk (bt _ 0 s.kb) _ = K, List.toArray (tn (tn _ _) (bt (r3.map _) 0 s.kb)) = ef, List.toArray (tn (tn _ _) (bt (List.zipWith _ r2 r3) 0 s.kb)) = T,
    List.toArray (tn _ (bt (r3.map _) s.kb _)) = eh, List.toArray (tn _ (bt (List.zipWith _ r2 r3) s.kb _)) = th at *
  have R := rows_sum (C := C) (cs := a.cs) (fun k => ((#[1, K, et, K * et, fr et 1, K * fr et 1].map fun z => (o0.map (· * z)).toArray).getD (k / 64 % 8) #[]).getD (k % 64) 0)
    (fun q => q.e.flatMap fun e => e.2.2.2.zipIdx.filterMap fun (c, j) => if c = 0 then none else some (ek c, if e.2.2.1 = 1 then th.getD (e.1 / 2 ^ s.kb) 0 else T.getD e.1 0, 64 * (2 * j + e.2.2.1) + e.2.1 - 44))
    (fun q => if q.rep then eh.getD (q.I / 2 ^ s.kb) 0 else ef.getD q.I 0) s.rows (Array.replicate 132 [], Array.replicate 4096 []) (by simp) fun q m => ⟨(h q m).1, (h q m).2.1, (h q m).2.2.1, fun e u => by
      obtain ⟨x, u1, u2⟩ := List.mem_flatMap.mp u; obtain ⟨⟨c, j⟩, u3, u4⟩ := List.mem_filterMap.mp u2
      have := (h q m).2.2.2.2 x u1; have := (List.mem_zipIdx u3).2.1
      simp only at u4; split_ifs at u4 <;> cases u4 <;> (dsimp only; omega)⟩
  have w0 : ∀ W n, ws C W n (Array.replicate n []) = 0 := fun W n => sum_eq_zero fun i m => by simp [mem_range.mp m]
  rw [D_add]
  refine congrArg₂ _ ((read_sum lc _ _ R.1).trans (R.2.trans ?_)) ?_
  swap
  · rw [D_mul, D_ipk _ _ 16 (by omega), (b3 0 (by positivity)).2, t2 0 (by positivity)]; simp [g]
  simp only [w0, add_zero, zero_add, NL.G, fl_sum, ← List.sum_map_mul_left, mul_sum, ls_comm]
  refine congrArg _ (List.map_congr_left fun q m => ?_)
  obtain ⟨q1, q2, -, q4, q5⟩ := h q m
  rw [sum_eq_single q.kind (fun k _ u => by simp [u.symm]) (by simp [q1]), sum_eq_single q.slot (fun k _ u => by simp [u.symm]) (by simp [q2])]
  simp only [true_and, apply_ite (List.map _), apply_ite List.sum, List.map_nil, List.sum_nil, List.map_map, Function.comp_def, List.sum_map_mul_left]
  rw [show ∀ (P : ℕ → Prop) [DecidablePred P] (F : ℕ → ℕ × ℕ × ℕ × List ℕ → Q) (c : Q) (E : ℕ → Q), (∑ I ∈ range (2 ^ s.NI), if P I then c * (E I * (q.e.map (F I)).sum) else 0) =
    c * (q.e.map fun x => ∑ I ∈ range (2 ^ s.NI), if P I then E I * F I x else 0).sum from fun P _ F c E => by
      rw [← ls_comm, mul_sum]; exact sum_congr rfl fun I _ => by split_ifs <;> simp [List.sum_map_mul_left]]
  refine congrArg _ ?_
  rw [← List.sum_map_mul_left]
  refine congrArg _ (List.map_congr_left fun x u => ?_)
  obtain ⟨x1, x2, x3, x4, x5⟩ := q5 x u
  rw [← List.sum_map_mul_left, GlueRows.coef et K o0 _ _ ⟨x2, x3⟩ (by omega) _ x5]
  simp only [show ∀ b, (256 * b + 122 + x.2.1) / 256 = b from fun b => by omega, show ∀ b, (256 * b + 122 + x.2.1) % 256 - 166 = x.2.1 - 44 from fun b => by omega]
  generalize CellTableRel.ev thQ _ _ = v
  have pw : 2 ^ s.NI = 2 ^ s.kb * 2 ^ (s.NI - s.kb) := by rw [← pow_add]; congr; omega
  have lt : ∀ b < 2 ^ s.NI, ∀ i < 2 ^ s.kb, i + 2 ^ s.kb * (b / 2 ^ s.kb) < 2 ^ s.NI := fun b u i l => by
    have := Nat.mul_le_mul_left (2 ^ s.kb) (Nat.succ_le_of_lt (Nat.div_lt_of_lt_mul (pw ▸ u))); rw [pw]; rw [Nat.mul_succ] at this; omega
  cases r : q.rep
  · have : x.2.2.1 = 0 := x4.resolve_right fun y => by simp [r] at y
    simp only [this, Bool.false_eq_true, if_false, zero_ne_one, sum_ite_eq', mem_range, q4, if_true, p _ x1, (a3 _ q4).2, (b3 _ x1).2, t1 _ q4, t2 _ x1]; ring
  · simp only [if_true, (a3 _ q4).1]
    conv_rhs => rw [pw, sum_split, sum_eq_single (q.I / 2 ^ s.kb) (fun j _ n => sum_eq_zero fun i l => if_neg (by rwa [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (mem_range.mp l), zero_add]))
      (fun n => (n (mem_range.mpr (Nat.div_lt_of_lt_mul (pw ▸ q4)))).elim)]
    rw [sum_congr rfl fun i l => by
      have l := mem_range.mp l
      rw [if_pos (by rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt l, zero_add]), ← t1 _ (lt _ q4 i l), ten_add _ _ _ _ n1 l, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l]]
    split_ifs
    · rw [sum_congr rfl fun i l => by
        have l := mem_range.mp l
        rw [add_comm, mul_comm (x.1 / _), p _ (lt _ x1 i l), ← t2 _ (lt _ x1 i l), ten_add _ _ _ _ n2 l], (b3 _ x1).1, ka]
      simp only [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    · rw [p _ x1, ← sum_mul, ← sum_mul, one, (b3 _ x1).2, t2 _ x1]; ring
#print axioms Cx.hG
end TowerProofs.ReferenceVerifier
