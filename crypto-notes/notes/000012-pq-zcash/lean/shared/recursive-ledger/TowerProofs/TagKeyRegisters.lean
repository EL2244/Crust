import TowerProofs.TagCheck
import TowerProofs.ProgramField
/-! What isKey decides: the values of the two key registers, for all values of the registers. -/
open Finset
namespace TowerProofs.SlotProgramsModel.Tag
def toK (b : Bool) : Q := if b then 1 else 0
theorem KeyRegisters.apl_eq (m : ℕ → Q) (y : Q) : ∀ n, Q.apl m y n = ∑ i ∈ range n, m i * toK (y.bit i)
  | 0 => rfl
  | n + 1 => by rw [Q.apl, sum_range_succ, apl_eq m y n]; split_ifs with h <;> simp [toK, h]
variable (VT : Array (Array Q)) (ρ : ℕ → Q)
def val (a : Lin) : Q := formV VT a.1 (a.2.map fun t => (t.1, t.2.1, ρ t.2.2))
theorem val_eq (a : Lin) : val VT ρ a = a.1 + (a.2.map fun t => t.1 * vw VT t.2.1 (ρ t.2.2)).sum := by
  obtain ⟨c, l⟩ := a; unfold val; induction l with
  | nil => simp [formV]
  | cons t l ih => simp only [List.map_cons, formV, List.sum_cons] at ih ⊢; rw [ih]; ring
variable {VT ρ}
theorem val_add (a b : Lin) : val VT ρ (a.add b) = val VT ρ a + val VT ρ b := by simp only [val_eq, Lin.add, List.map_append, List.sum_append]; ring
theorem val_sc (c) (a : Lin) : val VT ρ (a.sc c) = c * val VT ρ a := by simp only [val_eq, Lin.sc, List.map_map, Function.comp_def, mul_assoc, List.sum_map_mul_left, mul_add]
theorem vw_eq (v x) : vw VT v x = ∑ i ∈ range 128, img VT v i * toK (x.bit i) := by
  unfold vw img; split; exacts [(Q.apl_id x).symm.trans (KeyRegisters.apl_eq ..), KeyRegisters.apl_eq ..]
theorem nul_ok {a} (h : nul VT a = true) : val VT ρ a = 0 := by
  simp only [nul, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, List.mem_eraseDups] at h
  have : ∀ (S : Finset ℕ) (l : List (Q × ℕ × ℕ)), (∀ t ∈ l, t.2.2 ∈ S) → (l.map fun t => t.1 * vw VT t.2.1 (ρ t.2.2)).sum = ∑ r ∈ S, ∑ i ∈ range 128, col VT r i l * toK ((ρ r).bit i) := fun S l => by
    induction l with
    | nil => simp [col]
    | cons t l ih =>
      intro m
      have e : ∀ r i, col VT r i (t :: l) = (if t.2.2 = r then t.1 * img VT t.2.1 i else 0) + col VT r i l := fun r i => by
        rw [col]; by_cases p : t.2.2 = r <;> by_cases q : img VT t.2.1 i = 0 <;> simp [p, q]
      simp only [List.map_cons, List.sum_cons, ih fun u k => m u (.tail _ k), e, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_irrel, sum_const_zero, sum_ite_eq, if_pos (m t (.head _))]
      rw [vw_eq, mul_sum]; simp only [mul_assoc]
  rw [val_eq, h.1, zero_add, this (a.2.map (·.2.2)).toFinset _ fun t m => List.mem_toFinset.mpr (List.mem_map_of_mem m)]
  exact sum_eq_zero fun r m => sum_eq_zero fun i k => by rw [h.2 r (List.mem_toFinset.mp m) i (mem_range.mp k), zero_mul]
theorem bitL_ok {a} (h : bitL VT a = true) : val VT ρ a = 0 ∨ val VT ρ a = 1 := by
  simp only [bitL, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  have ad : ∀ x y : Q, x = 0 ∨ x = 1 → y = 0 ∨ y = 1 → x + y = 0 ∨ x + y = 1 := by rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp [CharTwo.add_self_eq_zero]
  rw [val_eq]
  refine ad _ _ h.1 (List.sum_induction (fun x => x = 0 ∨ x = 1) ad (.inl rfl) (List.forall_mem_map.mpr fun t m => ?_))
  rw [vw_eq, mul_sum]
  refine sum_induction _ (fun x => x = 0 ∨ x = 1) ad (.inl rfl) fun i k => ?_
  rw [← mul_assoc]; cases (ρ t.2.2).bit i; exacts [.inl (mul_zero _), (mul_one (t.1 * img VT t.2.1 i)).symm ▸ h.2 t m i (mem_range.mp k)]
theorem ky_bit (a b i) (h : a < 2 ^ 32) : (ky a b).bit i = (decide (i < 128) && if i < 96 then decide (64 ≤ i) && a.testBit (i - 64) else b.testBit (i - 96)) := by
  rw [ky, show a * 2 ^ 64 + b * 2 ^ 96 = 2 ^ 96 * b + a * 2 ^ 64 by ring]
  exact (BitVec.getLsbD_ofNat ..).trans (by rw [Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_mul_two_pow])
/-- the class (tree, height, index) is read off the key -/
theorem ky_inj {a b c d} (p : a < 2 ^ 32 ∧ b < 2 ^ 32 ∧ c < 2 ^ 32 ∧ d < 2 ^ 32) (h : ky a b = ky c d) : a = c ∧ b = d := by
  have := (BitVec.toNat_ofNat _ 128).symm.trans ((congrArg BitVec.toNat h).trans (BitVec.toNat_ofNat _ 128)); omega
def num : List Bool → ℕ
  | [] => 0
  | x :: l => x.toNat + 2 * num l
theorem idx_ok {a} (h : a < 2 ^ 32) (j) : ∀ (b : List Lin) (β : List Bool) i, b.map (val VT ρ) = β.map toK → ky a (j * 2 ^ (b.length + i)) + val VT ρ (idx i b) = ky a ((j * 2 ^ b.length + num β) * 2 ^ i)
  | [], [], i, _ => by simp [idx, val, formV, num]
  | x :: b, y :: β, i, e => by
    obtain ⟨e1, e2⟩ := List.cons.inj e
    rw [idx, val_add, val_sc, e1, add_left_comm, List.length_cons, add_assoc, add_comm 1, idx_ok h j b β (i + 1) e2, num, show (j * 2 ^ (b.length + 1) + (y.toNat + 2 * num β)) * 2 ^ i = 2 ^ (i + 1) * (j * 2 ^ b.length + num β) + y.toNat * 2 ^ i by ring]
    cases y
    · simp [toK, mul_comm]
    · refine BitVec.eq_of_getLsbD_eq fun k l => (Q.bit_add ..).trans (Eq.trans ?_ (ky_bit _ _ k h).symm)
      rw [show toK true = (1 : Q) from rfl, mul_one, ky_bit _ _ _ h, ky_bit _ _ _ (by omega), Nat.testBit_two_pow_mul_add _ (by simp [pow_succ]), Nat.testBit_mul_two_pow]
      split_ifs with p q
      · simp
      · simp [show ¬ i < k - 96 by omega]
      · simp [l, show i < k - 96 by omega, Nat.testBit_two_pow_of_ne (show i ≠ k - 96 by omega)]
/-- with bits β in the bit registers: cv = key(l | y << 8, j << |b| | β) -/
theorem isKey_ok {fd l y j b k0 k1 β} (h : isKey VT fd l y j b k0 k1 = true) (hy : y < 2 ^ 24) (e : b.map (val VT ρ) = β.map toK) :
    val VT ρ k0 = val VT ρ fd.1 ∧ val VT ρ k1 = val VT ρ fd.2 + ky (l + 256 * y) (j * 2 ^ b.length + num β) := by
  simp only [isKey, Bool.and_eq_true, decide_eq_true_eq] at h
  have a := nul_ok (ρ := ρ) h.1.1.1.1; have c := nul_ok (ρ := ρ) h.1.1.1.2
  have d := idx_ok (a := l + 256 * y) (by omega) j b β 0 e
  rw [val_add] at a; rw [val_add, val_add, val_add, show val VT ρ (ky (l + 256 * y) (j * 2 ^ b.length), []) = ky (l + 256 * y) (j * 2 ^ (b.length + 0)) from rfl, d, pow_zero, mul_one] at c
  exact ⟨CharTwo.add_eq_zero.mp a, CharTwo.add_eq_zero.mp c⟩
variable (VT ρ) (fd : Q × Q) (ns : ℕ)
/-- register r read when n registers exist -/
def rg (n r : ℕ) : Q := if r < n then ρ r else 0
def Path (l j : ℕ) : ℕ → List (Q × Q × Q) → Prop
  | _, [] => True
  | y, s :: p => (∀ β : List Bool, p.map (·.1) = β.map toK → s.2 = (fd.1, fd.2 + ky (l + 256 * y) (j * 2 ^ p.length + num β))) ∧ Path l j (y + 1) p
/-- the node's tags along a body, for register values ρ that follow its forms and rows; x = the last word absorbed -/
def Tags : List HI → ℕ → Q → List ℕ → ℕ → Prop
  | .ar (.form ts c) :: p, n, x, G, rd => ρ n = formV VT c (ts.map fun t => (t.1, t.2.1, rg ρ n t.2.2)) → Tags p (n + 1) x G rd
  | .ar (.enf ps c) :: p, n, x, G, rd => dotV (rg ρ n c) (ps.map (Prod.map (rg ρ n) (rg ρ n))) = 0 → Tags p n x G rd
  | .ar _ :: p, n, x, G, rd => Tags p (n + 1) x G rd
  | .snd :: p, n, _, G, rd => Tags p (n + 1) (ρ n) G rd
  | .cns l :: p, n, x, G, rd => Tags p n (l.getLastD x) G rd
  | .com :: p, n, _, G, rd => ∀ x, Tags p n x G rd
  | .stm :: p, n, _, G, rd => ∀ x, Tags p (n + ns) x G rd
  | .coin k :: p, n, x, g :: G, rd => Q.apl (fun i => if 0 < g ∧ i < (if g ≤ 10 then 16 else if g ≤ 18 then 24 else 32) then 0 else Q.of (2 ^ i)) x 128 = Q.of (rd * 2 ^ 32 + g * 2 ^ 64) ∧
      (rd < 2 ^ 32 ∧ ∀ y ∈ k.zipIdx, y.1 = ky rd y.2) ∧ ∀ x, Tags p (n + (2 + 4 * k.length)) x G (rd + 1)
  | .opn l nb qs tk :: p, n, x, G, rd => (l ≠ 1 ∧ l ≤ 256) ∧ (∃ h, (∀ q ∈ qs, let q := q.map (rg ρ n); Path fd (l - 1) q.j 0 ((0, q.k0, q.k1) :: q.st) ∧ q.gi + q.st.length = tk.length + h ∧ q.gi + q.st.length ≤ 32 ∧ ∀ s ∈ q.st, s.1 = 0 ∨ s.1 = 1) ∧
      ∀ a ∈ tk.zipIdx, ∀ b ∈ a.1.zipIdx, b.1 = ky (l - 1 + 256 * (h + 1 + a.2)) b.2) ∧ Tags p (n + nb * qs.length) x G rd
  | [.fin], _, _, [], _ => True
  | _, _, _, _, _ => False
def Inv (D : Array Lin) : Prop := ∀ r, val VT ρ (D.getD r (0, [])) = rg ρ D.size r
variable {VT ρ ns} {f : Lin × Lin}
theorem Inv.push {D a} (h : Inv VT ρ D) (e : ρ D.size = val VT ρ a) : Inv VT ρ (D.push a) := fun r => by
  have := h r; simp only [rg, Array.getD_eq_getD_getElem?, Array.getElem?_push, Array.size_push] at this ⊢
  by_cases c : r = D.size
  · simp [c, e]
  · rw [if_neg c, this]; exact if_congr (by omega) rfl rfl
theorem Inv.fresh {D} (h : Inv VT ρ D) : ∀ n, (fresh D n).size = D.size + n ∧ Inv VT ρ (fresh D n)
  | 0 => by simpa [Tag.fresh] using h
  | n + 1 => by
    obtain ⟨a, b⟩ := h.fresh n
    rw [show Tag.fresh D (n + 1) = (Tag.fresh D n).push (reg (D.size + n)) by apply Array.ext'; simp [Tag.fresh, List.range'_concat]]
    exact ⟨by simp [a, add_assoc], b.push (by simp [a, val, reg, formV, vw])⟩
theorem path_ok {l j} : ∀ p y, y + p.length ≤ 40 → path VT f l j y p = true → Path (val VT ρ f.1, val VT ρ f.2) l j y (p.map fun s => (val VT ρ s.1, val VT ρ s.2.1, val VT ρ s.2.2))
  | [], _, _, _ => trivial
  | s :: p, y, n, h => by
    rw [path, Bool.and_eq_true] at h; rw [List.length_cons] at n
    refine ⟨fun β e => ?_, path_ok p _ (by omega) h.2⟩
    have := isKey_ok (ρ := ρ) (β := β) h.1 (by omega) (by simpa only [List.map_map, Function.comp_def] using e)
    simpa only [List.length_map, Prod.mk.injEq] using this
theorem tag_ok {p D G C rd} (h : tagOk VT f ns p D G C rd = true) (i : Inv VT ρ D) (x) : Tags VT ρ (val VT ρ f.1, val VT ρ f.2) ns p D.size x G rd := by
  fun_induction tagOk VT f ns p D G C rd generalizing x
  case case1 c v r t u k p D g G C rd ih =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, sqOk] at h
    obtain ⟨⟨⟨⟨rfl, rfl, g0, rfl⟩, m⟩, s⟩, h⟩ := h
    intro a b; refine ⟨?_, s, fun x => ?_⟩
    · simp only [rg, List.map_cons, List.map_nil, formV, dotV, Nat.lt_succ_self, if_true, vw_eq, mul_sum, ← mul_assoc] at a b
      rw [KeyRegisters.apl_eq, ← CharTwo.add_eq_zero.mp (a.symm.trans b)]
      exact sum_congr rfl fun i k => by rw [m i (mem_range.mp k)]; simp only [g0, true_and]
    · have := ih h (i.fresh _).2 x; rw [(i.fresh _).1] at this; convert this using 1; omega
  case case2 t k p D g G C rd ih =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, sqOk] at h
    obtain ⟨⟨⟨rfl, rfl⟩, s⟩, h⟩ := h
    exact ⟨by simpa using Q.apl_id _, s, fun x => (i.fresh _).1 ▸ ih h (i.fresh _).2 x⟩
  case case3 ih => exact ih h i _
  case case4 ih => exact ih (Bool.and_eq_true_iff.mp h).2 i _
  case case5 ts c p D G C rd ih =>
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact fun a => Array.size_push (xs := D) _ ▸ ih h.2 (i.push (a.trans (congrArg _ (List.map_congr_left fun t m => by rw [rg, if_pos (h.1 t m)])))) x
  case case6 ih => exact fun _ => ih h i _
  case case7 ih => exact fun _ => ih h i _
  case case8 j p D G C rd a b ih => have := ih h (i.fresh _).2 x; rw [(i.fresh _).1] at this; cases j <;> first | exact this | exact (a _ _ rfl).elim | exact (b _ _ rfl).elim
  case case9 ih => have := fun x => ih h (i.fresh _).2 x; rw [(i.fresh _).1] at this; exact this _
  case case10 ih => exact fun x => (i.fresh _).1 ▸ ih h (i.fresh _).2 x
  case case11 l nb qs tk p D G C rd y ih =>
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    refine ⟨h.1.2, ⟨y, fun q m => ⟨?_, by simpa [Qy.map] using (h.1.1.1 q m).1.2, by simpa [Qy.map] using (h.1.1.1 q m).2.1,
      List.forall_mem_map.mpr fun s u => i _ ▸ bitL_ok ((h.1.1.1 q m).2.2 _ (List.mem_map_of_mem u))⟩, h.1.1.2⟩, (i.fresh _).1 ▸ ih h.2 (i.fresh _).2 x⟩
    have k := h.1.1.1 q m
    have := path_ok (ρ := ρ) (((0, []), _, _) :: _) 0 (by have := k.2.1; rw [List.length_cons]; omega) (Bool.and_eq_true_iff.mpr k.1.1)
    simpa only [Qy.map, List.map_cons, List.map_map, Function.comp_def, i _, show val VT ρ (0, []) = 0 from rfl] using this
  case case12 => trivial
  case case13 => cases h
theorem tag_fresh {p np G C} (h : tagOk VT f ns p (fresh #[] np) G C 0 = true) (x) : Tags VT ρ (val VT ρ f.1, val VT ρ f.2) ns p np x G 0 := by
  have i := Inv.fresh (VT := VT) (ρ := ρ) (D := #[]) (fun _ => rfl) np
  simpa [i.1] using tag_ok h i.2 x
/-- Tags for the registers e, whatever follows -/
def TE (VT : Array (Array Q)) (fd : Q × Q) (ns : ℕ) (p : List HI) (e : Array Q) (x : Q) (G : List ℕ) (rd : ℕ) : Prop := ∀ ρ, rg ρ e.size = (e.getD · 0) → Tags VT ρ fd ns p e.size x G rd
theorem rg_self (e : Array Q) : rg (e.getD · 0) e.size = (e.getD · 0) := funext fun r => by by_cases c : r < e.size <;> simp [rg, c]
theorem rg_app {e : Array Q} {o : List Q} (h : rg ρ (e ++ o).size = ((e ++ o).getD · 0)) : rg ρ e.size = (e.getD · 0) ∧ (e ++ o).size = e.size + o.length ∧ (0 < o.length → ρ e.size = o.getD 0 0) := by
  have s : (e ++ o).size = e.size + o.length := by rw [← Array.length_toList]; simp
  have g : ∀ r, (e ++ o).getD r 0 = (e.toList ++ o).getD r 0 := fun r => by rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList]; simp
  refine ⟨funext fun r => ?_, s, fun l => ?_⟩
  · have := congrFun h r; simp only [rg, s, g] at this ⊢; split
    · rw [if_pos (by omega), List.getD_append _ _ _ _ (by simpa)] at this; rw [this]; simp [*]
    · simp [*]
  · have := congrFun h e.size; simp only [rg, s, g] at this; rwa [if_pos (by omega), List.getD_append_right _ _ _ _ (by simp), Array.length_toList, Nat.sub_self] at this
theorem TE.ar {fd i p e x G rd tv u o} (h : TE VT fd ns (.ar i :: p) e x G rd) (a : arith ⟨VT, tv, u⟩ (i.map (e.getD · 0)) = some o) : TE VT fd ns p (e ++ o) x G rd := fun ρ r0 => by
  obtain ⟨r, s, t⟩ := rg_app r0; have h := h ρ r; rw [s]
  cases i <;> simp only [Ins.map, arith, Option.some.injEq, Option.ite_none_right_eq_some, Option.ite_none_left_eq_some, reduceCtorEq] at a
  · subst a; exact h (r ▸ t Nat.one_pos)
  · subst a; exact h
  · rw [← a.2]; exact h (r ▸ a.1)
  · rw [← a.2]; exact h
  all_goals subst a; exact h
theorem tag_rd {P : ℕ → Prop} [DecidablePred P] {x : Q} {rd g} (l : ∀ i, P i → i < 32) (r : rd < 2 ^ 32) (h : Q.apl (fun i => if P i then 0 else Q.of (2 ^ i)) x 128 = Q.of (rd * 2 ^ 32 + g * 2 ^ 64)) :
    (BitVec.extractLsb' 0 64 x).toNat / 2 ^ 32 = rd := Nat.eq_of_testBit_eq fun j => by
  have a : ∀ n ≤ 128, (Q.apl (fun i => if P i then 0 else Q.of (2 ^ i)) x n).bit (32 + j) = (Q.apl (fun i => Q.of (2 ^ i)) x n).bit (32 + j) := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro c; rw [Q.apl, Q.apl]; split; swap; exact ih (by omega)
      rw [Q.bit_add, Q.bit_add, ih (by omega)]; split; swap; rfl
      have := l n ‹_›; congr 1; exact (BitVec.getLsbD_zero).trans ((BitVec.getLsbD_ofNat ..).trans (by rw [Nat.testBit_two_pow_of_ne (show n ≠ 32 + j by omega), Bool.and_false])).symm
  have a := a 128 le_rfl
  rw [h, Q.apl_id, Q.bit, Q.of, BitVec.getLsbD_ofNat, show rd * 2 ^ 32 + g * 2 ^ 64 = 2 ^ 64 * g + rd * 2 ^ 32 by ring, Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_mul_two_pow] at a
  rw [Nat.testBit_div_two_pow, BitVec.testBit_toNat]; refine (BitVec.getLsbD_extractLsb' 0 64 (show BitVec 128 from x) _).trans ?_
  rw [Nat.zero_add, Nat.add_comm]
  by_cases c : j < 32
  · rw [show BitVec.getLsbD (show BitVec 128 from x) (32 + j) = _ from a.symm]; simp [show 32 + j < 64 by omega, show 32 + j < 128 by omega]
  · rw [Nat.testBit_lt_two_pow (r.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))]; simp [show ¬ 32 + j < 64 by omega]
theorem tagK_ok {fds p G C fd} {e : List Q} (h : tagK VT fds ns p G C = true) (s : fds = [fd] ∧ e = [] ∨ fds.length ≠ 1 ∧ ∃ t, e = fd.1 :: fd.2 :: t ∧ t.length = fds.length) : TE VT fd ns p e.toArray 0 G 0 := fun ρ r => by
  obtain ⟨rfl, rfl⟩ | ⟨n, t, rfl, l⟩ := s
  · exact tag_fresh h 0
  · rw [tagK] at h; swap; exact fun q e => n (e ▸ rfl)
    have := tag_fresh (ρ := ρ) h 0; have a := congrFun r 0; have b := congrFun r 1
    simp [rg] at a b
    have v : ∀ i, val VT ρ (reg i) = ρ i := fun i => by simp [val, reg, formV, vw]
    rw [v, v, a, b, ← l, Nat.add_comm] at this; exact this
#print axioms tag_fresh
#print axioms isKey_ok
#print axioms ky_inj
end TowerProofs.SlotProgramsModel.Tag
