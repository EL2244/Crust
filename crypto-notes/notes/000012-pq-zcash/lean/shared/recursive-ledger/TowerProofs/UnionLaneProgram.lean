import TowerProofs.SpecialSlotProgram
import TowerProofs.MaskedTopEvaluators
/-! The text of the union-lane program: the child on S, the bit words, then for each cell (D, A), one call under the constant h and two rows to the cell's first item. -/
namespace TowerProofs.SlotProgramsModel
open TowerProofs.BlakeCipher Rows IndexMaps
def LF2 : TowerField.K := 0x0a00000040#64
section
variable {V : Type} [Cst V] (h : Q × Q)
def cells : ℕ → List V → List V → PG V
  | 0, _, acc => .ret acc
  | n + 1, s, acc => inps 4 [] fun w => .op (.call 0 LF2 (cst h.1 :: cst h.2 :: w)) fun o => eq2 o s (cells n (s.drop 4) (acc ++ w))
def txtL (c : Kid) (fd : Q × Q) : PG V := inps c.ns [] fun S => child c (cst fd.1, cst fd.2) [] S fun _ => inps (c.ns / 256) [] fun _ => cells h (c.ns / 4) S S
theorem cells_sim {W} [Cst W] {f : V → W} (hf : ∀ c, f (cst c) = cst c) : ∀ n s acc, Sim f (cells h n s acc) (cells h n (s.map f) (acc.map f))
  | 0, _, _ => .ret _
  | n + 1, s, acc => inps_sim (fun w => .op' (by simp [Ins.map, hf]) fun o => eq2_sim hf (by simpa only [List.map_drop, List.map_append] using cells_sim hf n (s.drop 4) (acc ++ w)) o s) 4 []
end
/-- y = the second block of BLAKE3 on D, A under the chaining value h, by a call in B -/
def Hsh (B : In × Out → Prop) (h D A y : Q × Q) : Prop := ∃ o, B (mkIn 0 LF2 [h.1, h.2, D.1, D.2, A.1, A.2], o) ∧ dq (out4 (mkIn 0 LF2 [h.1, h.2, D.1, D.2, A.1, A.2]) o) = d2 y.1 y.2
def pr (S : List Q) (i : ℕ) : Q × Q := (S.getD (2 * i) 0, S.getD (2 * i + 1) 0)
theorem cells_inv {B ϖ h a} : ∀ n s acc p, Rn B ϖ (cells h n s acc) p a → ∃ W, a = acc ++ W ∧ ∀ j < n, Hsh B h (pr W (2 * j)) (pr W (2 * j + 1)) (pr s (2 * j))
  | 0, _, acc, p, k => by
    replace k : OP.Runs B (.ret (if p = [] then some acc else none)) (some a) := k
    split at k <;> cases k; exact ⟨[], by simp, nofun⟩
  | n + 1, s, acc, p, k => by
    obtain ⟨w, p, l, k⟩ := inps_inv _ _ _ k; obtain ⟨o, b, k⟩ := call_inv k; obtain ⟨e, k⟩ := eq2_inv k; obtain ⟨W, rfl, u⟩ := cells_inv n _ _ _ k
    match w, l with
    | [_, _, _, _], _ => exact ⟨_, List.append_assoc .., fun j l => match j with
      | 0 => ⟨o, b, e⟩
      | j + 1 => by have := u j (by omega); rwa [show pr (s.drop 4) (2 * j) = pr s (2 * (j + 1)) by simp only [pr, List.getD_eq_getElem?_getD, List.getElem?_drop]; congr 3 <;> omega] at this⟩
/-- a = the forms of S, then those of the cells -/
def cenL (P : Prog) (la ns : ℕ) (a : Array Fm) (i : ℕ) : Bool := let b := P.fl P.sa (4 * i); isBit P.view b &&
  (List.range (4 - i % 2 * 2)).all (fun e => P.fl P.sa (4 * i + e) = b && P.fl P.sc (4 * i + e) = [] && P.fl P.sb (4 * i + e) = a.getD ((1 - i % 2) * ns + 2 * i + e) []) &&
  (i % 2 = 1 || (List.range 16).all fun t => let x := P.fl P.sx (16 * i + t); if t < la then isBit P.view x else x = if t < 15 then [] else b)
def sumU (u : ℕ → Fm) : ℕ → Fm
  | 0 => []
  | k + 1 => scale (Q.of (2 ^ (k + 1))) (u k) ++ sumU u k
/-- the bound of cell j of nc: a, u = bits of index and bound; row k is (u + a)(g + a) = g + g'; x-slot 32 j + 16 holds 2 u -/
def cenU (P : Prog) (la nc j : ℕ) : Bool := let p := fun k => P.ns - 1 - la * nc + la * j + k; let a := fun k => P.fl P.sx (16 * (2 * j) + (la - 1 - k)); let u := fun k => nf (P.fl P.sa (p k) ++ a k)
  let g := fun k => if k < la then P.fl P.sb (p k) ++ a k else []
  nf (g 0) = [] && nf (P.fl P.sx (16 * (2 * j + 1)) ++ sumU u la) = [] && (List.range la).all fun k => isBit P.view (a k) && isBit P.view (u k) && nf (P.fl P.sc (p k) ++ (g k ++ g (k + 1))) = [] && (P.cls.getD 0 0 ≤ p k ∧ p k < P.ns)
def num (b : ℕ → Q) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (if b k = 0 then 0 else 2 ^ k) + num b k
theorem num_lt (b) : ∀ k, num b k < 2 ^ k
  | 0 => one_pos
  | k + 1 => by have := num_lt b k; rw [num, pow_succ]; split_ifs <;> omega
/-- g n = 1 iff the index exceeds the bound on the low n bits -/
theorem borrow {a u g : ℕ → Q} (z : g 0 = 0) : ∀ n, (∀ k < n, (a k = 0 ∨ a k = 1) ∧ (u k = 0 ∨ u k = 1) ∧ (u k + a k) * (g k + a k) + (g k + g (k + 1)) = 0) → g n = if num u n < num a n then 1 else 0
  | 0, _ => z
  | n + 1, h => by
    have i := borrow z n fun k l => h k (by omega); have x := num_lt a n; have y := num_lt u n
    obtain ⟨p | p, q | q, r⟩ := h n (by omega) <;> rw [p, q] at r <;> simp only [num, p, q, if_true, one_ne_zero, if_false, zero_add, Nat.add_lt_add_iff_left]
    · rw [← i]; linear_combination r - g n * two0 (K := Q)
    · rw [if_neg (by omega)]; linear_combination r - g n * two0 (K := Q)
    · rw [if_pos (by omega)]; linear_combination r - (g n + 1) * two0 (K := Q)
    · rw [← i]; linear_combination r - (2 * g n + 1) * two0 (K := Q)
theorem of_add {m x} (h : x < 2 ^ m) : Q.of (2 ^ m) + Q.of x = Q.of (2 ^ m + x) := BitVec.eq_of_getLsbD_eq fun i l => (Q.bit_add _ _ i).trans (by
  have := Nat.two_pow_add_eq_or_of_lt h 1; rw [mul_one] at this
  simp only [Q.bit, Q.of, BitVec.getLsbD_ofNat, this, Nat.testBit_or, Nat.testBit_two_pow, l, decide_true, Bool.true_and]
  by_cases e : m = i; exacts [by simp [← e, Nat.testBit_lt_two_pow h], by simp [e]])
theorem ev_sumU {w u} : ∀ n, (∀ k < n, ev w (u k) = 0 ∨ ev w (u k) = 1) → ev w (sumU u n) = Q.of (2 * num (fun k => ev w (u k)) n)
  | 0, _ => rfl
  | n + 1, h => by
    have := num_lt (fun k => ev w (u k)) n
    rw [sumU, ev_append, ev_scale, ev_sumU n fun k l => h k (by omega), num]
    obtain e | e := h n (by omega) <;> rw [e]
    · rw [mul_zero, zero_add, if_pos rfl, zero_add]
    · rw [mul_one, of_add (by rw [pow_succ]; omega), if_neg one_ne_zero, mul_add, pow_succ']
theorem cenU_ok {P : Prog} {la nc j w} (f : ∀ s p, ev (atom P.view w) (P.fl s p) = P.fv w s p) (r : P.Sat w) (k : cenU P la nc j = true) :
    ∃ u < 2 ^ la, P.fv w P.sx (16 * (2 * j + 1)) = Q.of (2 * u) ∧ num (fun k => P.fv w P.sx (16 * (2 * j) + (la - 1 - k))) la ≤ u := by
  simp only [cenU, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at k
  obtain ⟨⟨k0, k1⟩, k⟩ := k
  have z : ∀ {l}, nf l = [] → ev (atom P.view w) l = 0 := fun e => by rw [← ev_nf, e]; rfl
  have k1 := z k1; rw [ev_append, CharTwo.add_eq_zero, f, ev_sumU _ fun t l => bit_ok (k t l).1.1.2] at k1
  refine ⟨_, num_lt _ _, k1, not_lt.1 fun c => ?_⟩
  have := borrow (g := fun t => ev (atom P.view w) (if t < la then P.fl P.sb (P.ns - 1 - la * nc + la * j + t) ++ P.fl P.sx (16 * (2 * j) + (la - 1 - t)) else [])) (z k0) la fun t l => ⟨f _ _ ▸ bit_ok (k t l).1.1.1, bit_ok (k t l).1.1.2, by
    obtain ⟨⟨-, a⟩, b, d⟩ := k t l; have a := z a
    have e := r [P.ns - 1 - la * nc + la * j + t] (List.mem_flatMap.2 ⟨0, by decide, List.mem_map.2 ⟨P.ns - 1 - la * nc + la * j + t - P.cls.getD 0 0, List.mem_range.2 (by rw [if_pos rfl, pow_zero, Nat.div_one]; omega), by rw [pow_zero, mul_one, Nat.add_sub_cancel' b]; rfl⟩⟩)
    rw [ev_append, ev_append, CharTwo.add_eq_zero] at a
    rw [← a, if_pos l, ev_nf, ev_append, ev_append, f, f, f, f, add_assoc (P.fv w P.sa _), add_assoc (P.fv w P.sb _), CharTwo.add_self_eq_zero, add_zero, add_zero]; exact (add_zero _).symm.trans e⟩
  rw [if_pos c, if_neg (lt_irrefl _)] at this; exact zero_ne_one this
def checkL {σ} (P : Prog) (A : Adv σ) (s : σ) (c : Kid) (fd h : Q × Q) (la : ℕ) (sf : List Fm) : Bool := P.wf && P.clm.isEmpty && c.ns % 4 = 0 && la ≤ 15 &&
  match sym P.tb A (txtL h c fd) s with | some a => let v := a.1.toArray; a.1.take c.ns = sf && ((List.range (c.ns / 2)).all (cenL P la c.ns v) && (List.range (c.ns / 4)).all (cenU P la (c.ns / 4))) | none => false
/-- the child's statement, read from the client by the forms sf -/
def Prog.rdS (P : Prog) (sf : List Fm) (w : ℕ → Q) : List Q := sf.map (ev (atom P.view w))
theorem mle_bits : ∀ (n) (X b : ℕ → Q), (∀ t < n, (X t = 0 ∨ X t = 1) ∧ b (n - 1 - t) = X t) → ∃ a, (∀ F, mle ((List.range n).map X) F = F a) ∧ brev n a = num b n
  | 0, _, _, _ => ⟨0, fun _ => rfl, rfl⟩
  | n + 1, X, b, h => by
    obtain ⟨a, e, u⟩ := mle_bits n (X ∘ .succ) b fun t l => have y := h (t + 1) (by omega); ⟨y.1, (congrArg b (by omega)).trans y.2⟩
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, num, show b n = X 0 from (h 0 (by omega)).2, ← u]
    obtain z | z := (h 0 (by omega)).1 <;> rw [z]
    · exact ⟨2 * a, fun F => (e _).trans (fold_zero F a), by simp [brev]⟩
    · exact ⟨2 * a + 1, fun F => (e _).trans (fold_one F a), by rw [brev, show (2 * a + 1) / 2 = a by omega]; simp⟩
/-- what a listed pair y at item i means for the child's statement S; u bounds the index -/
def Lnk (B : In × Out → Prop) (h : Q × Q) (u : ℕ) (T : ℕ → Q × Q) (S : List Q) (i : ℕ) (y : Q × Q) : Prop := if i % 2 = 1 then y = pr S i else ∃ a ≤ u, Hsh B h y (T a) (pr S i)
theorem clientL {σ P} {A : Adv σ} {s c fd h la sf tv B π n0} {N : NF π n0} (k : checkL P A s c fd h la sf = true) (R : Regd N P.view c) (e : c.fds = [fd]) (W : Client) (pub) (r : P.Sat (wd W pub))
    (hB : ∀ c d, P.ct[ctq P.inb c]? = some d → B (gate (W.cal c) d)) : let S := P.rdS sf (wd W pub); S.length = c.ns ∧ Acc B ⟨P.view, tv, pub⟩ N c [] S ∧ ∀ T, ∀ i < c.ns / 2, ∀ y ≠ (0, 0), KL.Item P la T (wd W pub) i y → ∃ u < 2 ^ la, (i % 2 = 0 → P.fv (wd W pub) P.sx (16 * (i + 1)) = Q.of (2 * u)) ∧ Lnk B h u T S i y := by
  simp only [checkL, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at k
  obtain ⟨⟨⟨⟨wf, z⟩, n4⟩, l15⟩, k⟩ := k
  split at k; swap; cases k
  next a x =>
  have hf : ∀ c, ev (atom P.view (wd W pub)) (cst c) = cst c := fun c => by simp [cst, ev, atom]
  have f := fl_ok (w := wd W pub) wf fun n e => by simp [wd, e]
  have := sym_ok (tb_ok (tv := tv) wf W pub r (by simp [Prog.Tru, z]) hB) (q := txtL h c fd)
    (inps_sim (fun S => by have := child_sim hf c (cst fd.1, cst fd.2) [] S (k := fun _ => inps (c.ns / 256) [] fun _ => cells h (c.ns / 4) S S) (k' := fun _ => inps (c.ns / 256) [] fun _ => cells h (c.ns / 4) _ _) fun _ => inps_sim (k := fun _ => _) (k' := fun _ => _) (fun _ => cells_sim h hf (c.ns / 4) S S) (c.ns / 256) []; rwa [hf, hf] at this) _ []) s a.1 a.2 x
  obtain ⟨S, p, l, u⟩ := inps_inv (ϖ := ⟨P.view, tv, pub⟩) _ _ _ this
  obtain ⟨d, p, v, -, u⟩ := child_inv (ϖ := ⟨P.view, tv, pub⟩) R (.inl ⟨e, rfl⟩) l u
  obtain ⟨_, p, -, u⟩ := inps_inv _ _ _ u
  obtain ⟨Y, q, u⟩ := cells_inv _ _ _ _ u
  simp only [Bool.and_eq_true, decide_eq_true_eq] at k
  rw [show P.rdS sf (wd W pub) = S by rw [Prog.rdS, ← k.1, List.map_take, show a.1.map (ev (atom P.view (wd W pub))) = S ++ Y from q, List.take_left' l]]
  refine ⟨l, v, fun T i t y n ⟨i1, i2⟩ => ?_⟩
  have kU := List.all_eq_true.mp k.2.2 (i / 2) (List.mem_range.mpr (by omega))
  have k := List.all_eq_true.mp k.2.1 i (List.mem_range.mpr t)
  simp only [cenL, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at k
  obtain ⟨⟨k1, k2⟩, k3⟩ := k
  have g : ∀ e < 4 - i % 2 * 2, KL.gv P (wd W pub) (4 * i + e) = ev (atom P.view (wd W pub)) (P.fl P.sa (4 * i)) * (S ++ Y).getD ((1 - i % 2) * c.ns + 2 * i + e) 0 := fun e m => by
    rw [KL.gv, ← f, ← f, ← f, (k2 e m).1.1, (k2 e m).1.2, (k2 e m).2, ← show a.1.map (ev (atom P.view (wd W pub))) = S ++ Y from q, ev, add_zero]
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD, List.getElem?_map]; cases a.1[(1 - i % 2) * c.ns + 2 * i + e]? <;> rfl
  rw [show KL.gv P _ (4 * i) = _ from g 0 (by omega), g 1 (by omega)] at i1
  obtain b | b := bit_ok (w := wd W pub) k1 <;> rw [b] at i1 g
  · exact (n (by simpa using i1)).elim
  obtain ⟨U, u1, u2, u3⟩ := cenU_ok f r kU
  refine ⟨U, u1, fun o => by rwa [show 2 * (i / 2) = i by omega] at u2, ?_⟩
  unfold Lnk; split_ifs with o
  · rw [i1, o, List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]; simp [pr]
  obtain ⟨j, rfl⟩ : ∃ j, i = 2 * j := ⟨i / 2, by omega⟩
  replace k3 := k3.resolve_left o
  have X : ∀ t < 16, P.fv (wd W pub) P.sx (16 * (2 * j) + brev 4 (brev 4 t)) = ev (atom P.view (wd W pub)) (P.fl P.sx (16 * (2 * j) + t)) := fun t m => by rw [brev_brev m, f]
  obtain ⟨m, w, wm⟩ := mle_bits la (fun t => P.fv (wd W pub) P.sx (16 * (2 * j) + brev 4 (brev 4 t))) (fun k => P.fv (wd W pub) P.sx (16 * (2 * (2 * j / 2)) + (la - 1 - k))) fun t m => by
    have := k3 t (by omega); rw [if_pos m] at this; exact ⟨by rw [X t (by omega)]; exact bit_ok this, by rw [brev_brev (by omega)]; congr 1; omega⟩
  rw [w, w, rest, Finset.prod_eq_one fun t m => by
    have m := Finset.mem_range.mp m; have := k3 (la + t) (by omega); rw [if_neg (by omega), decide_eq_true_eq] at this; rw [X _ (by omega), this]; split_ifs <;> simp [ev, b], one_smul, g 2 (by omega), g 3 (by omega)] at i2
  simp only [Nat.mul_mod_right, Nat.sub_zero, one_mul, ← l, add_assoc, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at i1 i2
  exact ⟨_, wm ▸ u3, by rw [i1, ← show _ = T _ from i2]; exact u j (by omega)⟩
#print axioms clientL
end TowerProofs.SlotProgramsModel
