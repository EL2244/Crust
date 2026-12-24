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
def checkL {σ} (P : Prog) (A : Adv σ) (s : σ) (c : Kid) (fd h : Q × Q) (la : ℕ) (sf : List Fm) : Bool := P.wf && P.clm.isEmpty && c.ns % 4 = 0 && la ≤ 15 &&
  match sym P.tb A (txtL h c fd) s with | some a => let v := a.1.toArray; a.1.take c.ns = sf && (List.range (c.ns / 2)).all (cenL P la c.ns v) | none => false
/-- the child's statement, read from the client by the forms sf -/
def Prog.rdS (P : Prog) (sf : List Fm) (w : ℕ → Q) : List Q := sf.map (ev (atom P.view w))
theorem mle_bits : ∀ r : List Q, (∀ x ∈ r, x = 0 ∨ x = 1) → ∃ a, ∀ F, mle r F = F a
  | [], _ => ⟨0, fun _ => rfl⟩
  | x :: r, h => have ⟨a, e⟩ := mle_bits r fun y m => h y (.tail _ m)
    (h x (.head _)).elim (fun z => ⟨2 * a, fun F => (e _).trans (z ▸ fold_zero F a)⟩) fun z => ⟨2 * a + 1, fun F => (e _).trans (z ▸ fold_one F a)⟩
/-- what a listed pair y at item i means for the child's statement S -/
def Lnk (B : In × Out → Prop) (h : Q × Q) (la : ℕ) (T : ℕ → Q × Q) (S : List Q) (i : ℕ) (y : Q × Q) : Prop := if i % 2 = 1 then y = pr S i else ∃ a < 2 ^ la, Hsh B h y (T a) (pr S i)
theorem clientL {σ P} {A : Adv σ} {s c fd h la sf tv B π n0} {N : NF π n0} (k : checkL P A s c fd h la sf = true) (R : Regd N P.view c) (e : c.fds = [fd]) (W : Client) (pub) (r : P.Sat (wd W pub))
    (hB : ∀ c d, P.ct[ctq P.inb c]? = some d → B (gate (W.cal c) d)) : let S := P.rdS sf (wd W pub); S.length = c.ns ∧ Acc B ⟨P.view, tv, pub⟩ N c [] S ∧ ∀ T, ∀ i < c.ns / 2, ∀ y ≠ (0, 0), KL.Item P la T (wd W pub) i y → Lnk B h la T S i y := by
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
  have k := List.all_eq_true.mp k.2 i (List.mem_range.mpr t)
  simp only [cenL, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at k
  obtain ⟨⟨k1, k2⟩, k3⟩ := k
  have g : ∀ e < 4 - i % 2 * 2, KL.gv P (wd W pub) (4 * i + e) = ev (atom P.view (wd W pub)) (P.fl P.sa (4 * i)) * (S ++ Y).getD ((1 - i % 2) * c.ns + 2 * i + e) 0 := fun e m => by
    rw [KL.gv, ← f, ← f, ← f, (k2 e m).1.1, (k2 e m).1.2, (k2 e m).2, ← show a.1.map (ev (atom P.view (wd W pub))) = S ++ Y from q, ev, add_zero]
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD, List.getElem?_map]; cases a.1[(1 - i % 2) * c.ns + 2 * i + e]? <;> rfl
  rw [show KL.gv P _ (4 * i) = _ from g 0 (by omega), g 1 (by omega)] at i1
  obtain b | b := bit_ok (w := wd W pub) k1 <;> rw [b] at i1 g
  · exact (n (by simpa using i1)).elim
  unfold Lnk; split_ifs with o
  · rw [i1, o, List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]; simp [pr]
  obtain ⟨j, rfl⟩ : ∃ j, i = 2 * j := ⟨i / 2, by omega⟩
  replace k3 := k3.resolve_left o
  have X : ∀ t < 16, P.fv (wd W pub) P.sx (16 * (2 * j) + brev 4 (brev 4 t)) = ev (atom P.view (wd W pub)) (P.fl P.sx (16 * (2 * j) + t)) := fun t m => by rw [brev_brev m, f]
  obtain ⟨m, w⟩ := mle_bits ((List.range la).map fun t => P.fv (wd W pub) P.sx (16 * (2 * j) + brev 4 (brev 4 t))) (List.forall_mem_map.mpr fun t m => by
    have m := List.mem_range.mp m; have := k3 t (by omega); rw [if_pos m] at this; rw [X t (by omega)]; exact bit_ok this)
  rw [w, w, rest, Finset.prod_eq_one fun t m => by
    have m := Finset.mem_range.mp m; have := k3 (la + t) (by omega); rw [if_neg (by omega), decide_eq_true_eq] at this; rw [X _ (by omega), this]; split_ifs <;> simp [ev, b], one_smul, g 2 (by omega), g 3 (by omega)] at i2
  simp only [Nat.mul_mod_right, Nat.sub_zero, one_mul, ← l, add_assoc, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at i1 i2
  exact ⟨_, brev_lt la m, by rw [i1, ← show _ = T _ from i2]; exact u j (by omega)⟩
#print axioms clientL
end TowerProofs.SlotProgramsModel
