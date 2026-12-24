import TowerProofs.ValidatorSound
import TowerProofs.KeccakLeafLayout
/-! A run of a leaf verifier term is an accepted transcript of its tree, in the Keccak layout. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace TowerProofs.KeccakPrograms
open TowerProofs.SlotProgramsModel TowerProofs.FamilyFormats
open TowerProofs.Rows (D D.l)
def e (u : K) : Q := q2 u 0
def lanes (y : St) : List Q := List.ofFn fun i => e (y i)
def rdz (z : Nat → K) : List (Option Q) → Nat → List Q
  | [], _ => []
  | some _ :: l, o => rdz z l (o + 1)
  | none :: l, o => e (z o) :: rdz z l (o + 1)
/-- position of a query, divided by 4^h -/
def I (x : Nat × Nat × Nat) (p : K) (h : Nat) : Nat := 2 ^ (x.2.2 - 2 * h) * x.1 ^^^ p.toNat / 2 ^ (x.2.1 + 2 * h) % 2 ^ (x.2.2 - 2 * h)
/-- the end of the verifier: arithmetic with hints; a hint is any value that lets the rest accept -/
noncomputable def tail (VT : Array (Array Q)) : List HI → Array Q → Option (Array Q)
  | .ar .inp :: p, v => tail VT p (v ++ [e (Classical.epsilon fun u => (tail VT p (v ++ [e u])).isSome)])
  | .ar (.mux x _ _) :: p, v => tail VT p (v ++ [e (lo (v.getD x 0)), e (hi (v.getD x 0))])
  | .ar i :: p, v => match arith ⟨VT, fun _ _ => 0, fun _ => 0⟩ (i.map (v.getD · 0)) with | some o => tail VT p (v ++ o) | none => none
  | _, v => some v
variable {π : FamilyFormats.Par}
/-- the verifier as an IOP tree; output: the statement and all registers -/
noncomputable def iop (VT : Array (Array Q)) (ncap : Nat) : List HI → Array Q → Nat → List Q → Nat → Bn π → IOP St (Cell0 π) (List K) (List Q × List Q)
  | [], v, _, cap, _, _ => .ret (cap.take 4, v.toList)
  | .ar .inp :: p, v, _, cap, _, _ => match tail VT (.ar .inp :: p) v with | some v => .ret (cap.take 4, v.toList) | none => .rej
  | .ar (.mux x _ _) :: p, v, nz, cap, sj, sd => iop VT ncap p (v ++ [e (lo (v.getD x 0)), e (hi (v.getD x 0))]) nz cap sj sd
  | .ar i :: p, v, nz, cap, sj, sd => match arith ⟨VT, fun _ _ => 0, fun _ => 0⟩ (i.map (v.getD · 0)) with | some o => iop VT ncap p (v ++ o) nz cap sj sd | none => .rej
  | .cap a :: p, v, nz, cap, sj, _ => .send 0 fun z => let k := fun c : Cell0 π => iop VT ncap p v (nz + 1) (cap ++ rdz (ln z) a 4) sj c.2; if nz + 1 = ncap then .commit 0 (.coin 0 k) else .coin 0 k
  | .stm n :: p, v, nz, cap, sj, sd => if cap.length < n then .rej else iop VT ncap p (v ++ cap.take n) nz cap sj sd
  | .step a _ :: p, v, nz, cap, sj, sd => .send 0 fun z => .coin 0 fun c => iop VT ncap p (v ++ rdz (ln z) a 4 ++ lanes c.1) (nz + 1) cap sj sd
  | .seed _ :: p, v, nz, cap, sj, sd => iop VT ncap p (v ++ lanes (sd (Fin.ofNat _ sj))) nz cap (sj + 1) sd
  | .qry x r nw _ _ _ _ :: p, v, nz, cap, sj, sd => .read 0 (I x (lo (v.getD r 0)) 0) fun w => if w.length < nw then .rej else iop VT ncap p (v ++ (w.take nw).map e) nz cap sj sd
variable {B : St × St → Prop} {VT : Array (Array Q)} {x0 : Nat → Q}
abbrev Rn (B : St × St → Prop) (VT : Array (Array Q)) (x0 : Nat → Q) (t : PG Q) (p : List K) (a : List Q) : Prop := OP.Runs B (nat ⟨VT, fun _ _ => 0, x0⟩ t p) (some a)
theorem lo_e (u) : lo (e u) = u := lo_q2 ..
theorem e_add (a b) : e a + e b = e (a ^^^ b) := by rw [e, e, q2_add]; rfl
theorem ge (l : List K) (i) : g (l.map e) i = e (l.getD i 0) := by simp only [g, List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[i]? <;> rfl
theorem ln_mk (a : List Q) {i} (h : i < 25) : ln (mkS a) i = lo (g a i) := by simp only [ln, mkS, Fin.ofNat, Nat.mod_eq_of_lt h]; rfl
def fv (VT : Array (Array Q)) (c : Q) : List (Nat × Q) → Q
  | [] => c
  | t :: l => vw VT t.1 t.2 + fv VT c l
theorem fm_inv {ts c k p a} (h : Rn B VT x0 (fm ts c k) p a) : Rn B VT x0 (k (fv VT c ts)) p a := by
  have : formV VT c (ts.map fun t => (1, t.1, t.2)) = fv VT c ts := by
    clear h; induction ts with
    | nil => rfl
    | cons t l ih => rw [List.map_cons, formV, ih, one_mul]; rfl
  exact this ▸ h
theorem enf_inv {ps c k p a} (h : Rn B VT x0 (.op (.enf ps c) k) p a) : dotV c ps = 0 ∧ Rn B VT x0 (k []) p a := by
  simp only [Rn, nat, arith] at h
  by_cases q : dotV c ps = 0
  · rw [if_pos q] at h; exact ⟨q, h⟩
  · rw [if_neg q] at h; cases h
theorem inp_inv {k p a} (h : Rn B VT x0 (.op .inp k) p a) : ∃ u p', Rn B VT x0 (k [e u]) p' a := by
  match p with
  | [] => cases h
  | u :: p => exact ⟨u, p, h⟩
theorem inps_inv {k a} : ∀ n acc p, Rn B VT x0 (inps n acc k) p a → ∃ (w : List K) (p' : _), w.length = n ∧ Rn B VT x0 (k (acc ++ w.map e)) p' a
  | 0, _, p, h => ⟨[], p, rfl, by simpa [inps] using h⟩
  | n + 1, acc, p, h => have ⟨u, _, h⟩ := inp_inv h; have ⟨w, p, q, h⟩ := inps_inv n _ _ h; ⟨u :: w, p, by simp [q], by simpa using h⟩
theorem tail_ok {kf tl s a} : ∀ p v tp, allAr p = true → Rn B VT x0 (interp kf tl p v s) tp a → (tail VT p v).isSome = true
  | [], _, _, _, _ => rfl
  | .ar i :: p, v, tp, o, h => by
    simp only [allAr, Bool.and_eq_true] at o; rw [interp] at h
    cases i
    case inp => obtain ⟨u, tp, h⟩ := inp_inv h; exact Classical.epsilon_spec (p := fun u => (tail VT p (v ++ [e u])).isSome = true) ⟨u, tail_ok p _ _ o.2 h⟩
    case mux => exact tail_ok p _ _ o.2 h
    case pub | call => cases o.1
    all_goals
      simp only [Rn, Ins.map, nat, tail, arith, cst, id] at h ⊢
      first | exact tail_ok p _ _ o.2 h | (split_ifs at h <;> first | cases h | (simp only [*, if_true, if_false]; exact tail_ok p _ _ o.2 h))
theorem sz (v : Array Q) (l : List Q) : (v ++ l).size = v.size + l.length := by rw [← Array.length_toList, Array.toList_appendList, List.length_append, Array.length_toList]
/-- registers after the caps and the statement -/
def hl : List HI → Nat → Nat
  | .cap _ :: p, n => hl p n
  | .stm m :: _, n => n + m
  | _, n => n
/-- the run and the tree agree on these registers -/
def Pf (p : List HI) (v : Array Q) (a b : List Q) : Prop := ∃ u, u <+: a ∧ u <+: b ∧ hl p v.size ≤ u.length
theorem Pf.le {p q v v' a b} (h : Pf p v' a b) (l : hl q v.size ≤ v'.size) : Pf q v a b := h.imp fun _ x => ⟨x.1, x.2.1, l.trans (le_trans (by clear h x; fun_induction hl p v'.size <;> omega) x.2.2)⟩
theorem ar_pre {kf tl s a E} : ∀ p (v w : Array Q) tp, allAr p = true → Rn B VT x0 (interp kf tl p v s) tp a → tail VT p w = some E → v.toList <+: a ∧ w.toList <+: E.toList
  | [], _, _, _, _, h, t => by cases t; simp only [Rn, interp, nat] at h; split at h <;> cases h; exact ⟨List.prefix_refl _, List.prefix_refl _⟩
  | .ar i :: p, v, w, tp, o, h, t => by
    simp only [allAr, Bool.and_eq_true] at o; rw [interp] at h
    have ap : ∀ {x y : List Q} {tp}, Rn B VT x0 (interp kf tl p (v ++ x) s) tp a → tail VT p (w ++ y) = some E → v.toList <+: a ∧ w.toList <+: E.toList := fun h t =>
      (ar_pre p _ _ _ o.2 h t).imp (fun z => (List.prefix_append _ _).trans (by simpa using z)) fun z => (List.prefix_append _ _).trans (by simpa using z)
    cases i
    case inp => obtain ⟨u, tp, h⟩ := inp_inv h; exact ap h t
    case mux => exact ap h t
    case pub | call => cases o.1
    all_goals
      simp only [tail] at t; simp only [Rn, Ins.map, nat] at h
      split at t <;> split at h <;> first | exact ap h t | cases h | cases t
theorem call_inv {x k p a} (h : Rn B VT x0 (.op (.call 0 0 x) k) p a) : ∃ y, B (mkS x, y) ∧ Rn B VT x0 (k (lanes y ++ (d4 (mkS x) 0).l.map e)) p a := by
  cases h with | ask m r => exact ⟨_, m, r⟩
theorem tk25 (y : St) (r) : (lanes y ++ r).take 25 = lanes y := List.take_left' (List.length_ofFn ..)
theorem kc_inv {x k p a} (h : Rn B VT x0 (kc π.kf x k) p a) : ∃ y, B (mkS x, y) ∧ Rn B VT x0 (k ((FamilyFormats.dig π (mkS x) y).l.map e) (lanes y)) p a := by
  obtain ⟨y, m, h⟩ := call_inv h
  have h := fm_inv h; have h := fm_inv h; have h := fm_inv h; have h := fm_inv h
  rw [tk25] at h
  refine ⟨y, m, ?_⟩
  unfold FamilyFormats.dig; generalize mkS x = z at h ⊢; revert h; cases π.kf <;> intro h
  · simp only [Bool.false_eq_true, if_false, fv, vw, if_true, add_zero] at h; exact h
  · simp only [fv, vw, if_true, add_zero] at h; simp only [if_true, BlakeCipher.dx, D.l, List.map_cons, ← e_add]; exact h
theorem fill_inv {k a} : ∀ l acc w p, Rn B VT x0 (fill l acc w k) p a → ∃ v u p', v.length = l.length ∧ (∀ i c, l.getD i none = some c → g v i = c) ∧
    (∀ z o, (∀ i < l.length, z (o + i) = lo (g v i)) → rdz z l o = u) ∧ Rn B VT x0 (k (acc ++ v) (w ++ u)) p' a
  | [], _, _, p, h => ⟨[], [], p, rfl, nofun, fun _ _ _ => rfl, by simpa [fill] using h⟩
  | some c :: l, acc, w, p, h => by
    obtain ⟨v, u, p, a1, a2, a3, h⟩ := fill_inv l _ _ _ h
    exact ⟨c :: v, u, p, by simp [a1], fun i d q => by cases i; cases q; rfl; exact a2 _ _ q, fun z o q => a3 z _ fun i b => by rw [Nat.add_right_comm]; exact q (i + 1) (by simpa using b), by simpa [cst] using h⟩
  | none :: l, acc, w, p, h => by
    obtain ⟨c, p, h⟩ := inp_inv h
    obtain ⟨v, u, p, a1, a2, a3, h⟩ := fill_inv l _ _ _ h
    exact ⟨e c :: v, e c :: u, p, by simp [a1], fun i d q => by cases i; cases q; exact a2 _ _ q,
      fun z o q => by rw [rdz, a3 z _ fun i b => by rw [Nat.add_right_comm]; exact q (i + 1) (by simpa using b), show z o = c from (q 0 (by simp)).trans (lo_e c)], by simpa [g] using h⟩
theorem apl_sel {m : Nat → Q} {j s} (x : Q) : ∀ n, (∀ i < n, (m i).bit j = decide (i = s)) → (Q.apl m x n).bit j = (decide (s < n) && x.bit s)
  | 0, _ => by simp [Q.apl, Q.bit, show (0 : Q) = 0#128 from rfl]
  | n + 1, h => by
    have ih := apl_sel x n fun i c => h i (by omega)
    rw [Q.apl]; by_cases c' : n = s
    · subst c'; split <;> simp_all [Q.bit_add]
    · split <;> simp [Q.bit_add, ih, h n, c', show s < n + 1 ↔ s < n by omega]
theorem lo_bit (x : Q) {j} (h : j < 64) : (lo x).toNat.testBit j = x.bit j := by
  show (BitVec.extractLsb' 0 64 (show BitVec 128 from x)).getLsbD j = _; rw [BitVec.getLsbD_extractLsb']; simp [h, Q.bit]
theorem hi_bit (u : K) {j} (h : ¬ j < 64) : u.toNat.testBit j = false := BitVec.getLsbD_of_ge u j (by omega)
theorem sel_bit {v a σ} (h : selOk VT v a σ = true) (x : Q) {j} (b : a ≤ j) (c : j < 64) : (vw VT v x).bit j = (decide (σ j < 128) && x.bit (σ j)) := by
  simp only [selOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, List.mem_range'_1] at h
  rw [vw, if_neg h.1]; exact apl_sel x _ (h.2 j (by omega))
theorem bit_val {v s} (h : bitOk VT v s = true) (x : Q) : vw VT v x + 0 = if (lo x).toNat.testBit s then 1 else 0 := by
  simp only [bitOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  rw [add_zero, vw, if_neg h.1.1, lo_bit _ h.1.2]
  refine (Q.apl_congr _ _ h.2).trans ((apl_sum ..).trans ?_)
  rw [Finset.sum_eq_single s (fun i _ n => by simp [n]) fun n => absurd (Finset.mem_range.2 (by omega)) n, if_pos rfl]
def Tg (u : Nat) (c : Nat × Nat × Nat) : Prop := u / 2 ^ 32 % 2 ^ 8 = c.1 ∧ u / 2 ^ 40 % 2 ^ 16 = c.2.1 ∧ u % 2 ^ 32 = c.2.2
theorem Tg.xor {u v a b c a' b' c'} (h : Tg u (a, b, c)) (h' : Tg v (a', b', c')) : Tg (u ^^^ v) (a ^^^ a', b ^^^ b', c ^^^ c') := by
  simp only [Tg, Nat.xor_div_two_pow, Nat.xor_mod_two_pow] at *; simp only [h, h', and_self]
theorem tag_inv {x k h t q c p a} (o : tagOk VT x k h t = true) (b : x.2.1 + x.2.2 ≤ 64 ∧ x.2.2 ≤ 32) (r : Rn B VT x0 (tag q t c) p a) : ∃ u p', Tg u.toNat (k, h, I x (lo q) h) ∧ Rn B VT x0 (c (e u)) p' a := by
  obtain ⟨u, p, r⟩ := inp_inv r
  obtain ⟨z, r⟩ := enf_inv (fm_inv r)
  simp only [tagOk, kj, Bool.and_eq_true, decide_eq_true_eq] at o
  refine ⟨u, p, ?_, r⟩
  have l : (lo q).toNat / 2 ^ (x.2.1 + 2 * h) % 2 ^ (x.2.2 - 2 * h) < 2 ^ 32 := (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have : u.toNat = (lo t.2).toNat ^^^ (lo q).toNat / 2 ^ (x.2.1 + 2 * h) % 2 ^ (x.2.2 - 2 * h) := Nat.eq_of_testBit_eq fun j => by
    rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases c : j < 64
    · have := congrArg (Q.bit · j) (CharTwo.add_eq_zero.1 z)
      simp only [fv, Q.bit_add, sel_bit o.1.1.1 _ (Nat.zero_le _) c, sel_bit o.1.1.2 _ (Nat.zero_le _) c, id, show j < 128 by omega, decide_true, Bool.true_and, g, List.getD_cons_zero] at this
      rw [← lo_bit (e u) c, lo_e, ← lo_bit t.2 c] at this
      rw [this, Bool.xor_comm]; congr 1; split
      · next d => rw [lo_bit _ (by omega), decide_eq_true d, decide_eq_true (by omega), Nat.add_comm j]
      · next d => simp [d]
    · rw [hi_bit _ c, hi_bit _ c, decide_eq_false (by omega)]; rfl
  have := this ▸ Tg.xor (a' := 0) (b' := 0) ⟨o.1.2.1, o.1.2.2, o.2⟩ ⟨by simp only; omega, by simp only; omega, Nat.mod_eq_of_lt l⟩
  simpa only [Nat.xor_zero, I] using this
theorem I_div (x p) {h} (b : 2 * h ≤ x.2.2) : I x p 0 / 4 ^ h = I x p h := Nat.eq_of_testBit_eq fun j => by
  rw [show 4 ^ h = 2 ^ (2 * h) by rw [pow_mul]; rfl]
  simp only [I, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_two_pow_mul]
  congr 2 <;> first | (apply decide_eq_decide.2; omega) | (congr 1; omega)
theorem I_bit (x p h) {j} (b : j < x.2.2 - 2 * h) : (I x p h).testBit j = p.toNat.testBit (x.2.1 + 2 * h + j) := by
  simp [I, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_two_pow_mul, b, Nat.add_comm j, show ¬ x.2.2 ≤ 2 * h + j by omega]
theorem tl_eq : π.kf = true ∧ (TL π).val = 24 ∧ ns π = 5 ∨ π.kf = false ∧ (TL π).val = 20 ∧ ns π = 4 := by unfold TL ns; cases π.kf <;> simp
theorem zf (c : List K) (U : Q) {t} (T : Tg (lo U).toNat t) (k : t.1 = 2 ∨ t.1 = 3) : let z := mkS ((c.map e ++ List.replicate (TL π) (cst 0)).take (TL π) ++ [U])
    (∀ i < (TL π).val, ln z i = c.getD i 0) ∧ Wf π z ∧ cl π z = t := by
  intro z
  have t' := tl_eq (π := π)
  have l : ((c.map e ++ List.replicate (TL π) (cst 0)).take (TL π)).length = (TL π).val := by simp
  have a : z (TL π) = lo U := by simp only [z, mkS, List.getD_eq_getElem?_getD, List.getElem?_append_right l.le, l, Nat.sub_self]; rfl
  have b : ∀ i, (TL π).val < i → i < 25 → ln z i = 0 := fun i u v => by rw [ln_mk _ v, g, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
  have n : kind π z = t.1 := by rw [kind, a]; exact T.1
  refine ⟨fun i u => ?_, ⟨by omega, fun q => by rw [d4, b, b, b, b] <;> simp_all⟩, by rw [cl, if_neg (by omega), n, jj, ii, a, T.2.1, T.2.2]⟩
  rw [ln_mk _ (by omega), ← lo_e (c.getD i 0), ← ge]; congr 1
  simp only [g, List.getD_eq_getElem?_getD, List.getElem?_append_left (l ▸ u), List.getElem?_take_of_lt u, List.getElem?_append, List.getElem?_replicate]
  split; rfl; rw [List.getElem?_eq_none (by omega)]; split <;> rfl
theorem ofz {z : St} {c : List K} (h : ∀ i < (TL π).val, ln z i = c.getD i 0) : (List.ofFn z).take (TL π) = (c ++ List.replicate (TL π) 0).take (TL π) := by
  refine List.ext_getElem (by simp) fun i a b => ?_
  have : i < (TL π).val := by simp at b; omega
  have q := h i this
  simp only [ln, Fin.ofNat, Nat.mod_eq_of_lt (show i < 25 by omega), List.getD_eq_getElem?_getD] at q
  simp only [List.getElem_take, List.getElem_ofFn, q, List.getElem_append, List.getElem_replicate]; split
  · next d => simp [d]
  · rw [List.getElem?_eq_none (by omega)]; rfl
theorem pre {w r : List K} {m n} (h : w.drop m <+: r) : w <+: (w ++ List.replicate n 0).take m ++ r := by
  by_cases c : m ≤ w.length
  · rw [List.take_append_of_le_length c]; conv_lhs => rw [← List.take_append_drop m w]
    exact (List.prefix_append_right_inj _).2 h
  · rw [List.take_append, List.take_of_length_le (by omega), List.append_assoc]; exact List.prefix_append ..
theorem link_inv {t i n j w d k p a} (T : Tg t.toNat (2, 0, i)) (b : j < 1000) (r : Rn B VT x0 (chain π.kf (TL π) (e t) (n + 1) j (List.map e w) (List.map e d) k) p a) :
    ∃ z y, B (z, y) ∧ (∀ i < (TL π).val, ln z i = (d ++ w).getD i 0) ∧ Wf π z ∧ cl π z = (2, j, i) ∧ Rn B VT x0 (chain π.kf (TL π) (e t) n (j + 1) ((w.drop (TL π - d.length)).map e) ((FamilyFormats.dig π z y).l.map e) k) p a := by
  obtain ⟨y, m, r⟩ := kc_inv (fm_inv r)
  rw [← List.map_append] at m r; rw [List.length_map, ← List.map_drop] at r
  have : (lo (fv VT (Q.of (j * 2 ^ 40)) [(0, e t)])).toNat = t.toNat ^^^ j * 2 ^ 40 := Nat.eq_of_testBit_eq fun c => by
    by_cases u : c < 64
    · rw [lo_bit _ u, Nat.testBit_xor, ← lo_e t, lo_bit _ u, lo_e]; show Q.bit (e t + _) c = _; rw [Q.bit_add]; congr 1; simp [fv, Q.bit, Q.of, BitVec.getLsbD_ofNat, -BitVec.getLsbD_eq_getElem, show c < 128 by omega]
    · rw [Nat.testBit_xor, hi_bit _ u, hi_bit _ u, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show _ < 2 ^ 64 by omega) (Nat.pow_le_pow_right (by omega) (by omega)))]; rfl
  have z := zf (π := π) (d ++ w) _ (this ▸ T.xor (a' := 0) (b' := j) (c' := 0) ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩) (.inl rfl)
  exact ⟨_, y, m, z.1, z.2.1, by simpa using z.2.2, r⟩
theorem chain_inv {t i k p a} (T : Tg t.toNat (2, 0, i)) : ∀ n j w s d, j + n < 1000 → Cn π B i j s d → Rn B VT x0 (chain π.kf (TL π) (e t) n (j + 1) (List.map e w) (d.l.map e) k) p a →
    ∃ s' d', Cn π B i (j + n) (s ++ s') d' ∧ (w.length ≤ n * (TL π - 4) → w <+: words π s') ∧ Rn B VT x0 (k (d'.l.map e)) p a
  | 0, _, w, s, d, _, c, r => ⟨[], d, by simpa using c, fun h => by simp at h; simp [h], r⟩
  | n + 1, j, w, s, d, b, c, r => by
    obtain ⟨z, y, m, z1, z2, z3, r⟩ := link_inv T (by omega) r
    have t' := tl_eq (π := π)
    obtain ⟨s', d', c, u, r⟩ := chain_inv T n (j + 1) _ _ _ (by omega) (.next (by rw [d4, z1, z1, z1, z1] <;> first | exact c | omega) z2 z3 m) r
    refine ⟨z :: s', d', by simpa [Nat.add_assoc, Nat.add_comm 1] using c, fun h => ?_, r⟩
    rw [words, List.flatMap_cons, ofz z1, if_neg (by rw [show jj π z = j + 1 from congrArg (·.2.1) z3]; omega), List.drop_take]
    exact pre (u (by rw [Nat.succ_mul] at h; simp [D.l]; omega))
theorem dot_inv {ps c k p a} (h : Rn B VT x0 (.op (.dot ps c) k) p a) : Rn B VT x0 (k [dotV c ps]) p a := h
theorem mx_inv {c o k p a} (h : Rn B VT x0 (mx c o k) p a) : Rn B VT x0 (k (fv VT 0 [(0, g c o), (0, g c (o + 4)), (1, g c (o + 1)), (1, g c (o + 5))]) (fv VT 0 [(0, g c o), (1, g c (o + 1))])) p a := by
  rw [mx] at h; have h := fm_inv h; exact fm_inv h
theorem pk_inj {a b c d} (h : e a + q2 0 b = e c + q2 0 d) : a = c ∧ b = d := by
  have u := congrArg lo h; have v := congrArg hi h
  simp only [e, q2_add, lo, hi, lo_q2, hi_q2] at u v; exact ⟨by simpa using u, by simpa using v⟩
variable (h1 : ∀ b, vw VT 1 (e b) = q2 0 b)
include h1
theorem sel4_inv {b0 b1 : Bool} {c d : List K} {o k p a} (r : Rn B VT x0 (sel4 (if b0 then 1 else 0) (if b1 then 1 else 0) (c.map e) (d.map e) o k) p a) :
    (d.getD o 0 = c.getD (4 * (b0.toNat + 2 * b1.toNat) + o) 0 ∧ d.getD (o + 1) 0 = c.getD (4 * (b0.toNat + 2 * b1.toNat) + (o + 1)) 0) ∧ Rn B VT x0 k p a := by
  have r := dot_inv (mx_inv r); have r := dot_inv (mx_inv r); have r := dot_inv (fm_inv r); have r := fm_inv r
  obtain ⟨z, r⟩ := enf_inv r
  refine ⟨?_, r⟩
  simp only [fv, ge, h1, show ∀ x, vw VT 0 x = x from fun _ => rfl, show ∀ x : Q, g [x] 0 = x from fun _ => rfl, dotV] at z
  rw [Nat.add_comm _ o, Nat.add_comm _ (o + 1)]; simp only [Nat.add_comm 8 o, Nat.add_assoc] at z ⊢
  refine pk_inj ?_; clear * - z; generalize List.getD c = c, List.getD d = d, e = E, q2 0 = F at z ⊢
  cases b0 <;> cases b1 <;> simp only [Bool.false_eq_true, if_true, if_false, Bool.toNat_true, Bool.toNat_false, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero] at z ⊢ <;> grind
theorem sel2_inv {b : Bool} {c d : List K} {C o k p a} (hc : ∀ i < 8, g C i = e (c.getD i 0)) (ho : o < 3) (r : Rn B VT x0 (sel2 (if b then 1 else 0) C (d.map e) o k) p a) :
    (d.getD o 0 = c.getD (o + 4 * b.toNat) 0 ∧ d.getD (o + 1) 0 = c.getD (o + (1 + 4 * b.toNat)) 0) ∧ Rn B VT x0 k p a := by
  have r := fm_inv (mx_inv r)
  obtain ⟨z, r⟩ := enf_inv r
  refine ⟨?_, r⟩
  rw [hc _ (by omega), hc _ (by omega), hc _ (by omega), hc _ (by omega)] at z
  simp only [fv, ge, h1, show ∀ x, vw VT 0 x = x from fun _ => rfl, dotV] at z
  refine pk_inj ?_; clear * - z; generalize List.getD c = c, List.getD d = d, e = E, q2 0 = F at z ⊢
  cases b <;> simp only [Bool.false_eq_true, if_true, if_false, Bool.toNat_true, Bool.toNat_false, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero] at z ⊢ <;> grind
theorem climb_inv {x q nb w k a} (b : x.2.1 + x.2.2 ≤ 64 ∧ x.2.2 ≤ 32) : ∀ (l : List (Nat × Nat × Nat × Q)) h d p, 2 * (h + l.length) ≤ x.2.2 →
    (∀ s ∈ l.zipIdx h, (bitOk VT s.1.1 (x.2.1 + 2 * s.2) = true ∧ bitOk VT s.1.2.1 (x.2.1 + 2 * s.2 + 1) = true) ∧ tagOk VT x 3 (s.2 + 1) s.1.2.2 = true) → Path π B nb (I x (lo q) 0) w h d →
    Rn B VT x0 (climb π.kf (TL π) q l (d.l.map e) k) p a → ∃ d' p', Path π B nb (I x (lo q) 0) w (h + l.length) d' ∧ Rn B VT x0 (k (d'.l.map e)) p' a
  | [], _, d, p, _, _, t, r => ⟨d, p, t, r⟩
  | s :: l, h, d, p, n, o, t, r => by
    simp only [List.zipIdx_cons, List.forall_mem_cons, List.length_cons] at o n
    obtain ⟨c, p, lc, r⟩ := inps_inv _ _ _ r
    obtain ⟨u, p, T, r⟩ := tag_inv o.1.2 b r
    have r := fm_inv (fm_inv r)
    simp only [fv, bit_val o.1.1.1, bit_val o.1.1.2, List.nil_append] at r
    obtain ⟨s1, r⟩ := sel4_inv h1 r; obtain ⟨s2, r⟩ := sel4_inv h1 r
    obtain ⟨y, m, r⟩ := kc_inv r
    obtain ⟨z1, z2, z3⟩ := zf (π := π) c (e u) ((lo_e u).symm ▸ T) (.inr rfl)
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]
    refine climb_inv b l _ _ p (by omega) o.2 (.node ?_ z2 (by rw [z3, I_div _ _ (by omega)]) m) r
    have t' := tl_eq (π := π)
    have : I x (lo q) h % 4 = ((lo q).toNat.testBit (x.2.1 + 2 * h)).toNat + 2 * ((lo q).toNat.testBit (x.2.1 + 2 * h + 1)).toNat := by
      rw [← I_bit x _ h (j := 1) (by omega), ← Nat.add_zero (x.2.1 + 2 * h), ← I_bit x _ h (j := 0) (by omega), Nat.toNat_testBit, Nat.toNat_testBit]; omega
    rw [← this] at s1 s2
    rw [I_div _ _ (by omega), d4, z1, z1, z1, z1, ← s1.2, ← s2.1, ← s2.2, ← Nat.add_zero (4 * _), ← s1.1] <;> first | exact t | omega
/-- the words of the cap lie in the steps r -/
def Cap (π : FamilyFormats.Par) (r : List St) (cap : List Q) : Prop := ∀ i < cap.length, ∃ z, r[i / (TL π - 4)]? = some z ∧ kind π z = 1 ∧ g cap i = e (ln z (4 + i % (TL π - 4)))
omit h1 in
theorem rdz_ok (z) : ∀ l o, (rdz z l o).length = l.countP (· = none) ∧ ∀ n, l.take n = List.replicate n none → ∀ m < n, g (rdz z l o) m = e (z (o + m))
  | [], _ => ⟨rfl, fun n h m b => by cases n; omega; cases h⟩
  | some _ :: l, o => ⟨by simp [rdz, (rdz_ok z l _).1], fun n h m b => by cases n; omega; cases h⟩
  | none :: l, o => ⟨by simp [rdz, (rdz_ok z l _).1], fun n h m b => by
      cases n; omega
      cases m; rfl
      exact ((rdz_ok z l (o + 1)).2 _ (List.cons.inj h).2 _ (by omega)).trans (by rw [Nat.add_right_comm]; rfl)⟩
theorem top_inv {r cap q b o d k p a s} (C : Cap π r cap) (n : 4 * (o + 1 + b.isSome.toNat) ≤ cap.length) (hb : ∀ v ∈ b, bitOk VT v s = true) (h : Rn B VT x0 (top q b (cap.drop (4 * o)) (D.l d |>.map e) k) p a) :
    (∃ z, r[(o + (b.isSome && (lo q).toNat.testBit s).toNat) / ns π]? = some z ∧ kind π z = 1 ∧ d4 z (4 * (1 + (o + (b.isSome && (lo q).toNat.testBit s).toNat) % ns π)) = d) ∧ Rn B VT x0 k p a := by
  have gd : ∀ i, g (cap.drop (4 * o)) i = g cap (4 * o + i) := fun i => by simp [g]
  have fin : ∀ t, 4 * (t + 1) ≤ cap.length → (∀ l < 4, lo (g cap (4 * t + l)) = d.l.getD l 0) → ∃ z, r[t / ns π]? = some z ∧ kind π z = 1 ∧ d4 z (4 * (1 + t % ns π)) = d := fun t n x => by
    have : ∀ l < 4, ∃ z, r[t / ns π]? = some z ∧ kind π z = 1 ∧ ln z (4 * (1 + t % ns π) + l) = d.l.getD l 0 := fun l c => by
      obtain ⟨z, u, v, w⟩ := C (4 * t + l) (by omega)
      rw [← x l c, w, lo_e]
      rcases tl_eq (π := π) with ⟨-, a, b⟩ | ⟨-, a, b⟩ <;> rw [a] at u ⊢ <;> rw [b] <;> exact ⟨z, by rw [← u]; congr 1; omega, v, by congr 1; omega⟩
    obtain ⟨z, u, v, w0⟩ := this 0 (by omega); obtain ⟨_, u1, -, w1⟩ := this 1 (by omega); obtain ⟨_, u2, -, w2⟩ := this 2 (by omega); obtain ⟨_, u3, -, w3⟩ := this 3 (by omega)
    cases u.symm.trans u1; cases u.symm.trans u2; cases u.symm.trans u3
    exact ⟨z, u, v, by rw [d4, w1, w2, w3, ← Nat.add_zero (4 * _), w0]; rfl⟩
  cases b with
  | none =>
    obtain ⟨a0, h⟩ := enf_inv h; obtain ⟨a1, h⟩ := enf_inv h; obtain ⟨a2, h⟩ := enf_inv h; obtain ⟨a3, h⟩ := enf_inv h
    simp only [dotV, cst, id, one_mul, CharTwo.add_eq_zero, List.getD_eq_getElem?_getD, List.getElem?_drop] at a0 a1 a2 a3
    refine ⟨fin o n fun l c => ?_, h⟩
    match l, c with
    | 0, _ => exact (congrArg lo a0).trans (lo_e _)
    | 1, _ => exact (congrArg lo a1).trans (lo_e _)
    | 2, _ => exact (congrArg lo a2).trans (lo_e _)
    | 3, _ => exact (congrArg lo a3).trans (lo_e _)
  | some v =>
    rw [top] at h; have h := fm_inv h
    simp only [fv, bit_val (hb v rfl)] at h
    have lc : ∀ i, ((cap.drop (4 * o)).map lo).getD i 0 = lo (g cap (4 * o + i)) := fun i => by
      rw [← gd]; simp only [g, List.getD_eq_getElem?_getD, List.getElem?_map]; cases (cap.drop (4 * o))[i]? <;> rfl
    have hc : ∀ i < 8, g (cap.drop (4 * o)) i = e (((cap.drop (4 * o)).map lo).getD i 0) := fun i c => by
      obtain ⟨z, -, -, w⟩ := C (4 * o + i) (by simp at n; omega); rw [lc, gd, w, lo_e]
    obtain ⟨s1, h⟩ := sel2_inv h1 hc (by omega) h; obtain ⟨s2, h⟩ := sel2_inv h1 hc (by omega) h
    simp only [lc] at s1 s2
    refine ⟨fin _ (by have := Bool.toNat_le ((lo q).toNat.testBit s); simp at n ⊢; omega) fun l c => ?_, h⟩
    simp only [Option.isSome_some, Bool.true_and]
    match l, c with
    | 0, _ => rw [s1.1]; congr 2; omega
    | 1, _ => rw [s1.2]; congr 2; omega
    | 2, _ => rw [s2.1]; congr 2; omega
    | 3, _ => rw [s2.2]; congr 2; omega
omit h1 in
theorem step_inv {nz l tg d p a} {k : List Q → List Q → List Q → PG Q} (o : stepOk VT π.kf (TL π) nz l tg = true) (h : Rn B VT x0 (fill l (D.l d |>.map e) [] fun x w => nonce (g x (TL π)) tg (kc π.kf x (k w))) p a) :
    ∃ z y p', IsStep π z ∧ jj π z = nz ∧ d4 z 0 = d ∧ B (z, y) ∧ Rn B VT x0 (k (rdz (ln z) l 4) ((FamilyFormats.dig π z y).l.map e) (lanes y)) p' a := by
  obtain ⟨v, u, p, a1, a2, a3, h⟩ := fill_inv _ _ _ _ h
  simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq] at o
  have t' := tl_eq (π := π)
  have q : ∀ i < 21, ln (mkS (d.l.map e ++ v)) (4 + i) = lo (g v i) := fun i c => by rw [ln_mk _ (by omega), Nat.add_comm]; rfl
  have tz : mkS (d.l.map e ++ v) (TL π) = lo (g v (TL π - 4)) := by rw [← q _ (by omega), Nat.add_sub_cancel' (by omega), ln_mk _ (TL π).2]; rfl
  obtain ⟨T, h⟩ : kj (g (d.l.map e ++ v) (TL π)) 1 nz = true ∧ Rn B VT x0 (kc π.kf (d.l.map e ++ v) (k ([] ++ u))) p a := by
    cases tg with
    | none =>
      obtain ⟨c, x, y⟩ := Option.any_eq_true _ _ |>.1 o.2
      exact ⟨by rw [kj, show lo (g _ _) = _ from tz, a2 _ _ x]; exact y, h⟩
    | some t =>
      rw [nonce] at h; obtain ⟨z, h⟩ := enf_inv (fm_inv h)
      simp only [Bool.and_eq_true, kj, decide_eq_true_eq] at o ⊢
      have : (lo (g (d.l.map e ++ v) (TL π))).toNat / 2 ^ 32 = (lo t.2).toNat / 2 ^ 32 := Nat.eq_of_testBit_eq fun j => by
        rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
        by_cases c : j + 32 < 64
        · rw [lo_bit _ c, lo_bit _ c, ← show _ = t.2 from CharTwo.add_eq_zero.1 z, sel_bit o.2.1 _ (by omega) c]; simp; omega
        · rw [hi_bit _ c, hi_bit _ c]
      exact ⟨by omega, h⟩
  obtain ⟨y, m, h⟩ := kc_inv h
  simp only [kj, decide_eq_true_eq] at T
  have n : kind π (mkS (d.l.map e ++ v)) = 1 := T.1
  refine ⟨_, y, p, ⟨⟨by omega, fun f => ?_⟩, n⟩, T.2, by rw [d4, ln_mk, ln_mk, ln_mk, ln_mk] <;> first | omega | simp [g, D.l, lo_e], m, a3 _ 4 (o.1.1 ▸ q) ▸ h⟩
  have z := o.1.2.resolve_left (by simp [f])
  have : ∀ i < 4, ln (mkS (d.l.map e ++ v)) (4 + (17 + i)) = 0 := fun i c => by
    rw [q _ (by omega), a2 _ 0 (by rw [List.getD_eq_getElem?_getD, ← List.getElem?_drop, z]; interval_cases i <;> rfl)]; rfl
  rw [d4, this 0 (by omega), this 1 (by omega), this 2 (by omega), this 3 (by omega)]
variable {N : KFm π} {f : N.X} {hh nb : Nat} (hN : ∀ i, N.ix f i = i ∧ N.hh f i = hh + 1 ∧ N.nb f i = nb) (h0 : 0 < N.ncap f)
include hN h0
theorem body_ex {a} : ∀ (p : List HI) v s0 cap tp sj sn (zs : List St) r (d d0 : D), okK VT π.kf (TL π) (N.ncap f) hh nb π.J π.hd p zs.length cap.length sj sn = true →
    (0 < zs.length → s0 = d0.l.map e ∧ (zs.length ≤ N.ncap f → d0 = d)) → Cap π r cap → (zs.length < N.ncap f → r = zs) → (sn = true → cap.take 4 = [x0 1, x0 2, x0 3, x0 4]) →
    Rn B VT x0 (interp π.kf (TL π) p v ⟨d.l.map e, s0, cap⟩) tp a → ∃ b, Pf p v a b ∧ ∀ sd : Bn π, (0 < zs.length → ∀ (j : Fin (π.J + 1)) y, B (seed π d0 j, y) → sd j = y) →
      Ex B N f (iop VT (N.ncap f) p v zs.length cap sj sd) (some d) zs (if zs.length < N.ncap f then [] else [r]) ([x0 1, x0 2, x0 3, x0 4], b) := by
  intro p; induction p with
  | nil => intro v s0 cap tp sj sn zs r d d0 o _ _ _ s h; exact ⟨_, ⟨_, (ar_pre [] v v _ rfl h rfl).1, List.prefix_refl _, le_rfl⟩, fun _ _ => by rw [iop, s o]; exact .ret⟩
  | cons i p ih =>
    intro v s0 cap tp sj sn zs r d d0 o H C R S h
    have t' := tl_eq (π := π)
    cases i <;> simp only [okK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at o <;> rw [interp] at h
    · next i =>
      cases i
      case inp =>
        simp only [Bool.and_eq_true] at o
        obtain ⟨w, x⟩ := Option.isSome_iff_exists.1 (tail_ok (.ar .inp :: p) v tp o.2 h)
        have y := ar_pre (.ar .inp :: p) v v tp o.2 h x
        exact ⟨_, ⟨_, y.1, y.2, le_rfl⟩, fun _ _ => by rw [iop, x, S o.1]; exact .ret⟩
      case mux => exact (ih _ _ _ _ _ _ _ _ _ _ o H C R S h).imp fun _ x => ⟨x.1.le (by simp only [hl, sz]; omega), x.2⟩
      case pub | call => cases o
      all_goals
        simp only [Rn, Ins.map, nat, iop, arith, cst, id, Bool.or_false] at h o ⊢
        first | exact (ih _ _ _ _ _ _ _ _ _ _ o H C R S h).imp fun _ x => ⟨x.1.le (by simp only [hl, sz]; omega), x.2⟩ | (split_ifs at h <;> first | cases h | (simp only [*, if_true, if_false]; exact (ih _ _ _ _ _ _ _ _ _ _ o H C R S h).imp fun _ x => ⟨x.1.le (by simp only [hl, sz]; omega), x.2⟩))
    · next l =>
      obtain ⟨⟨⟨o1, o3, o4, o5⟩, o6⟩, o⟩ := o
      obtain ⟨z, y, tp, z1, z2, rfl, m, h⟩ := step_inv (tg := none) (k := fun w d _ => interp π.kf (TL π) p v ⟨d, d, cap ++ w⟩) o6 h
      cases R o1
      have q := rdz_ok (ln z) l 4
      obtain ⟨b, pf, x⟩ := ih _ _ _ _ sj sn (zs ++ [z]) (zs ++ [z]) _ _ (by simpa [q.1] using o) (fun _ => ⟨rfl, fun _ => rfl⟩) (fun i c => by
        by_cases u : i < cap.length
        · obtain ⟨w, w1, w2, w3⟩ := C i u
          exact ⟨w, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 w1).1, w1], w2, by rw [← w3]; simp [g, List.getElem?_append_left u]⟩
        · rw [List.length_append, q.1] at c
          refine ⟨z, by rw [show i / (TL π - 4) = zs.length by rcases t' with ⟨-, a, -⟩ | ⟨-, a, -⟩ <;> rw [a] at o3 o4 ⊢ <;> omega]; simp, z1.2, ?_⟩
          rw [show i % (TL π - 4) = i - cap.length by rcases t' with ⟨-, a, -⟩ | ⟨-, a, -⟩ <;> rw [a] at o3 o4 ⊢ <;> omega, ← q.2 _ o5 _ (by omega)]; simp [g, List.getElem?_append_right (Nat.le_of_not_lt u)])
        (fun _ => rfl) (fun s => by rw [List.take_append_of_le_length (by have := congrArg List.length (S s); simp at this; omega), S s]) h
      refine ⟨b, pf, fun _ _ => .step z1 z2 m rfl fun c g => ?_⟩
      have := x c.2 fun _ => g.2
      rw [List.length_append, List.length_singleton] at this
      rw [if_pos o1, List.nil_append]; split
      · rwa [if_neg (by omega : ¬ zs.length + 1 < N.ncap f)] at this
      · rwa [if_pos (by omega : zs.length + 1 < N.ncap f)] at this
    · have h := dot_inv (dot_inv (dot_inv (dot_inv h)))
      obtain ⟨a0, h⟩ := enf_inv (c := x0 1) h; obtain ⟨a1, h⟩ := enf_inv (c := x0 2) h; obtain ⟨a2, h⟩ := enf_inv (c := x0 3) h; obtain ⟨a3, h⟩ := enf_inv (c := x0 4) h
      simp only [dotV, cst, id, one_mul, CharTwo.add_eq_zero] at a0 a1 a2 a3
      simp only [iop, if_neg (Nat.not_lt.2 o.1.2.2)]
      refine (ih _ (d.l.map e) _ _ _ _ _ _ _ _ o.2 (fun u => ⟨by rw [(H u).2 o.1.1.le], (H u).2⟩) C R (fun _ => ?_) h).imp fun _ x => ⟨x.1.le (by simp only [hl, sz, List.length_take]; omega), x.2⟩
      rw [← a0, ← a1, ← a2, ← a3]
      match cap, o.1.2.1 with | _ :: _ :: _ :: _ :: _, _ => rfl
    · next l tg =>
      obtain ⟨⟨o1, o6⟩, o⟩ := o
      obtain ⟨z, y, tp, z1, z2, rfl, m, h⟩ := step_inv (k := fun w d y => interp π.kf (TL π) p (v ++ w ++ y) ⟨d, s0, cap⟩) o6 h
      obtain ⟨b, pf, x⟩ := ih _ _ _ _ sj sn (zs ++ [z]) r _ d0 (by simpa using o) (fun _ => ⟨(H (by omega)).1, fun u => by simp at u; omega⟩) C (fun u => by simp at u; omega) S h
      refine ⟨b, pf.le (by simp only [hl, sz]; omega), fun sd s => .step (n'' := 0) z1 z2 m (if_neg (by omega)).symm fun c g => ?_⟩
      have := x sd fun _ => s (by omega)
      rw [List.length_append, List.length_singleton, if_neg (by omega : ¬ zs.length + 1 < N.ncap f)] at this
      rwa [if_neg (by omega), if_neg (by omega), List.append_nil, g.1]
    · next l =>
      obtain ⟨y, m, h⟩ := call_inv h
      rw [tk25] at h
      obtain ⟨b, pf, x⟩ := ih _ _ _ _ _ _ _ _ _ _ o.2 H C R S h
      refine ⟨b, pf.le (by simp only [hl, sz]; omega), fun sd s => ?_⟩
      have : mkS (s0 ++ l.map cst) = seed π d0 sj := funext fun i => by
        have : lo ((s0 ++ l.map cst).getD i 0) = (d0.l ++ l.map lo).getD i 0 := by
          rw [(H o.1.1).1, show l.map cst = l from List.map_id _, show d0.l ++ l.map lo = (d0.l.map e ++ l).map lo by simp [Function.comp_def, lo_e]]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases (d0.l.map e ++ l)[i.1]? <;> rfl
        rw [mkS, this, o.1.2.2, seed]; unfold TL; cases π.kf <;> fin_cases i <;> rfl
      rw [iop, s o.1.1 (Fin.ofNat _ sj) y (by rw [show (Fin.ofNat (π.J + 1) sj).val = sj from Nat.mod_eq_of_lt (by omega), ← this]; exact m)]
      exact x sd s
    · next x q nw t lv u w =>
      obtain ⟨⟨⟨⟨⟨o1, o2, o3, o4, o5, o6, o7, o8, o9⟩, ob⟩, ot⟩, ol⟩, o⟩ := o
      obtain ⟨c, tp, lc, h⟩ := inps_inv _ _ _ h
      obtain ⟨g, tp, T, h⟩ := tag_inv ot ⟨o5, o6⟩ h
      rw [Nat.add_comm 1, ← o2] at h
      obtain ⟨z, y, m, z1, z2, z3, h⟩ := link_inv (d := []) T (by omega) h
      obtain ⟨s, d', cn, pf, h⟩ := chain_inv T nb 0 _ _ _ (by omega) (.first z2 z3 m) h
      rw [Nat.zero_add] at cn
      obtain ⟨d', tp, pt, h⟩ := climb_inv h1 ⟨o5, o6⟩ lv 0 _ _ (by omega) ol (.col cn rfl) h
      obtain ⟨⟨z', k1, k2, k3⟩, h⟩ := top_inv h1 C o9 (fun v m => by cases m; exact ob) h
      obtain ⟨b, pr, ex⟩ := ih _ _ _ _ _ _ _ _ _ _ o H C R S h
      have : I x (lo (v.getD q 0)) 0 / 4 ^ (hh + 1) + π.hd = u + (w.isSome && (lo (v.getD q 0)).toNat.testBit (x.2.1 + 2 * (hh + 1))).toNat := by
        rw [I_div _ _ (by omega), I, o7, o8, Nat.add_sub_cancel_left, Nat.add_right_comm]; congr 1; cases w
        · simp [Nat.mod_one]
        · simp only [Option.isSome_some, Bool.toNat_true, pow_one, Bool.true_and, ← Nat.toNat_testBit]; cases Nat.testBit _ _
          exacts [Nat.xor_zero _, Nat.xor_one_of_even (even_two_mul _)]
      refine ⟨b, pr.le (by simp only [hl, sz]; omega), fun sd hs => .read (r := r) (w := words π ([z] ++ s)) (by rw [if_neg (by omega)]; rfl) (by rw [KFm.tq, (hN _).1, (hN _).2.1, this]; exact k1) k2
        (by rw [KFm.tp, (hN _).1, (hN _).2.1, (hN _).2.2, this]; rw [Nat.zero_add, o4, ← k3] at pt; exact pt) ?_⟩
      have : c <+: words π ([z] ++ s) := by
        rw [words, List.singleton_append, List.flatMap_cons, ofz z1, if_pos (show jj π z = 0 from congrArg (·.2.1) z3)]
        exact pre (pf (by rcases t' with ⟨-, a, -⟩ | ⟨-, a, -⟩ <;> rw [a] at o2 ⊢ <;> simp <;> omega))
      rw [← lc, if_neg (Nat.not_lt.2 this.length_le), ← List.prefix_iff_eq_take.1 this]; exact ex sd hs
omit h1 in
/-- rows of the circuit format => an accepted transcript of the leaf's tree, on the public statement. -/
theorem leaf_ex {σ P ln pub val} {A : Adv σ} {t v} (h : check P A t (start π.kf (TL π) ((N.cid f).l.map e) v) = true) (o : okK P.VT π.kf (TL π) (N.ncap f) hh nb π.J π.hd v 0 0 0 false = true)
    (s : P.Sat ln pub val) (hB : ∀ c < P.ncall, B (gate ln c)) (sd) : ∃ b, Ex B N f (iop P.VT (N.ncap f) v #[] 0 [] 0 sd) (some (N.cid f)) [] [] ([0, 1, 2, 3].map fun i => e (pub i), b) := by
  obtain ⟨a, r⟩ := check_sound h s B hB
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have h1 : ∀ b, vw P.VT 1 (e b) = q2 0 b := fun b => by
    have := lv1 (P := P) (ln := fun _ => b) (pub := pub) (val := val) (fun x => (Q.apl_congr x _ h.1).trans (Q.apl_id x)) [0]
    simpa [lv, ev, atom, place, xs, e] using this
  rw [start, show List.map cst _ = _ from List.map_id _] at r
  obtain ⟨b, -, x⟩ := body_ex h1 hN h0 v _ _ [] _ 0 false [] [] _ default o nofun nofun (fun _ => rfl) nofun r
  have := x sd nofun
  rw [List.length_nil, if_pos h0] at this; exact ⟨b, this⟩
omit h1 hN h0 in
/-- check, and the registers 4 .. 4 + n are the In lanes 8 .. 8 + n of call 0 -/
def checkLanes {σ} (P : Prog) (A : Adv σ) (s : σ) (v : PG Fm) (n : Nat) : Bool := (List.range 128).all (fun i => (P.mp.getD 0 #[]).getD i 0 = Q.of (2 ^ i)) && (sym P.ncall P.tb A v s).any fun a => (List.range n).all fun i => a.1[4 + i]? = some (lv 0 [16 + 2 * i])
omit h1 hN h0 in
theorem checkLanes_ok {σ P} {A : Adv σ} {s v n} (h : checkLanes P A s v n = true) : check P A s v = true := by
  simp only [checkLanes, check, Bool.and_eq_true, Option.any_eq_true] at h ⊢; obtain ⟨a, _, e, -⟩ := h; exact ⟨a, e ▸ rfl⟩
omit h1 in
theorem leaf_ex8 {σ P ln pub val n} {A : Adv σ} {t v} (h : checkLanes P A t (start π.kf (TL π) ((N.cid f).l.map e) v) n = true) (o : okK P.VT π.kf (TL π) (N.ncap f) hh nb π.J π.hd v 0 0 0 false = true) (l : 4 + n ≤ hl v 0)
    (s : P.Sat ln pub val) (hB : ∀ c < P.ncall, B (gate ln c)) (sd) : ∃ b, Ex B N f (iop P.VT (N.ncap f) v #[] 0 [] 0 sd) (some (N.cid f)) [] [] ([0, 1, 2, 3].map fun i => e (pub i), b) ∧ ∀ i < n, b[4 + i]? = some (e (ln (16 + 2 * i))) := by
  simp only [checkLanes, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, Option.any_eq_true] at h
  obtain ⟨w, a, y, k⟩ := h; have w := fun x => (Q.apl_congr x _ w).trans (Q.apl_id x)
  have r := sym_ok w s hB (start_sim (fun c => by simp [cst, ev, atom]) ..) t a.1 a.2 y
  have h1 : ∀ b, vw P.VT 1 (e b) = q2 0 b := fun b => by
    have := lv1 (P := P) (ln := fun _ => b) (pub := pub) (val := val) w [0]
    simpa [lv, ev, atom, place, xs, e] using this
  rw [start, show List.map cst _ = _ from List.map_id _] at r
  obtain ⟨b, ⟨u, ⟨c, p⟩, ⟨d, rfl⟩, q⟩, x⟩ := body_ex h1 hN h0 v _ _ [] _ 0 false [] [] _ default o nofun nofun (fun _ => rfl) nofun r
  have := x sd nofun
  rw [List.length_nil, if_pos h0] at this
  refine ⟨_, this, fun i m => ?_⟩
  have z : 4 + i < u.length := (Nat.add_lt_add_left m 4).trans_le (l.trans q)
  rw [List.getElem?_append_left z, ← List.getElem?_append_left (l₂ := c) z, p, List.getElem?_map, k i m]; exact congrArg some (lane w _)
#print axioms leaf_ex8
end TowerProofs.KeccakPrograms
