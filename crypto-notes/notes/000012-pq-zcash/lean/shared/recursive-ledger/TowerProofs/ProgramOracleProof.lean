import TowerProofs.ValidatorSoundLemmas
import TowerProofs.NodeTranscript
import TowerProofs.TagKeyRegisters
/-! A register program read as an oracle proof: a run of the child segment is an accepted transcript of that tree. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace TowerProofs.SlotProgramsModel
open TowerProofs.Rows TowerProofs.BlakeCipher
def toQ : List TowerField.K → List Q
  | a :: b :: l => q2 a b :: toQ l
  | _ => []
def fl (l : List Q) : List TowerField.K := l.flatMap fun q => [BitVec.extractLsb' 0 64 q, BitVec.extractLsb' 64 64 q]
def pos (j : Nat) : List Q → Nat
  | [] => j
  | b :: l => (if b = 0 then 0 else 1) + 2 * pos j l
variable {n0 : Nat}
abbrev Tree (n0 : Nat) := IOP (List TowerField.K) (NF.Cell0 n0) (List TowerField.K) (List Q × List Q)
def reads (l nb : Nat) : List Nat → List Q → (List Q → Tree n0) → Tree n0
  | [], acc, k => k acc
  | i :: r, acc, k => .read l i fun w => if w.length ≠ 8 * ((nb + 3) / 4) then .rej else reads l nb r (acc ++ (toQ w).take nb) k
def sqz (c : Fin n0 → Out) (j : Nat) : List Q := if h : j < n0 then toQ ((c ⟨j, h⟩).lo.l ++ (c ⟨j, h⟩).hi.l) else []
/-- The verifier as an IOP tree; ns = words of the statement. Output: the statement and all registers. -/
def iop (VT : Array (Array Q)) (tv : Nat → List (List Q) → Q) (ns : Nat) : List HI → Array Q → Nat → List Q → Tree n0
  | .fin :: _, e, _, S => .ret (S, e.toList)
  | .ar i :: p, e, nr, S => match arith ⟨VT, tv, fun _ => 0⟩ (i.map (e.getD · 0)) with | some o => iop VT tv ns p (e ++ o) nr S | none => .rej
  | .snd :: p, e, nr, S => .send 2 fun m => iop VT tv ns p (e ++ toQ m) nr S
  | .cns l :: p, e, nr, S => .send (2 * l.length) fun _ => iop VT tv ns p e nr S
  | .com :: p, e, nr, S => .commit 0 (iop VT tv ns p e (nr + 1) S)
  | .stm :: p, e, nr, _ => .commit 0 (.read nr 0 fun w => if (toQ w).length < ns then .rej else iop VT tv ns p (e ++ (toQ w).take ns) (nr + 1) ((toQ w).take ns))
  | .coin keys :: p, e, nr, S => .coin 0 fun c => iop VT tv ns p (e ++ (toQ c.1.hi.l ++ (List.range' 0 keys.length).flatMap (sqz c.2))) nr S
  | .opn l nb qs _ :: p, e, nr, S => reads l nb (qs.map fun q => pos q.j (q.st.map fun s => e.getD s.1 0)) [] fun w => iop VT tv ns p (e ++ w) nr S
  | _, _, _, _ => .rej
def ctD (t : TowerField.K) : D := ⟨0xBB67AE856A09E667#64, 0xA54FF53A3C6EF372#64, t, LF⟩
def ivD (n : Nat) : D := d2 (q2 0xBB67AE856A09E667#64 0xA54FF53A3C6EF372#64) (q2 0x9B05688C510E527F#64 0x5BE0CD191F83D9AB#64 + Q.of (n * 2 ^ 96))
/-- the model's sorts of the counters of rank r -/
structure Std (π : BlakeCipher.Par) (r : Nat) : Prop where
  a : ∀ b : Bool, srt π (ctD (ctr r 1 b.toNat)) = .abs ∧ π.sqc (ctr r 1 b.toNat) = none
  b : ∀ b : Bool, srt π (ctD (ctr r 2 b.toNat)) = .abs ∧ π.sqc (ctr r 2 b.toNat) = some (ctr r 3 0)
  c : ∀ s < 256, srt π (ctD (ctr r 4 s)) = .col (s = 0)
  n : srt π (ctD (ctr r 5 0)) = .node
  d : srt π (ctD (ctr r 6 0)) = .dig r
/-- the node's tags: the round number in a step's last word; the key of tree l, height y, index i -/
def rdOf (z : In) : Nat := z.m1.c.toNat / 2 ^ 32
def keyP (fd : Q × Q) (l y i : Nat) (d : D) : Prop := (l ≠ 1 ∧ l ≤ 256) ∧ y ≤ 32 ∧ i < 2 ^ 32 ∧ d = d2 fd.1 (fd.2 + Tag.ky (l - 1 + 256 * y) i)
def Ks (k : Nat → Nat → D → Prop) (j : Nat) : Nat → List (Q × Q × Q) → Prop
  | _, [] => True
  | y, s :: l => k y (pos j (l.map (·.1))) (d2 s.2.1 s.2.2) ∧ Ks k j (y + 1) l
theorem pos_num (j) : ∀ l : List Q, (∀ b ∈ l, b = 0 ∨ b = 1) → ∃ β : List Bool, l = β.map Tag.toK ∧ pos j l = j * 2 ^ l.length + Tag.num β ∧ Tag.num β < 2 ^ l.length
  | [], _ => ⟨[], rfl, by simp [pos, Tag.num], Nat.one_pos⟩
  | b :: l, h => by
    obtain ⟨β, e, u, v⟩ := pos_num j l fun b m => h b (.tail _ m)
    rcases h b (.head _) with rfl | rfl
    · exact ⟨false :: β, congrArg _ e, by simp [pos, Tag.num, u]; ring, by simp [Tag.num]; omega⟩
    · exact ⟨true :: β, congrArg _ e, by simp [pos, Tag.num, u]; ring, by simp [Tag.num]; omega⟩
theorem ks_of {fd l j g} {k : Nat → Nat → D → Prop} (t : ∀ y i d, keyP fd l y i d → k y i d) (a : l ≠ 1 ∧ l ≤ 256) (b : j < 2 ^ g) : ∀ p y, Tag.Path fd (l - 1) j y p → (∀ s ∈ p, s.1 = 0 ∨ s.1 = 1) → g + y + p.length ≤ 33 → Ks k j y p
  | [], _, _, _, _ => trivial
  | s :: p, y, h, c, n => by
    obtain ⟨β, e, u, v⟩ := pos_num j (p.map (·.1)) (List.forall_mem_map.2 fun b m => c b (.tail _ m))
    rw [List.length_map] at u v; rw [List.length_cons] at n
    refine ⟨t _ _ _ ⟨a, by omega, ?_, by rw [h.1 β e, u]⟩, ks_of t a b p _ h.2 (fun b m => c b (.tail _ m)) (by omega)⟩
    have := Nat.mul_le_mul_right (2 ^ p.length) (Nat.succ_le_of_lt b); have z := Nat.pow_le_pow_right (show 0 < 2 by omega) (show g + p.length ≤ 32 by omega)
    rw [Nat.succ_mul] at this; rw [pow_add] at z; omega
def dq (l : List Q) : D := d2 (l.getD 0 0) (l.getD 1 0)
theorem q2_eta (q : Q) : q2 (BitVec.extractLsb' 0 64 q) (BitVec.extractLsb' 64 64 q) = q := Q.jn_hl q
theorem toQ_fl : ∀ l r, toQ (fl l ++ r) = l ++ toQ r
  | [], _ => rfl
  | q :: l, r => by show q2 _ _ :: toQ (fl l ++ r) = _; rw [q2_eta, toQ_fl l]; rfl
theorem fl_append (a b) : fl (a ++ b) = fl a ++ fl b := List.flatMap_append
theorem fl_len : ∀ l, (fl l).length = 2 * l.length
  | [] => rfl
  | _ :: l => by show (fl l).length + 2 = _; rw [fl_len l]; rfl
theorem wlen : ∀ s : List In, ((halves s).flatMap D.l).length = 8 * s.length
  | [] => rfl
  | _ :: s => congrArg (· + 8) (wlen s)
theorem q2_add' (a b c d : TowerField.K) : q2 a b + q2 c d = q2 (a ^^^ c) (b ^^^ d) := (Q.jn_xor ⟨b⟩ ⟨d⟩ ⟨a⟩ ⟨c⟩).symm
theorem out4_eq (z y) : out4 z y = toQ ((outp z.cv y).lo.l ++ (outp z.cv y).hi.l) := by simp only [out4, q2_add']; rfl
theorem dq_out (z y) : dq ((out4 z y).take 2) = low y := by simp only [out4, q2_add', dq, d2, List.take, List.getD_cons_zero, List.getD_cons_succ, lo_q2, hi_q2]; rfl
variable {B : In × Out → Prop} {ϖ : Par} {π : BlakeCipher.Par}
abbrev Rn (B : In × Out → Prop) (ϖ : Par) (g : PG Q) (p a : List Q) : Prop := OP.Runs B (nat ϖ g p) (some a)
theorem call_inv {t lf x k p a} (h : Rn B ϖ (.op (.call t lf x) k) p a) : ∃ y, B (mkIn t lf x, y) ∧ Rn B ϖ (k (out4 (mkIn t lf x) y)) p a := by
  cases h with | ask m r => exact ⟨_, m, r⟩
theorem keyed_inv {t fd c m k p a} (h : Rn B ϖ (keyed t fd c m k) p a) : ∃ y, B (mkIn t LF (fd.1 :: (fd.2 + c) :: m), y) ∧ Rn B ϖ (k (out4 (mkIn t LF (fd.1 :: (fd.2 + c) :: m)) y)) p a := by
  have := call_inv (x := fd.1 :: (1 * fd.2 + c) :: m) h; rwa [one_mul] at this
theorem inp_inv {k p a} (h : Rn B ϖ (.op .inp k) p a) : ∃ u p', Rn B ϖ (k [u]) p' a := by
  match p with
  | [] => cases h
  | u :: p => exact ⟨u, p, h⟩
theorem inps_inv {k a} : ∀ n acc p, Rn B ϖ (inps n acc k) p a → ∃ w p', w.length = n ∧ Rn B ϖ (k (acc ++ w)) p' a
  | 0, _, p, h => ⟨[], p, rfl, by rwa [List.append_nil]⟩
  | n + 1, acc, p, h => have ⟨u, _, h⟩ := inp_inv h; have ⟨w, p, e, h⟩ := inps_inv n _ _ h; ⟨u :: w, p, by simp [e], by simpa using h⟩
inductive Cn (B : In × Out → Prop) (t : Nat → TowerField.K) : Nat → List In → D → D → Prop
  | nil {i d} : Cn B t i [] d d
  | cons {i z y s d} : z.ct = ctD (t i) → B (z, y) → Cn B t (i + 1) s (low y) d → Cn B t i (z :: s) z.cv d
theorem chain_inv {t k p a} : ∀ n i l cv, Rn B ϖ (chain t n i l cv k) p a → ∃ s d, Cn B t i s (dq cv) (dq d) ∧ s.length = n ∧ (cv.length = 2 → d.length = 2) ∧
    (∃ z, (halves s).flatMap D.l = fl (l.take (4 * n)) ++ z ∧ (4 * n ≤ l.length → z = [])) ∧ Rn B ϖ (k d) p a
  | 0, _, _, cv, h => ⟨[], cv, .nil, rfl, id, ⟨[], rfl, fun _ => rfl⟩, h⟩
  | n + 1, i, l, cv, h => by
    obtain ⟨y, m, h⟩ := call_inv h
    obtain ⟨s, d, c, e, g, ⟨z, u, v⟩, h⟩ := chain_inv n _ _ _ h
    rw [dq_out] at c
    have c := Cn.cons rfl m c
    refine ⟨_ :: s, d, c, by simp [e], fun _ => g rfl, ?_, h⟩
    simp only [halves, List.flatMap_cons, List.cons_append, List.nil_append] at u ⊢
    rw [u]
    match l with
    | a :: b :: c :: d :: l => exact ⟨z, rfl, fun x => v (by simp at x ⊢; omega)⟩
    | [] | [_] | [_, _] | [_, _, _] => exact ⟨_, by rw [List.take_of_length_le (i := 4 * (n + 1)) (by simp; try omega)]; rfl, fun x => by simp at x; try omega⟩
theorem Cn.inv {t i s d d'} (c : Cn B t i s d d') (n : 0 < s.length) : ∃ z y r, s = [z] ++ r ∧ z.cv = d ∧ z.ct = ctD (t i) ∧ B (z, y) ∧ Cn B t (i + 1) r (low y) d' := by
  cases c with
  | nil => cases n
  | cons => exact ⟨_, _, _, rfl, rfl, ‹_›, ‹_›, ‹_›⟩
theorem Cn.fl {t i s d d' hs z g} (c : Cn B t i s d d') (h : ∀ i, srt π (ctD (t i)) = .abs ∧ π.sqc (t i) = none) (f : Fl π B g d' hs z) : Fl π B g d (halves s ++ hs) z := by
  induction c with
  | nil => exact f
  | cons e m _ ih => exact .more (e ▸ (h _).1) (fun x => x (e ▸ (h _).2)) m (ih f)
theorem Cn.ch {t i s d d' o s0} (c : Cn B t i s d d') (h : ∀ j, i ≤ j → j < i + s.length → srt π (ctD (t j)) = o.elim (.col false) .dig) (f : Ch π B o s0 d) : Ch π B o (s0 ++ s) d' := by
  induction c generalizing s0 with
  | nil => rwa [List.append_nil]
  | cons e m _ ih =>
    have := e ▸ h _ le_rfl (by simp)
    rw [List.append_cons]
    refine ih (fun j a b => h j (by omega) (by simp; omega)) ?_
    cases o; exacts [.col f this m, .dig f this m]
theorem sqz_inv {t fd st k p a} {key : Nat → D} : ∀ (l : List Q) j acc, j + l.length ≤ n0 → (∀ q ∈ l.zipIdx j, d2 fd.1 (fd.2 + q.1) = key q.2) → st.length = 2 → Rn B ϖ (squeeze t fd st l acc k) p a →
    ∃ w, Rn B ϖ (k (acc ++ w)) p a ∧ w.length = 4 * l.length ∧ ∀ c : Fin n0 → Out, (∀ (j : Fin n0) y, B (⟨key j, ctD t, dq st, ⟨0, 0, 0, 0⟩⟩, y) → c j = outp (key j) y) → (List.range' j l.length).flatMap (sqz c) = w
  | [], _, _, _, _, _, h => ⟨[], by rwa [List.append_nil], rfl, fun _ _ => rfl⟩
  | q :: l, j, acc, n, e, s, h => by
    obtain ⟨y, m, h⟩ := keyed_inv h
    simp only [List.zipIdx_cons, List.forall_mem_cons, List.length_cons] at e n
    obtain ⟨w, h, v, u⟩ := sqz_inv l (j + 1) _ (by omega) e.2 s h
    have z : mkIn t LF (fd.1 :: (fd.2 + q) :: st) = ⟨key j, ctD t, dq st, ⟨0, 0, 0, 0⟩⟩ := by
      match st, s with | [_, _], _ => rw [← e.1, ← show d2 0 0 = ⟨0, 0, 0, 0⟩ by decide]; rfl
    rw [z] at m h
    refine ⟨_, List.append_assoc .. ▸ h, congrArg (· + 4) v, fun c x => ?_⟩
    rw [List.length_cons, List.range'_succ, List.flatMap_cons, u c x, sqz, dif_pos (by omega), x ⟨j, by omega⟩ y m, out4_eq]
theorem climb_inv {t k a j i w K} (S : srt π (ctD t) = .node) : ∀ (l : List (Q × Q × Q)) cur p h, Ks K j (h + 1) l → i / 2 ^ h = pos j (l.map (·.1)) → Path π B K i w h (dq cur) → Rn B ϖ (climb t l cur k) p a →
    ∃ d p', i / 2 ^ (h + l.length) = j ∧ Path π B K i w (h + l.length) (dq d) ∧ Rn B ϖ (k d) p' a
  | [], cur, p, h, _, e, q, r => ⟨cur, p, e, q, r⟩
  | s :: l, cur, p, h, z, e, q, r => by
    match p with
    | [] | [_] => cases r
    | u :: v :: p =>
      obtain ⟨y, m, r⟩ := call_inv (k := fun o => climb t l (o.take 2) k) r
      rw [List.map_cons, pos] at e
      rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]
      have e' : i / 2 ^ (h + 1) = pos j (l.map (·.1)) := by rw [pow_succ, ← Nat.div_div_eq_div_mul, e]; split <;> omega
      refine climb_inv S l _ p (h + 1) z.2 e' ?_ r
      rw [dq_out]; refine .node ?_ S (e' ▸ z.1) m
      rw [Nat.testBit_eq_decide_div_mod_eq, e]; by_cases b : s.1 = 0
      · rw [if_pos b, if_pos b, if_neg (by simp)]; exact q
      · rw [if_neg b, if_neg b, if_pos (by simp)]; exact q
/-- what a query leaves: the column u at its position, under the node d -/
def Got (π : BlakeCipher.Par) (B : In × Out → Prop) (K : Nat → Nat → D → Prop) (nb : Nat) (q : Qy Q) (x : List Q × List Q) : Prop := let i := pos q.j (q.st.map (·.1)); i / 2 ^ q.st.length = q.j ∧ ∃ u, Path π B K i u q.st.length (dq x.2) ∧ (toQ u).take nb = x.1 ∧ ¬ u.length ≠ 8 * ((nb + 3) / 4)
theorem cols_inv {r nb k a K} (S : Std π r) (n : 0 < nb ∧ nb ≤ 1024) : ∀ l acc es p, (∀ q ∈ l, Ks K q.j 0 ((0, q.k0, q.k1) :: q.st)) → Rn B ϖ (cols r nb l acc es k) p a →
    ∃ L p', List.Forall₂ (Got π B K nb) l L ∧ (L.flatMap (·.1)).length = nb * l.length ∧ Rn B ϖ (k (acc ++ L.flatMap (·.1)) (es ++ L.map (·.2))) p' a
  | [], _, _, p, _, h => ⟨[], p, .nil, rfl, by simpa [cols] using h⟩
  | q :: l, acc, es, p, t, h => by
    obtain ⟨w, p, e, h⟩ := inps_inv _ _ _ h
    obtain ⟨s, d, c, e', -, ⟨z, u, v⟩, h⟩ := chain_inv _ _ _ _ h
    rw [List.nil_append] at u h; rw [List.take_of_length_le (by omega)] at u
    have : Ch π B none s (dq d) ∧ Hd (K 0 (pos q.j (q.st.map (·.1)))) s := by
      obtain ⟨z, y, r, rfl, g, e, m, c⟩ := c.inv (by omega)
      exact ⟨c.ch (o := none) (fun j a b => (S.c j (by simp at e'; omega)).trans (by rw [decide_eq_false (by omega)]; rfl)) (.col0 (e ▸ S.c 0 (by omega)) m), fun _ x => by cases x; exact g ▸ (t q (.head _)).1⟩
    obtain ⟨d, p, x, y, h⟩ := climb_inv (j := q.j) S.n _ _ _ 0 (t q (.head _)).2 (Nat.div_one _) (.col this.1 u.symm this.2) h
    obtain ⟨L, p, f, g, h⟩ := cols_inv S n l _ _ _ (fun q m => t q (.tail _ m)) h
    rw [Nat.zero_add] at x y
    exact ⟨(w, d) :: L, p, .cons ⟨x, _, y, by rw [toQ_fl, ← e, List.take_left], by rw [← u, wlen, e']; simp⟩ f, by rw [List.flatMap_cons, List.length_append, g, e, List.length_cons]; ring, by simpa using h⟩
def Up (π : BlakeCipher.Par) (B : In × Out → Prop) (K : Nat → D → Prop) (hi lo : List (List Q)) : Prop := ∀ j < hi.length, ∃ z y, K j z.cv ∧ srt π z.ct = .node ∧ B (z, y) ∧ z.m0 = dq (lo.getD (2 * j) []) ∧ z.m1 = dq (lo.getD (2 * j + 1) []) ∧ low y = dq (hi.getD j [])
theorem layer_inv {t fd k p a} (S : srt π (ctD t) = .node) : ∀ l v acc, Rn B ϖ (layer t fd l v acc k) p a → ∃ u, u.length = l.length ∧ Up π B (fun j d => d = d2 fd.1 (fd.2 + l.getD j 0)) u v ∧ Rn B ϖ (k (acc ++ u)) p a
  | [], _, _, h => ⟨[], rfl, nofun, by rwa [List.append_nil]⟩
  | q :: l, v, acc, h => by
    obtain ⟨y, m, h⟩ := keyed_inv h
    obtain ⟨u, e, g, h⟩ := layer_inv S l _ _ h
    rw [List.append_assoc, List.singleton_append] at h
    refine ⟨_ :: u, by simp [e], fun j x => ?_, h⟩
    cases j with
    | zero => exact ⟨_, y, rfl, S, m, rfl, rfl, (dq_out ..).symm⟩
    | succ j => simpa only [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_cons_succ, show 2 * (j + 1) = 2 + 2 * j by omega, Nat.add_assoc] using g j (by simpa using x)
theorem Up.imp {K K' hi lo} (u : Up π B K hi lo) (h : ∀ j < hi.length, ∀ d, K j d → K' j d) : Up π B K' hi lo := fun j l => have ⟨z, y, a, b⟩ := u j l; ⟨z, y, h j l _ a, b⟩
theorem top_inv {t fd k p a} {K : Nat → Nat → D → Prop} (S : srt π (ctD t) = .node) : ∀ l ls, (∀ x ∈ List.zipIdx l ls.length, ∀ y ∈ x.1.zipIdx, K x.2 y.2 (d2 fd.1 (fd.2 + y.1))) →
    (∀ z, z + 1 < ls.length → Up π B (K (ls.length - 1 - z)) (ls.getD z []) (ls.getD (z + 1) [])) → Rn B ϖ (top t fd l ls k) p a →
    ∃ r, (∀ z, z + 1 < r.length → Up π B (K (r.length - 1 - z)) (r.getD z []) (r.getD (z + 1) [])) ∧ r.map (·.length) = l.reverse.map (·.length) ++ ls.map (·.length) ∧ Rn B ϖ (k r) p a
  | [], ls, _, c, h => ⟨ls, c, rfl, h⟩
  | q :: l, ls, t, c, h => by
    obtain ⟨u, e, g, h⟩ := layer_inv S _ _ _ h
    have g := g.imp (K' := K ls.length) fun j b d x => x ▸ t _ (.head _) (_, j) (List.mem_zipIdx_iff_getElem?.2 (by simp [e ▸ b]))
    obtain ⟨r, x, y, h⟩ := top_inv S l (u :: ls) (fun x m => t x (.tail _ m)) (fun z b => by
      cases z with
      | zero => cases ls; exact g; exact g
      | succ z => exact (show ls.length - 1 - z = (u :: ls).length - 1 - (z + 1) by simp; omega) ▸ c z (by simpa using b)) h
    exact ⟨r, x, by simp [y, e], h⟩
theorem ascend {r : List (List (List Q))} {i w c0 H} {K : Nat → Nat → D → Prop} (u : ∀ z, z < c0 → Up π B (K (H - z)) (r.getD z []) (r.getD (z + 1) []) ∧ (r.getD z []).length = 2 ^ z) :
    ∀ z ≤ c0, ∀ h j, z + h = H → j < 2 ^ z → i / 2 ^ h = j → Path π B K i w h (dq ((r.getD z []).getD j [])) → Path π B K i w (z + h) (dq ((r.getD 0 []).getD 0 []))
  | 0, _, h, j, _, a, _, q => by obtain rfl : j = 0 := by omega
                                 rwa [Nat.zero_add]
  | z + 1, c, h, j, t, a, e, q => by
    obtain ⟨x, y, g, s, m, m0, m1, o⟩ := (u z c).1 (j / 2) (by rw [(u z c).2]; omega)
    have e' : i / 2 ^ (h + 1) = j / 2 := by rw [pow_succ, ← Nat.div_div_eq_div_mul, e]
    rw [Nat.add_assoc, Nat.add_comm 1]; rw [show H - z = h + 1 by omega, ← e'] at g
    refine ascend u z (by omega) (h + 1) (j / 2) (by omega) (by omega) e' (o ▸ .node ?_ s g m)
    rw [Nat.testBit_eq_decide_div_mod_eq, e, m0, m1]; by_cases b : j % 2 = 1
    · rwa [if_pos (by simpa using b), show 2 * (j / 2) + 1 = j by omega]
    · rwa [if_neg (by simpa using b), show 2 * (j / 2) = j by omega]
theorem enf_inv {x y k p a} (h : Rn B ϖ (.op (.enf [(cst 1, x)] y) k) p a) : x = y ∧ Rn B ϖ (k []) p a := by
  simp only [Rn, nat, arith, dotV, cst, id, one_mul, CharTwo.add_eq_zero] at h
  by_cases e : x = y
  · rw [if_pos e] at h; exact ⟨e, h⟩
  · rw [if_neg e] at h; cases h
theorem eq2_inv {x y k p a} (h : Rn B ϖ (eq2 x y k) p a) : dq x = dq y ∧ Rn B ϖ k p a :=
  have ⟨a, h⟩ := enf_inv h; have ⟨b, h⟩ := enf_inv h; ⟨congrArg₂ d2 a b, h⟩
variable {N : NF π n0} {f : N.X}
theorem reads_ex {r l nb rt g p a st pe rd off rts b} {k : List Q → Tree n0} (hr : rts[l]? = some rt) {qs L} (F : List.Forall₂ (Got π B (N.tk f l) nb) qs L)
    (o : ∀ q ∈ qs, ∀ i w, i / 2 ^ q.st.length = q.j → Path π B (N.tk f l) i w q.st.length (dq ((r.getD q.gi []).getD q.j [])) → Opn π B (N.tb f l) i rt w)
    (h : Rn B ϖ (ties r (qs.map fun q => (q.gi, q.j)) (L.map (·.2)) g) p a) :
    Rn B ϖ g p a ∧ ∀ acc, Ex B N f (k (acc ++ L.flatMap (·.1))) st pe rd off rts b → Ex B N f (reads l nb (qs.map fun q => pos q.j (q.st.map (·.1))) acc k) st pe rd off rts b := by
  induction F with
  | nil => exact ⟨h, fun acc x => by simpa [reads] using x⟩
  | @cons q x _ _ c _ ih =>
    obtain ⟨e, h⟩ := eq2_inv h
    obtain ⟨h, i⟩ := ih (fun q m => o q (.tail _ m)) h
    obtain ⟨c1, u, c2, c3⟩ := c
    exact ⟨h, fun acc y => .read hr (o q (.head _) _ _ c1 (e ▸ c2)) (by rw [if_neg c3.2]; exact i _ (by simpa [c3.1] using y))⟩
variable (N f) in
/-- the node's tags under fd are allowed by the format -/
def Tgd (fd : Q × Q) : Prop := (∀ l y i d, keyP fd l y i d → N.tk f l y i d) ∧ ∀ z, isKB π z → N.tg f (rdOf z) z
theorem body_ex {κ r a u} {kk : Nat → Nat → Q} {fd : Q × Q} (S : Std π r) (hk : ∀ rd j, π.key (N.kx f rd j) = d2 fd.1 (fd.2 + kk rd j)) (ht : Tgd N f fd) : ∀ (p : List HI) e (s : Tr Q) tp rd off sn S0 G,
    Tag.TE ϖ.VT fd s.S.length p e (s.pe.getLastD 0) G rd →
    okH (N.ro f) (N.tbl f) kk n0 r p s.pe.length rd off s.roots.length sn = true → s.rank = r ∧ s.fd = fd → s.D.length = 2 → Opn π B (.inr r, N.tk f 1) 0 (dq s.D) u → (toQ u).take s.S.length = s.S → (sn = true → S0 = s.S) →
    Rn B ϖ (interp κ p e s) tp a → ∃ b s' tp', Ex B N f (iop ϖ.VT ϖ.tv s.S.length p e s.roots.length S0) (dq s.st) (fl s.pe) rd off (s.roots.map dq) (s.S, b) ∧
      Rn B ϖ (interp κ (after p) (s.out ++ Tr.st s') s') tp' a := by
  intro p; induction p with
  | nil => intro e s tp rd off sn S0 G _ o; cases o
  | cons i p ih =>
    intro e s tp rd off sn S0 G tg o hr hd ho hu hs h
    have t0 := tg _ (Tag.rg_self e)
    have dl : ∀ {d : List Q}, d.length = 2 → fl d = (dq d).l := fun {d} x => by match d, x with | [_, _], _ => rfl
    cases i <;> simp only [okH, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, List.all_eq_true] at o <;> rw [interp] at h <;> rw [iop]
    · next i =>
      have : ∃ x, arith ⟨ϖ.VT, ϖ.tv, fun _ => 0⟩ (i.map (e.getD · 0)) = some x ∧ Rn B ϖ (interp κ p (e ++ x) s) tp a := by
        cases i <;> first | cases o.1 | skip
        all_goals simp only [Rn, Ins.map, nat, arith, cst, id] at h ⊢
        all_goals first | exact ⟨_, rfl, h⟩ | (split_ifs at h ⊢ <;> first | exact ⟨_, rfl, h⟩ | cases h)
      obtain ⟨x, y, h⟩ := this
      rw [y]; exact ih _ s _ _ _ _ _ G (tg.ar y) o.2 hr hd ho hu hs h
    · exact ⟨_, s, tp, by rw [hs o]; exact .ret, h⟩
    · obtain ⟨x, tp, h⟩ := inp_inv h
      obtain ⟨b, s', tp, y, h⟩ := ih _ { s with pe := s.pe ++ [x] } _ _ _ _ _ G (fun ρ c => by obtain ⟨c1, c2, c3⟩ := Tag.rg_app c; rw [c2, List.getLastD_concat, show x = ρ e.size from (c3 Nat.one_pos).symm]; exact tg ρ c1) (by simpa using o) hr hd ho hu hs h
      exact ⟨b, s', tp, .send (fl [x]) rfl (by rw [← fl_append, ← List.append_nil (fl [x]), toQ_fl]; exact y), h⟩
    · obtain ⟨x, tp, l, h⟩ := inps_inv _ _ _ h
      obtain ⟨b, s', tp, y, h⟩ := ih _ { s with pe := s.pe ++ x, roots := s.roots ++ [x] } _ _ _ _ _ G (fun ρ c => tg ρ c _) (by simpa [l] using o.2) hr hd ho hu hs h
      exact ⟨b, s', tp, .commit (dq x) (s.pe.length / 2) (by rw [fl_len]; omega) (by simpa [fl_append, dl l] using y), h⟩
    · next l =>
      obtain ⟨b, s', tp, y, h⟩ := ih _ { s with pe := s.pe ++ l.map cst } _ _ _ _ _ G (fun ρ c => by
        have := tg ρ c; rwa [Tag.Tags, show l.getLastD (s.pe.getLastD 0) = List.getLastD (s.pe ++ l.map id) (0 : Q) by cases l using List.reverseRecOn <;> simp] at this) (by simpa using o) hr hd ho hu hs h
      exact ⟨b, s', tp, .send (fl (l.map cst)) (by simp [fl_len]) (fl_append .. ▸ y), h⟩
    · obtain ⟨b, s', tp, y, h⟩ := ih _ { s with pe := s.pe ++ s.D, roots := s.roots ++ [s.D] } _ _ _ _ s.S G (fun ρ c => (Tag.rg_app c).2.1 ▸ tg ρ (Tag.rg_app c).1 _) (by simpa [hd] using o.2) hr hd ho hu (fun _ => rfl) h
      exact ⟨b, s', tp, .commit (dq s.D) (s.pe.length / 2) (by rw [fl_len]; omega) (.read (r := dq s.D) (by simp) (by rw [NF.tb, o.1.2]; exact ho) (by rw [if_neg (by have := congrArg List.length hu; simp at this; omega)]; simpa [fl_append, dl hd, hu] using y)), h⟩
    · next keys =>
      obtain ⟨⟨o1, o2, rfl, o4, o5⟩, o⟩ := o
      obtain _ | ⟨g, G⟩ := G; exact t0.elim
      obtain ⟨zs, d, c, -, -, ⟨z, x, v⟩, h⟩ := chain_inv _ _ _ _ h
      obtain ⟨y, m, h⟩ := call_inv h
      obtain ⟨w, h, wl, q⟩ := sqz_inv (n0 := n0) (key := fun j => d2 fd.1 (fd.2 + kk rd j)) keys 0 _ (by omega) (fun q m => by rw [hr.2, o5 q m]) rfl h
      obtain ⟨b, s', tp, t, h⟩ := ih _ { s with first := false, st := _, pe := [] } _ _ _ _ _ G (fun ρ c => by rw [(Tag.rg_app c).2.1, List.length_append, wl]; exact (tg ρ (Tag.rg_app c).1).2.2 _) o hr hd ho hu hs h
      rw [hr.1] at c m q t
      have fz : ∀ t (l : List Q), l.getD 5 0 = s.pe.getLastD 0 → Fl π B (N.tg f rd) (dq l) [(mkIn (ctr r 2 (Bool.toNat t)) LF l).m0, (mkIn (ctr r 2 (Bool.toNat t)) LF l).m1] (mkIn (ctr r 2 (Bool.toNat t)) LF l) :=
        fun t l x => have k : isKB π (mkIn (ctr r 2 (Bool.toNat t)) LF l) := fun x => nomatch (S.b t).2.symm.trans x
          .last (z := mkIn (ctr r 2 (Bool.toNat t)) LF l) (S.b t).1 k (by rw [← Tag.tag_rd (fun i c => by have := c.2; split_ifs at this <;> omega) t0.2.1.1 t0.1, ← x]; exact ht.2 _ k)
      refine ⟨b, s', tp, .coin (pad := []) (c.fl (fun i => S.a _) (fz _ (d.getD 0 (cst 0) :: d.getD 1 (cst 0) :: s.pe.drop (4 * (s.pe.length / 4 - 1))) (by
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]; simp only [List.getD_cons_succ]; rw [List.getD_eq_getElem?_getD, List.getElem?_drop]; congr 2; omega))) ?_ m fun c g => ?_, h⟩
      · rw [List.flatMap_append, x, v (by omega), List.append_nil, List.append_nil]
        conv_rhs => rw [← List.take_append_drop (4 * (s.pe.length / 4 - 1)) s.pe, fl_append]
        have : (s.pe.drop (4 * (s.pe.length / 4 - 1))).length = 4 := by simp; omega
        generalize s.pe.drop _ = l at this
        match l, this with | [_, _, _, _], _ => rfl
      · rw [dq_out] at q t
        rw [q c.2 fun j y m => hk rd j ▸ g.2 j _ y (S.b _).2 (hk rd j ▸ m), g.1]
        rw [out4_eq] at t; exact t
    · next l nb qs tk =>
      obtain ⟨⟨o1, o2, o3, o4, o5⟩, o⟩ := o
      rw [hr.1] at h
      obtain ⟨t1, ⟨h0, t2, t3⟩, -⟩ := t0; rw [Tag.rg_self] at t2; rw [hr.2] at h
      obtain ⟨L, tp, F, wl, h⟩ := cols_inv (K := N.tk f l) S ⟨o2, o3⟩ _ _ _ _ (List.forall_mem_map.2 fun q m => ks_of (ht.1 l) t1 (o5 q m).2.1 _ _ (t2 q m).1 (List.forall_mem_cons.2 ⟨.inl rfl, (t2 q m).2.2.2⟩) (Nat.succ_le_succ (t2 q m).2.2.1)) h
      obtain ⟨ls, up, ln, h⟩ := top_inv (K := fun x j d => d = d2 fd.1 (fd.2 + Tag.ky (l - 1 + 256 * (h0 + x)) j)) S.n _ _ (fun x m y u => by
        obtain ⟨x, m', rfl⟩ := List.mem_map.1 (List.zipIdx_succ ▸ m); rw [t3 x m' y u, Nat.add_right_comm]; rfl) (fun z c => by simp at c) h
      obtain ⟨rt, h⟩ := eq2_inv h
      have l1 : ls.length = tk.length + 1 := by simpa using congrArg List.length ln
      have l2 : ∀ z < tk.length, (ls.getD z []).length = 2 ^ z := fun z c => by
        have := congrArg (·[z]?) ln
        simp only [o4, List.getElem?_map, List.getElem?_append_left (show z < ((List.range tk.length).map (2 ^ ·)).length by simpa using c), List.getElem?_range c] at this
        rw [List.getD_eq_getElem?_getD]; cases q : ls[z]? <;> simp_all
      have R := fun b => reads_ex (ϖ := ϖ) (N := N) (f := f) (r := ls) (l := l) (rt := dq (s.roots.getD l [])) (st := dq s.st) (pe := fl s.pe) (rd := rd) (off := off) (rts := s.roots.map dq) (b := (s.S, b))
        (k := fun w => iop ϖ.VT ϖ.tv s.S.length p (e ++ w) s.roots.length S0) (by simp [o1]) F (fun q m i w a c => by
          obtain ⟨q, m', rfl⟩ := List.mem_map.1 m
          obtain ⟨a1, a2, a3, a4⟩ := o5 q m'
          obtain ⟨-, a5, a6, -⟩ := t2 q m'
          have := ascend (fun z c => ⟨(up z (by omega)).imp fun j u d v => ht.1 _ _ _ _ ⟨t1, by omega, (l2 z c ▸ u).trans_le (Nat.pow_le_pow_right (by omega) (by omega)), by rw [v]; congr 5; omega⟩, l2 z c⟩) q.gi a1 _ q.j a5 a2 a c
          rw [NF.tb, a4, Opn, rt, Nat.sub_add_cancel a3]; simpa [Qy.map] using this) (by simpa only [List.map_map, Function.comp_def, List.nil_append, Qy.map] using h)
      obtain ⟨b, s', tp, t, h⟩ := ih _ s _ _ _ _ _ G (fun ρ c => by rw [(Tag.rg_app c).2.1, wl, List.length_map]; exact (tg ρ (Tag.rg_app c).1).2.2) o hr hd ho hu hs (R []).1
      exact ⟨b, s', tp, by simpa only [List.map_map, Function.comp_def, Qy.map, cst, id] using (R b).2 [] t, h⟩
#print axioms body_ex
end TowerProofs.SlotProgramsModel
