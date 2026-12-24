import SignerRow.RecordRows
import SignerRow.RunnableTables
/-! Ver, the native verifier, as a program on a function f: if it accepts and its calls are in D, then D holds an accepted line of the native format. -/
open Finset Polynomial
namespace TowerProofs.SlotPrograms
variable {K Msg Cell : Type} [Field K] (F : Fr K Msg Cell) (c : Co K)
def sqS (z : ℕ → K) (x : K) : ℕ → K × K
  | 0 => (x, 0)
  | n + 1 => let p := sqS z x n; (p.1 * p.1, p.2 + z n * p.1)
theorem sqS_eq (z : ℕ → K) (x) : ∀ n, sqS z x n = (x ^ 2 ^ n, ∑ k ∈ range n, z k * x ^ 2 ^ k)
  | 0 => by simp [sqS]
  | n + 1 => by rw [sqS, sqS_eq z x n, sum_range_succ, pow_succ 2, pow_mul, sq]
theorem mu_eq (P : Prog) {r : List K} (l : r.length = 7) (e g j) : mle r (P.lamK e g j) = ∑ a ∈ range 512, e a * ((P.row a).map fun t => if t.1 / 2 = j then ∑ i ∈ range 64, eqT r (t.1 % 2 * 64 + i) * P.kern g t.2 i else 0).sum := by
  simp only [mle_eq, ip, l, Prog.lamK, mul_sum]; rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
  simp only [mul_left_comm _ (e a), ← mul_sum]; congr 1
  induction P.row a with
  | nil => simp
  | cons t u ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib, ih]; congr 1
    rw [show 2 ^ 7 = 64 + 64 from rfl, sum_range_add, ← sum_add_distrib, ite_sum_zero]
    refine sum_congr rfl fun i m => ?_
    have := mem_range.1 m
    rw [show i / 64 = 0 by omega, show (64 + i) / 64 = 1 by omega, show (64 + i) % 64 = i by omega, Nat.mod_eq_of_lt this]
    obtain h | h := Nat.mod_two_eq_zero_or_one t.1 <;> rw [h] <;> split_ifs <;> first | omega | simp
def Fr.six [DecidableEq K] (S : K) (n Y : ℕ → K) : Bool := let e := m1% 512 eqT c.rho; let g := m2% 3 64 F.gW c.s c.th; let q := m1% 128 eqT c.r; let rw := m1% 512 F.P.row
  let κ := m2% 32 2 fun k h => ∑ i ∈ range 64, q (h * 64 + i) * F.P.kern g k i; let z := m1% 128 fun k => cs c.sg k (ck F.τ c.r k); let y := F.y c
  let A := fun j => (if j < F.P.NW / 2 then (sqS z (∑ a ∈ range 512, e a * ((rw a).map fun t => if t.1 / 2 = j then κ t.2 (t.1 % 2) else 0).sum) 128).2 else 0) + y.getD (F.NS - 1 - j) 0
  (F.out c S n).2.2 = TowerProofs.dot (F.H + F.m) (fun x => if F.H ≤ x then c.be * ∑ i ∈ range F.w, eqT c.u i * A (i * F.m + (x - F.H)) + F.e c (x - F.H) else 0) Y
theorem Fr.six_ok [DecidableEq K] {S n Y} (l : c.r.length = 7) (h : F.six c S n Y = true) : (F.out c S n).2.2 = TowerProofs.dot (F.H + F.m) (F.out c S n).2.1 Y := by
  simp only [six, rd_tab, rd2_tab, sqS_eq, ← mu_eq _ l, decide_eq_true_eq] at h; exact h
theorem Fr.six_ch [DecidableEq K] (ch : _ → Cell → _) (cta ta q n Y) : F.six c (F.SOf ta q) n Y = { F with ch, cta }.six c ({ F with ch, cta }.SOf ta q) n Y := rfl
end TowerProofs.SlotPrograms
namespace CompiledCircuits.BlakeRowVerifier
open TowerField Leaf TowerProofs TowerProofs.SqueezeOracle TowerProofs.SlotPrograms LedgerRules.ChainCircuits
attribute [local irreducible] TowerProofs.SqueezeOracle.fK fD instFintypeQ
attribute [-instance] TowerProofs.BlakeCipher.finK
instance {z t} : Decidable (Is z t) := inferInstanceAs (Decidable (_ ∧ _))
instance {g y} : Decidable (gr g y) := inferInstanceAs (Decidable (_ = _))
variable (f : TowerProofs.SqueezeOracle.In → TowerProofs.SqueezeOracle.Out) (c : Par)
def ents (l : List TowerProofs.SqueezeOracle.In) : List Ent := l.map fun z => (z, SQ.cell f z)
def txB (N : Ln) : List TowerProofs.SqueezeOracle.In → TowerProofs.SqueezeOracle.In → Bool
  | [], z => Is z (N.sc 0) ∧ z.2.1 = N.fd
  | e :: L, z => txB N L e && (Is z (N.sc (L.length + 1)) ∧ TowerProofs.SqueezeOracle.part z (N.sc L.length) = (f e).1)
def paB : List (ℕ × Bool) → List TowerProofs.SqueezeOracle.In → Option (List K × Dg)
  | [t], [z] => if Is z t.1 then some (z.2.1.l ++ w8 z, (f z).1) else none
  | t :: a :: r, z :: l => (paB (a :: r) l).bind fun w => if Is z t.1 ∧ a.1 ≠ t.1 ∧ w.2 = TowerProofs.SqueezeOracle.part z a.1 then some (if t.2 then w.1 ++ w8 z else w.1, (f z).1) else none
  | _, _ => none
def opB (N : Ln) (r : List TowerProofs.SqueezeOracle.In) (i : ℕ) (l : List TowerProofs.SqueezeOracle.In) : Option (List K) := r[N.top i]?.bind fun z => (N.rt i).head?.bind fun a => (paB f (N.rt i) l).bind fun w => if a.1 ≠ cl z ∧ w.2 = TowerProofs.SqueezeOracle.part z a.1 then some w.1 else none
def unf : List (List K ⊕ Cell) → Option (List (List K × Cell))
  | [] => some []
  | .inl m :: .inr y :: l => (unf l).map ((m, y) :: ·)
  | _ => none
def F1 (x : List K) : Fr Q (List K) Cell := eR.F3 c (x.getD · 0) eR.dK (fun _ _ => none) fun _ => none
def rnd (l : List (List K × Cell)) : List (Rv Q) := l.map fun y => (m1% (y.1.length / 2) eR.dK y.1, eR.el y.2 2)
def taN (x : List K) (l : List (List K × Cell)) := (F1 c x).ta fun i => eR.el (l.getD 0 default).2 (4 + if i.1 < 6 then i.1 else i.1 + 1)
/-- values of the basis at point n -/
def xsN (n : ℕ) : Array Q := let h := m1% 7 fun b => TowerProofs.om eR.cb (n / 2 ^ b); tab 128 fun j => ∏ b ∈ range 7, if j.testBit b then h b else 1
def evN (X : Array Q) (k : ℕ) (y : ℕ → Q) : Q := ∑ j ∈ range k, y j * X.getD j 0
def zN (y : Cell) (i j : ℕ) : Q := eR.el y (4 + 2 * j) * eR.el y (4 + (2 * j + 1)) ^ i
/-- Fr.six and both equations of each column u j -/
def ariN (x : List K) (y0 : Cell) (l : List (List K × Cell)) (w : Fin c.s.t → ℕ) (u : Fin c.s.t → List K) : Bool := let F := F1 c x; let q := rnd l; let o := F.coOf (taN c x l) q; let Y := (q.getD (32 + c.s.LR) (0, 0)).1
  let z := m2% 8 8 zN y0; let a := m1% 8 F.co o
  @Fr.six _ _ _ fQ F o _ (@Fr.SOf _ _ _ fQ F (taN c x l) q) (q.getD (31 + c.s.LR) (0, 0)).1 Y && (List.finRange _).all fun j => let X := xsN (w j); let v := m1% 8 fun i => eR.k ((u j).getD (4 + 2 * i) 0, (u j).getD (5 + 2 * i) 0)
    (((List.range 4).all fun i => (u j).getD i 0 == x.getD i 0) && decide (evN X (c.s.K0 + c.s.r) (q.getD 0 (0, 0)).1 = v (c.s.w + 2) + ∑ i : Fin (c.s.w + 2), evN X (c.s.r + 1) (z i) * v i)) && decide (evN X c.s.K0 Y = ∑ i : Fin (c.s.w + 2), a i * v i)
def gbN (j : ℕ) : ℕ := if j = 0 then c.s.x + 3 else if j = 32 + c.s.LR then c.s.gq else c.s.x + if 24 ≤ j ∧ j < 31 then 0 else if j = 31 + c.s.LR then 2 else 1
/-- THE TEST on the calls of the line (newest first) and of the columns (top down) -/
def chk (x : List K) : List TowerProofs.SqueezeOracle.In × List (List TowerProofs.SqueezeOracle.In) → Bool
  | (u :: L, cs) => let N := c.ln c.G; let r := N.rs (u :: L); (txB f N L u && Ln.stm r = x) && match N.past (ents f (u :: L)) with
    | .inr y0 :: p => (unf p).any fun l => let w := fun j : Fin c.s.t => (plc c (l.getD (32 + c.s.LR) default).2 j).1 + 2 ^ c.s.d * j; let o := m1% c.s.t fun j => opB f N r (if h : j < c.s.t then w ⟨j, h⟩ else 0) (cs.getD j [])
      (l.length = 33 + c.s.LR ∧ (∀ y ∈ l.zipIdx, gr (gbN c y.2) y.1.2) ∧ ∀ j < c.s.t, (o j).isSome) && ariN c x y0 l w fun j => (o j).getD []
    | _ => false
  | _ => false
variable {f c} {D : Finset Ent}
theorem txB_ok {N} : ∀ L z, txB f N L z = true → (∀ z ∈ L, (z, SQ.cell f z) ∈ D) → N.Tx (· ∈ D) (ents f L) z
  | [], _, h, _ => have h := of_decide_eq_true h; .start h.1 h.2
  | e :: L, _, h, m => have h := Bool.and_eq_true_iff.1 h; have k := of_decide_eq_true h.2; have l : (ents f L).length = L.length := List.length_map _
    .more (txB_ok L e h.1 fun z u => m z (.tail _ u)) (m e (.head _)) (l ▸ k.1) (l ▸ k.2)
theorem paB_ok : ∀ r l w, paB f r l = some w → (∀ z ∈ l, (z, SQ.cell f z) ∈ D) → Pa (· ∈ D) r w.1 w.2
  | [t], [z], _, h, m => by rw [paB, Option.ite_none_right_eq_some] at h; cases h.2; exact .first h.1 (m z (.head _))
  | t :: a :: r, z :: l, _, h, m => by
    simp only [paB, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at h; obtain ⟨w, e, k, ⟨⟩⟩ := h
    exact .next k.1 k.2.1 (m z (.head _)) (k.2.2 ▸ paB_ok _ l w e fun z u => m z (.tail _ u))
  | [], _, _, h, _ | [_], [], _, h, _ | [_], _ :: _ :: _, _, h, _ | _ :: _ :: _, [], _, h, _ => nomatch h
theorem opB_ok {N r i l s} (h : opB f N r i l = some s) (m : ∀ z ∈ l, (z, SQ.cell f z) ∈ D) : N.Opn (· ∈ D) r i s := by
  simp only [opB, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at h; obtain ⟨z, a, b, d, w, e, k, ⟨⟩⟩ := h
  exact ⟨z, a, b, d, k.1, k.2 ▸ paB_ok _ _ _ e m⟩
theorem unf_ok : ∀ p l, unf p = some l → p = l.flatMap fun x => [.inl x.1, .inr x.2]
  | [], _, h => by cases h; rfl
  | .inl m :: .inr y :: p, _, h => by obtain ⟨l, e, rfl⟩ := Option.map_eq_some_iff.1 h; exact congrArg (_ :: _ :: ·) (unf_ok p l e)
  | [.inl _], _, h | .inl _ :: .inl _ :: _, _, h | .inr _ :: _, _, h => nomatch h
theorem evN_eq {n k} (l : n < 2 ^ 32) (u : k ≤ 128) (y) : evN (xsN n) k y = (cmb XP k y).eval (TowerProofs.om eQ.cb n) := by
  rw [cmb, eval_finsetSum]; refine sum_congr rfl fun j m => ?_
  have := (mem_range.1 m).trans_le u
  rw [eval_mul, eval_C, XP_om eQ.cantor 7 j this n l]; simp [xsN, rd_tab, eR_eq]; simp [tab, this]
attribute [local irreducible] Fr.six Fr.SOf evN in
/-- ACCEPTED ON CALLS IN D => a line of the native format whose head is x -/
theorem chk_ok {net chw m x a} (o : c.ok = true) (h : chk f c x a = true) (k : ∀ z ∈ a.1 ++ a.2.flatten, (z, SQ.cell f z) ∈ D) :
    ∃ e y, let R := fmB c net chw m ((c.G, c.JK), c.G); R.Acc D e y ∧ Ln.stm (R.rs e y) = x := by
  obtain ⟨_ | ⟨u, L⟩, cs⟩ := a; cases h
  have b := (Par.el o).1.2; obtain ⟨k1, k2⟩ := List.forall_mem_append.1 k
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h; obtain ⟨⟨t, s⟩, h⟩ := h
  split at h; swap; cases h
  rename_i y0 p e; replace h := (Option.any_eq_true ..).1 h; obtain ⟨l, v, h⟩ := h; obtain rfl := unf_ok _ _ v
  simp only [ariN, rnd, rd_tab, rd2_tab, Bool.and_eq_true, decide_eq_true_eq, Fin.is_lt, dif_pos, taN, F1, eR_eq, List.all_eq_true, List.mem_finRange, forall_const, List.mem_range, beq_iff_eq] at h; rw [fQ_eq] at h
  obtain ⟨⟨n, g, d⟩, six, col⟩ := h
  replace g := fun j y (h : l[j]? = some y) => g (y, j) (List.mem_zipIdx_iff_getElem?.2 h)
  have q : ∀ j < l.length, l[j]? = some (l.getD j default) := fun j u => by rw [List.getD_eq_getElem _ _ u, List.getElem?_eq_getElem]
  have r : (ents f L).map (·.1) = L := by simp [ents, Function.comp_def]
  have lt : ∀ j : Fin c.s.t, ∀ w : Fin (2 ^ c.s.d), w.1 + 2 ^ c.s.d * j.1 < 2 ^ 32 := fun j w => (finProdFinEquiv (j, w)).2.trans_le ((Nat.mul_le_mul (show c.s.t ≤ 32 by omega) (Nat.pow_le_pow_right two_pos (show c.s.d ≤ 8 by omega))).trans (by norm_num))
  have := Row.run_VN (R := eQ.row c c.G x) (O := (c.ln c.G).Opn (· ∈ D) ((c.ln c.G).rs (u :: L))) (c := y0) rfl n ((congrArg (Option.bind · _) (q 0 (by omega))).trans (if_pos (g _ _ (q 0 (by omega)))))
    ((congrArg (Option.bind · _) (q (32 + c.s.LR) (by omega))).trans (if_pos (by have := g _ _ (q (32 + c.s.LR) (by omega)); rwa [gbN, if_neg (by omega), if_pos rfl] at this)))
    (fun j y u (v : j < 32 + c.s.LR) w => if_pos (by have := g _ _ w; rw [gbN, if_neg (by omega), if_neg (by omega)] at this; erw [Row.gb, if_congr (show 24 ≤ j ∧ j < 31 ∨ 39 + c.s.LR ≤ j ∧ j < 46 + c.s.LR ↔ 24 ≤ j ∧ j < 31 by omega) rfl rfl]; exact this))
    (fun j : Fin c.s.t => opB_ok (l := cs.getD j []) (by have := d j j.2; rw [dif_pos j.2] at this; exact (Option.some_get this).symm.trans (congrArg _ (Option.get_eq_getD (fallback := []) ..))) fun z m => k2 z (by
      rw [List.getD_eq_getElem?_getD] at m; cases w : cs[j.1]? <;> rw [w] at m; cases m; exact List.mem_flatten.2 ⟨_, List.mem_of_getElem? w, m⟩))
    ⟨Fr.six_ok _ _ (by simp [Fr.coOf]; omega) ((Fr.six_ch ..).trans six), fun j => by
      have := col j; simp only [evN_eq (lt j _) (show c.s.K0 + c.s.r ≤ 128 by omega), evN_eq (lt j _) (show c.s.K0 ≤ 128 by omega), evN_eq (lt j _) (show c.s.r + 1 ≤ 128 by omega)] at this
      refine ⟨⟨this.1.1, this.1.2.trans (congrArg _ (sum_congr rfl fun i _ => congrArg (· * _) ?_))⟩, this.2⟩
      rw [cmb, eval_finsetSum, sum_range]; simp only [eval_mul, eval_C, zN, eR_eq]; rfl⟩
  obtain ⟨z, this⟩ : ∃ z, Run _ ((fmB c net chw m ((c.G, c.JK), c.G)).V x) _ z := ⟨_, (congrArg (Run _ · _ _) (if_neg (lt_irrefl _))).mpr (e ▸ this)⟩
  replace r : (fmB c net chw m ((c.G, c.JK), c.G)).rs (u, SQ.cell f u) (ents f L, z) = (c.ln c.G).rs (u :: L) := congrArg ((c.ln c.G).rs <| u :: ·) r
  exact ⟨(u, _), (ents f L, z), ⟨txB_ok _ _ t fun z m => k1 z (.tail _ m), k1 u (.head _), by rw [r, s]; exact this⟩, r ▸ s⟩
variable (f c)
/-- table that inverts the basis, for the words of an element (read by no proof) -/
def invT : Array (ℕ × ℕ) := (List.range 128).foldl (fun a i => let p := ((List.range' i (128 - i)).find? (a[·]!.1.testBit i)).getD i; let a := a.swapIfInBounds i p; let r := a[i]!
  a.mapIdx fun j x => if j ≠ i ∧ x.1.testBit i then (x.1 ^^^ r.1, x.2 ^^^ r.2) else x) ((Array.range 128).map fun i => (BitVec.toNat (eR.k (p2 i, if i < 64 then 0 else p2 (i - 64))), 2 ^ i))
def unQ (y : Q) : List K := let n := BitVec.toNat (Q.apl (fun i => .of invT[i]!.2) y 128); [.ofNat 64 n, .ofNat 64 (n / 2 ^ 64)]
def pt (k n i : ℕ) (v : Dg) (m : List K) : TowerProofs.SqueezeOracle.In := (.ofNat 64 (tg k n i), v, dg m 0, dg m 4)
/-- the steps of a message from call n on the state v, newest first -/
def stp (a : ℕ) (m : List K) (n : ℕ) (v : Dg) : List TowerProofs.SqueezeOracle.In := let b := cut 8 m.length m
  (b.zipIdx.foldl (fun s y => let z := pt 1 (n + y.2) (if y.2 + 1 = b.length then a else 0) s.2 y.1; (z :: s.1, (f z).1)) ([], v)).1
/-- the calls that the native verifier makes on the row b (32-bit words), squeezes apart; and the number of words read -/
def adv (x : List K) (b : Array ℕ) : (List TowerProofs.SqueezeOracle.In × List (List TowerProofs.SqueezeOracle.In)) × ℕ := let s := c.s; let wd := fun o n => R n fun i => BitVec.ofNat 64 (b[o + 2 * i]! + 2 ^ 32 * b[o + 2 * i + 1]!); let z0 := pt 1 0 0 (dg c.DK 0) x; let cap := dg (wd 0 4) 0
  let m := c.fr.foldl (fun (a : List TowerProofs.SqueezeOracle.In × List (List K × Cell) × ℕ) y => let w := wd a.2.2 (2 * y.1); let p := stp f b[a.2.2 + 4 * y.1]! w (1 + c.nc + a.1.length) ((a.1.head?.map (f ·|>.1)).getD cap)
    (p ++ a.1, a.2.1 ++ [(w, SQ.cell f p.head!)], a.2.2 + 4 * y.1 + 1)) ([], [], 8)
  let sq := fun j => f (pt 4 c.nc j cap []); let F := F1 c x; let q := rnd m.2.1; let a := m1% 8 F.co (F.coOf (taN c x m.2.1) q); let z := m2% 8 8 zN ((cap, cap), sq 0, sq 1, sq 2); let n := 4 * s.w + 4 + 8 * s.d
  let cs := (List.finRange s.t).map fun j => let i := (plc c (m.2.1.getLastD default).2 j).1 + 2 ^ s.d * j; let o := m.2.2 + n * j; let X := xsN i; let u := wd o (2 * s.w + 2)
    let u := u ++ unQ (evN X s.K0 (q.getLastD (0, 0)).1 + ∑ k ∈ range (s.w + 1), a k * eR.dK u k); let u := u ++ unQ (evN X c.K1 (q.headD (0, 0)).1 + ∑ k ∈ range (s.w + 2), evN X (s.r + 1) (z k) * eR.dK u k); let p := pt 2 0 i (dg x 0) u
    (List.range s.d).foldl (fun l h => let k := (f l.head!).1.l; let t := wd (o + 4 * s.w + 4 + 8 * h) 4; pt 3 (h + 1) (i / 2 ^ (h + 1)) (f z0).1 (if i.testBit h then t ++ k else k ++ t) :: l) [pt 2 1 i (f p).1 (u.drop 8), p]
  ((m.1 ++ stp f 0 (cs.flatMap fun l => (f l.head!).1.l) 1 (f z0).1 ++ [z0], cs), m.2.2 + n * s.t)
def u32 (b : ByteArray) : Array ℕ := (Array.range (b.size / 4)).map fun i => b[4 * i]!.toNat + 256 * (b[4 * i + 1]!.toNat + 256 * (b[4 * i + 2]!.toNat + 256 * b[4 * i + 3]!.toNat))
/-- VER on the label l, the key u and the bytes b -/
def ver (l u : W4) (b : ByteArray) : Bool := let x := (encW l).l ++ (encW u).l; let a := adv f c x (u32 b); b.size = 4 * a.2 && chk f c x a.1
def verC (l u : W4) (b : ByteArray) : List TowerProofs.SqueezeOracle.In := let a := (adv f c ((encW l).l ++ (encW u).l) (u32 b)).1; a.1 ++ a.2.flatten
variable {f c}
attribute [local irreducible] adv chk in
/-- a riding row that Ver accepts on calls in D0 is a record -/
theorem ver_ok {net chw m φ G j F D0 l u b} (o : c.ok = true) (g : j < G ∧ φ j = (F, F.1)) (h : ver f (c.at F) l u b = true) (k : ∀ z ∈ verC f (c.at F) l u b, (z, SQ.cell f z) ∈ D0) : ∃ y, RecU c net chw m φ G D0 D l u y :=
  have ⟨e, z, a, s⟩ := chk_ok (c := c.at F) (net := net) (chw := chw) (m := m) o (Bool.and_eq_true_iff.1 h).2 k
  ⟨_, j, g.1, e, z, g.2 ▸ a, g.2 ▸ (congrArg (decW <| dg · 0) s).symm, g.2 ▸ (congrArg (decW <| dg · 4) s).symm, rfl⟩
#print axioms ver_ok
end CompiledCircuits.BlakeRowVerifier
