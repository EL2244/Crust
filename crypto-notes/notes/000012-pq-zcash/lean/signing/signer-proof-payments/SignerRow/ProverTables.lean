import SignerRow.DeviceUnforgeability
import SignerRow.NativeVerifierProgram
/-! The prover's maps with tables, for runs against the device: if the test passes, words, pin and all blocks are those of the honest prover. -/
open Finset Polynomial
namespace TowerProofs.SlotPrograms
open PT
variable {K Msg Cell Qq S : Type} [Field K] (F : Fr K Msg Cell) {C : PC K Qq Msg Cell S}
/-- all words between g and the columns -/
def Fr.words (M : Ms C) (c : Co K) : List K := (tr (mm M c 2 1) [] c.rho ++ tr (mm M c 2 2) [] c.s ++ [vec 2 (M.m 3 (c.cut 2 c.s))] ++ tr (mm M c 2 4) [] c.r ++ tr (mm M c 1 5) [] c.sg ++ tr (mm M c 2 6) [] c.u ++
  [vec 3 (M.m 7 (c.cut 6 c.u)), vec C.k (M.Y c (F.sv M c))]).flatten
theorem Fr.ser_words (M : Ms C) (s c q) : (F.ser M s c q).dropLast.flatten = vec (C.k + C.r) (M.g s) ++ F.words M c := by rw [ser, List.dropLast_concat]; simp [words]
def Fr.fast (O : ℕ → ℕ → ℕ → K) (B : ℕ → ℕ → K) (d : Hd K) (c : Co K) : List K := let p := fun k rs i => d.D (F.NS - 1 - (F.L + (c.cut k rs).ix k i)); let n := F.P.NW / 2
  let O0 := m2% 64 512 O 0; let O1 := m2% 64 512 O 1; let O2 := m2% 64 512 O 2; let a := m1% 64 fun l => F.xp l * mle c.rho (O0 l); let b := m1% 64 fun l => mle c.rho (O1 l)
  let lam := m2% n 128 F.P.lamK (m1% 512 eqT c.rho) (m2% 3 64 F.gW c.s c.th); let mu := m1% n fun j => mle c.r (lam j); let sw := m1% 128 fun k => ck F.τ c.r k * ∑ j ∈ range n, mu j * fi k (d.W j)
  let z := m1% 128 fun k => cs c.sg k (ck F.τ c.r k); let y := F.y c; let A := m1% F.NS fun j => (if j < n then ∑ k ∈ range 128, z k * mu j ^ 2 ^ k else 0) + y.getD (F.NS - 1 - j) 0
  let α := fun x => ∑ i ∈ range F.w, eqT c.u i * A (i * F.m + x)
  (tr (fun rs => vec 2 fun i => eqM 64 F.xp O0 O1 O2 c.ta rs i + p 1 rs i) [] c.rho ++ tr (fun rs => vec 2 fun i => plM 1 (fun _ => a) (fun _ => b) 6 rs i + p 2 rs i) [] c.s ++
    [vec 2 fun i => mle c.s (if i = 0 then a else b) + p 3 [] i] ++ tr (fun rs => vec 2 fun i => plM n lam B 7 rs i + p 4 rs i) [] c.r ++ tr (fun rs => vec 1 fun i => swM sw rs + p 5 rs i) [] c.sg ++
    tr (fun rs => vec 2 fun i => plM F.m (fun x i => if i < F.w then A (i * F.m + x) else 0) (fun x i => if i < F.w then d.D (i * F.m + x) else 0) F.LR rs i + d.r (1 + (i + 2 * rs.length))) [] c.u ++
    [vec 3 fun i => ∑ x ∈ range F.m, if i = 0 then F.e c x * d.G (F.H + x) else if i = 1 then α x * d.G (F.H + x) + F.e c x * F.ws d.D c x else α x * F.rowP d.D d.r x,
      vec (F.H + F.m) fun x => ∑ i ∈ range (F.w + 2), F.co c i * F.tb d i x]).flatten
theorem Fr.fast_eq (e : C.w = F.w + 2 ∧ C.k = F.H + F.m) (d c) : F.fast (F.O d.W) (fun j => bitT F.τ (d.W j)) d c = F.words (F.hon C d) c := by
  simp only [fast, rd_tab, rd2_tab, ← e.1, ← e.2]; rfl
end TowerProofs.SlotPrograms
namespace CompiledCircuits.BlakeRowVerifier
open TowerField TowerProofs TowerProofs.SlotPrograms TowerProofs.SqueezeOracle TowerProofs.PT
attribute [local irreducible] instFintypeQ TowerProofs.SqueezeOracle.fK
def tpR (b : ℕ) : Q := ∏ i ∈ range 7, if b.testBit ((i + 3) % 7) then eR.k (tw i) else 1
def tpT : Array Q := tab 128 tpR
def valR (a : KK) : Q := ∑ b ∈ range 128, if bit2 a b then rd tpT tpR b else 0
theorem valR_eq : valR = val := funext fun a => sum_congr rfl fun b _ => by rw [tpT, rd_tab, tpR, eR_eq]; cases bit2 a b <;> simp [bK, tp, tq]
variable (c : Par) (x : List K) (y σ : ℕ → K)
def F2 : Fr Q Unit Unit := eR.F3 c (x.getD · 0) 0 (fun _ _ => none) fun _ => none
def hdT : Fr.Hd Q := let s := c.s; let F := F2 c x; let w := m1% (c.P.NW / 2) fun j => valR (y (2 * j), y (2 * j + 1)); let ω := decS c fun j => valR (σ (2 * j), σ (2 * j + 1))
  ⟨w, m1% s.NS @Fr.dat _ _ _ fQ F w ω.1.1.1.1.1, F.rv ω.1.1.1.1.2 ω.1.1.1.2, m1% s.K0 ex ω.1.2, m1% (s.K0 + s.r) ex ω.2, m2% (s.w + 1) (s.t + 1) F.lov ω.1.1.2⟩
def basT (n : ℕ) : Array Q := let h := m1% 7 fun b => TowerProofs.om eR.cb (n / 2 ^ b); tab 128 fun j => ∏ b ∈ range 7, if j.testBit b then h b else 1
def evT (X : Array Q) (k : ℕ) (f : ℕ → Q) : Q := ∑ j ∈ range k, f j * X.getD j 0
/-- the values of column n -/
def colTab' (d : Fr.Hd Q) (n : ℕ) : List Q := let X := basT n; vec (c.s.w + 3) fun i => if i < c.s.w + 2 then evT X c.s.K0 ((F2 c x).tb d i) else evT X (c.s.K0 + c.s.r) d.V
/-- THE TEST: words ms, pin g, blocks col on seeds sd and coins k; σ = the words of the mask calls -/
def honB (sd : Fin (c.s.r + 1) → Q × Q) (k : SlotPrograms.Co Q) (g ms : List Q) (col : ℕ → TowerProofs.SqueezeOracle.Out × TowerProofs.SqueezeOracle.Out) : Bool := let s := c.s; let F := F2 c x; let d := hdT c x y σ; let o := m2% 3 512 fun a r => c.P.op a (c.P.env y F.u) (c.P.row r)
  let z := m2% (s.w + 2) 16 fun i j => ex (fun j => (sd j).1 * (sd j).2 ^ i) j
  @Fr.fast _ _ _ fQ F (fun a l r => bK ((o a r).getLsbD l)) (fun j I => if I < 128 then bK (bit2 (y (2 * j), y (2 * j + 1)) I) else bitT F.τ (d.W j) I) d k = ms &&
  (List.range (s.t * 2 ^ s.d)).all fun n => let X := basT n; let u := SlotPrograms.gd (colTab' c x d n)
    ((List.range 4).all fun i => eR.dK (ol (col n).1) i = u (0 + i) ∧ eR.dK (ol (col n).2) i = u (4 + i)) && evT X (s.K0 + s.r) (SlotPrograms.gd g) = u (s.w + 2) + ∑ i ∈ range (s.w + 2), evT X (s.r + 1) (z i) * u i
variable {c x y σ}
theorem blk_of {b l n} (h : ∀ i < 4, eQ.dK (ol b) i = SlotPrograms.gd l (n + i)) : b = blk l n := by
  have := fun i u => eQ.k_inj ((h i u).trans (k_un _).symm)
  simp only [blk, ← this 0 (by omega), ← this 1 (by omega), ← this 2 (by omega), ← this 3 (by omega)]; rfl
theorem honB_ok {sd k g ms col} (o : c.ok = true) (z : c.hz = true) (n : c.s.K0 + c.s.r ≤ c.s.t * 2 ^ c.s.d) (h : honB c x y σ sd k g ms col = true) : let F := FF c x; let C := CC c x; let d := F.mask (C := C) (sym y) (decS c (sym σ))
    F.words (F.hon C d) k = ms ∧ (∀ j < c.s.K0 + c.s.r, (F.hon C d).g sd j = SlotPrograms.gd g j) ∧ ∀ n < c.s.t * 2 ^ c.s.d, let l := F.colH C d (TowerProofs.om eQ.cb n); col n = (blk l 0, blk l 4) := by
  intro F C d
  have e : hdT c x y σ = d := by simp only [hdT, rd_tab, rd2_tab, valR_eq, F2, eR_eq]; rw [fQ_eq]; rfl
  have b := (Par.el o).1; have H := ho o z x; have N := Par.N o
  have v : ∀ n < c.s.t * 2 ^ c.s.d, ∀ k ≤ 128, ∀ f : ℕ → Q, evT (basT n) k f = (cmb XP k f).eval (TowerProofs.om eQ.cb n) := fun n l k u f => by
    rw [cmb, eval_finsetSum]; exact sum_congr rfl fun j m => by have := (mem_range.1 m).trans_le u; rw [eval_mul, eval_C, XP_om eQ.cantor 7 j this n (by omega)]; simp only [basT, rd_tab, eR_eq]; simp [tab, this]
  have w : ∀ n < c.s.t * 2 ^ c.s.d, colTab' c x d n = F.colH C d (TowerProofs.om eQ.cb n) := fun n l => congrArg (vec _) (funext fun i => by rw [v n l _ (by omega), v n l _ (by omega), apply_ite (eval _)]; rfl)
  simp only [honB, rd_tab, rd2_tab, e, F2, eR_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h; rw [fQ_eq] at h
  refine ⟨(Fr.fast_eq F ⟨rfl, rfl⟩ d k).symm.trans (.trans ?_ h.1), fun j l => sub_eq_zero.1 (cmb_inj XP_mon _ (fun j => (F.hon C d).g sd j - SlotPrograms.gd g j) ?_ j l),
    fun n l => w n l ▸ Prod.ext (blk_of fun i m => ((h.2 n l).1 i m).1) (blk_of fun i m => ((h.2 n l).1 i m).2)⟩
  · rw [show F.O d.W = fun a l r => bK ((c.P.op a (c.P.env y F.u) (c.P.row r)).getLsbD l) from (congrArg (fun y a l r => (bK ((c.P.op a (c.P.env y F.u) (c.P.row r)).getLsbD l) : Q)) (wds_sym y) :),
      show (fun j => bitT F.τ (d.W j)) = fun j I => if I < 128 then bK (bit2 (y (2 * j), y (2 * j + 1)) I) else bitT F.τ (d.W j) I from funext₂ fun j I => by split; exacts [bit_val _ ‹_›, rfl]]; rfl
  · refine eq_zero_of_degree_lt_of_eval_index_eq_zero univ H.pt.injOn ((cmb_deg XP_mon _ _).trans_le (by rw [card_fin]; exact Nat.cast_le.2 n)) fun n _ => ?_
    have a := (h.2 n n.2).2; have r := Fr.rowV H (d := d) (c := k) sd 0 (TowerProofs.om eQ.cb n) ⟨0, b.2.2.2.2.2.2.2.1⟩
    rw [v n n.2 _ (by omega), w n n.2, sum_congr rfl fun i m => by rw [v n n.2 _ (by omega)]] at a
    have : (cmb XP (c.s.K0 + c.s.r) ((F.hon C d).g sd)).eval (TowerProofs.om eQ.cb n) = (cmb XP (c.s.K0 + c.s.r) (SlotPrograms.gd g)).eval (TowerProofs.om eQ.cb n) := r.trans (.trans (congrArg₂ (· + ·) (gd_vec _ (Nat.lt_succ_self _)).symm (sum_congr rfl fun i m => congrArg₂ (· * ·) (by
      rw [cmb, eval_finsetSum, sum_range]; simp only [SlotPrograms.ex_fin, eval_mul, eval_C]; rfl) (gd_vec _ (Nat.lt_succ_of_lt (mem_range.1 m))).symm)) a.symm)
    simp only [cmb, eval_finsetSum, eval_mul, eval_C, sub_mul, sum_sub_distrib, sub_eq_zero] at this ⊢; exact this
#print axioms honB_ok
end CompiledCircuits.BlakeRowVerifier
