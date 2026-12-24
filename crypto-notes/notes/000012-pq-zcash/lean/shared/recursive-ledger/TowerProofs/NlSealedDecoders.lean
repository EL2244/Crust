import TowerProofs.NlChecks
import TowerProofs.KeccakRoundSound
/-! NL: the sealed decoders and the last check (H3). -/
open Finset
namespace TowerProofs.ReferenceVerifier.GeneratorTree
set_option linter.ambiguousOpen false
set_option linter.unnecessarySeqFocus false
open NL CellTableRel Cx
attribute [local irreducible] instFintypeQ
def vw (f : ℕ → Q) (x : Q) : Q := ∑ i ∈ range 128, f i * toK (x.bit i)
theorem vw_mem {S : Subfield Q} {f} (h : ∀ i < 128, f i ∈ S) (x) : vw f x ∈ S := sum_mem fun i m => mul_mem (h i (mem_range.mp m)) (by unfold toK; split; exacts [one_mem _, zero_mem _])
theorem vw_id (x) : vw (fun i => Q.of (2 ^ i)) x = x := (KL.apl_eq _ _ _).symm.trans (Q.apl_id x)
theorem om_pow {i} (h : i < 32) : TowerProofs.om cbQ (2 ^ i) = cbQ i := by simp [TowerProofs.om, Nat.testBit_two_pow, h]
theorem cb_mem {i} (h : i < 16) : cbQ i ∈ F16 := om_pow (show i < 32 by omega) ▸ om16 cantorQ (Nat.pow_lt_pow_right one_lt_two h)
theorem om_low {n m} (h : n < 2 ^ m) (k : m ≤ 32) : TowerProofs.om cbQ n = ∑ b ∈ range m, cbQ b * toK (n.testBit b) := by
  rw [TowerProofs.om, ← sum_subset (range_mono k) fun i _ o => if_neg (by rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos (by simpa using o)))]; simp)]
  exact sum_congr rfl fun b _ => by cases n.testBit b <;> simp [toK]
theorem th_eq : ∀ i < 64, TH.getD i 0 = thQ ^ i := by
  have : ∀ n, let a := (List.range n).foldl (fun (t : Array Q) _ => t.push (t.back?.getD 0 * thQ)) #[1]; a.size = n + 1 ∧ ∀ i ≤ n, a[i]? = some (thQ ^ i) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_concat]; generalize List.foldl _ _ _ = a at ih ⊢
      exact ⟨by simp [ih.1], fun i l => by rw [Array.getElem?_push, ih.1]; split_ifs with e; exacts [by rw [Array.back?_eq_getElem?, ih.1, Nat.add_sub_cancel, ih.2 n le_rfl, e, pow_succ]; rfl, ih.2 i (by omega)]⟩
  exact fun i l => (Array.getD_eq_getD_getElem? ..).trans (congrArg (·.getD 0) ((this 63).2 i (by omega)))
theorem th_mem {i} (h : i < 64) : TH.getD i 0 ∈ fix Q 64 := by
  have := io_fix (2#64); rw [show TowerField.io thQ 2#64 = thQ by simp [TowerField.io, sum_range_succ]] at this; exact th_eq i h ▸ pow_mem this _
theorem vw16 (f : ℕ → Q) (x) {q} (h : q < 8) : vw (fun i => if i / 16 = q then f (i % 16) else 0) x = ∑ b ∈ range 16, f b * toK (x.bit (16 * q + b)) := by
  rw [vw, show range 128 = range (16 * 8) from rfl, sum_split, sum_eq_single q (fun y _ n => sum_eq_zero fun b o => by rw [(dm (mem_range.mp o) y).2, if_neg n, zero_mul]) fun n => absurd (mem_range.mpr h) n]
  exact sum_congr rfl fun b o => by rw [(dm (mem_range.mp o) q).2, (dm (mem_range.mp o) q).1, if_pos rfl, add_comm]
theorem om_k {n i m} (h : n < 2 ^ m) (l : m ≤ 16 ∧ n + 2 ^ m * i < 2 ^ 32) : ∀ k, ∑ b ∈ range m, TowerProofs.om cbQ (2 ^ b / 2 ^ k) * toK (n.testBit b) + TowerProofs.om cbQ (i * 2 ^ m / 2 ^ k) = TowerProofs.om cbQ ((n + 2 ^ m * i) / 2 ^ k)
  | 0 => by
    simp only [pow_zero, Nat.div_one]
    rw [sum_congr rfl fun b o => by rw [om_pow (by have := mem_range.mp o; omega)], ← om_low h (by omega), ← om_xor]; congr 1
    refine Nat.eq_of_testBit_eq fun t => ?_
    rw [add_comm, Nat.testBit_two_pow_mul_add _ h, Nat.testBit_xor, mul_comm, Nat.testBit_two_pow_mul]; split_ifs with c
    · simp [not_le.mpr c]
    · simp [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos (not_lt.mp c))), not_lt.mp c]
  | k + 1 => by
    have s : ∀ a < 2 ^ 32, TowerProofs.om cbQ (a / 2 ^ (k + 1)) = TowerProofs.om cbQ (a / 2 ^ k) ^ 2 + TowerProofs.om cbQ (a / 2 ^ k) := fun a o => by
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ← om_shift cantorQ ((Nat.div_le_self _ _).trans_lt o), _root_.sq]
    rw [s _ (by rw [mul_comm]; omega), s _ l.2, ← om_k h l k, CharTwo.add_sq, CharTwo.sum_sq, add_add_add_comm (∑ _ ∈ range m, _), ← sum_add_distrib]
    exact congrArg (· + _) (sum_congr rfl fun b o => by
      rw [s _ (Nat.pow_lt_pow_right one_lt_two (by have := mem_range.mp o; omega))]; cases n.testBit b <;> simp [toK])
theorem wt_sum (W) (m n) (x : Q) (l) (F : ℕ → Q) : ∑ i ∈ range (m * n), wt W ((m, x) :: l) i * F i = ∑ d ∈ range m, W m x d * ∑ y ∈ range n, wt W l y * F (d + m * y) := by
  rw [sum_split, sum_comm]; exact sum_congr rfl fun d o => by rw [mul_sum]; exact sum_congr rfl fun y _ => by rw [wt, (dm (mem_range.mp o) y).1, (dm (mem_range.mp o) y).2, mul_assoc]
def S4 (a F : ℕ → Q) : Q := ∑ d ∈ range 4, a d * F d
theorem S4c {a a' F F'} (h : ∀ d < 4, a d = a' d) (k : ∀ d < 4, F d = F' d) : S4 a F = S4 a' F' := sum_congr rfl fun d o => by rw [h d (mem_range.mp o), k d (mem_range.mp o)]
set_option maxRecDepth 100000 in
theorem five (W) (a b c d e : Q) (F : ℕ → Q) : TowerProofs.dot 1024 (wt W [(4, a), (4, b), (4, c), (4, d), (4, e)]) (fun i => F (s5 i)) =
    S4 (W 4 a) fun i => S4 (W 4 b) fun j => S4 (W 4 c) fun k => S4 (W 4 d) fun l => S4 (W 4 e) fun m => F (256 * i + (m + 4 * l + 16 * (k + 4 * j))) := by
  have s := (by decide +kernel : ∀ i < 4, ∀ j < 4, ∀ k < 4, ∀ l < 4, ∀ m < 4, s5 (i + 4 * (j + 4 * (k + 4 * (l + 4 * (m + 4 * 0))))) = 256 * i + (m + 4 * l + 16 * (k + 4 * j)))
  rw [TowerProofs.dot, show range 1024 = range (4 * (4 * (4 * (4 * (4 * 1))))) from rfl]; simp only [wt_sum, sum_range_one, wt.eq_1, one_mul]
  exact S4c (fun _ _ => rfl) fun i x => S4c (fun _ _ => rfl) fun j y => S4c (fun _ _ => rfl) fun k z => S4c (fun _ _ => rfl) fun l u => S4c (fun _ _ => rfl) fun m v => congrArg F (s i x j y k z l u m v)
theorem five_prod {a b c d e A B C D E : ℕ → Q} (x : Q) : (S4 a fun i => S4 b fun j => S4 c fun k => S4 d fun l => S4 e fun m => x * (A i * (B j * (C k * (D l * E m))))) = x * (S4 a A * (S4 b B * (S4 c C * (S4 d D * S4 e E)))) := by
  have l : ∀ a (y : Q) F, (S4 a fun d => y * F d) = y * S4 a F := fun a y F => by simp only [S4, mul_sum, mul_left_comm]
  have r : ∀ a (y : Q) F, (S4 a fun d => F d * y) = S4 a F * y := fun a y F => by simp only [S4, sum_mul, mul_assoc]
  simp only [l, r]
section
variable {Msg Cell : Type} [Fintype Cell] {C : Cx Msg Cell}
theorem vmat (f t) : C.D (.view (mat f) t) = vw f (C.D t) := (KL.apl_eq _ _ _).trans (sum_congr rfl fun i o => congrArg (· * _) (by simp [mat, mem_range.mp o]))
theorem varr (n) (F : ℕ → ℕ → Q) {j} (h : j < n) (t) : C.D (.view (((Array.range n).map fun j => mat (F j)).getD j #[]) t) = vw (F j) (C.D t) := by rw [← vmat]; simp [h]
theorem vm_e {n t u} (h : n < 10) (e : C.D t = KeccakPrograms.e u) : C.D (vm n t) = TowerField.io thQ u ^ 2 ^ n := by
  rw [vm, show me = fun n => mat fun i => sq n (TH.getD i 0) from rfl, varr _ _ h, e, vw, ← KL.apl_eq, KeccakPrograms.e, Vk.ap_q2, TowerField.io, fr_sum]
  simp only [BitVec.ofNat_eq_ofNat, BitVec.getLsbD_zero, toK, Bool.false_eq_true, if_false, mul_zero, sum_const_zero, add_zero]
  exact sum_congr rfl fun i o => by rw [sq_eq, th_eq i (mem_range.mp o)]; split_ifs <;> simp
theorem tn_sum (a b : LV) {m} (n) (h : b.length = m) (F : ℕ → Q) : ∑ i ∈ range (m * n), C.D (g (tn a b) i) * F i = ∑ y ∈ range n, C.D (g a y) * ∑ x ∈ range m, C.D (g b x) * F (x + m * y) := by
  rw [sum_split]; exact sum_congr rfl fun y _ => by rw [mul_sum]; exact sum_congr rfl fun x o => by have o := mem_range.mp o; rw [D_tn a h (by omega), (dm o y).1, (dm o y).2, mul_assoc]
theorem g_drop (z : LV) (a i) : g (z.drop a) i = g z (a + i) := by simp [g]
theorem gR (f : ℕ → Tm) {n i} (h : i < n) : g ((NL.R n).map f) i = f i := g_map f h
theorem lR {α} (f : ℕ → α) (n) : ((NL.R n).map f).length = n := by simp [NL.R]
theorem ga (l : LV) (i) : l.toArray.getD i 0 = g l i := by simp [g]
theorem D_prs2 (l : LV) (i) : C.D (prs2 l i) = dK (C.dl l) i := by rw [prs2, pk, D_add, D_sc, D_g, D_g]; rfl
theorem fold_D {M a b c d : Rd} {m x y z u} (h : C.RL1 M (4, m) ∧ C.RL1 a (4, x) ∧ C.RL1 b (4, y) ∧ C.RL1 c (4, z) ∧ C.RL1 d (4, u)) (v : LV) :
    C.D (ipk ((NL.R 4).map fun i => ipk (t4 [a.L, b.L, c.L, d.L]) (v.drop (256 * i))) M.L) = TowerProofs.dot 1024 (wt rad.L [(4, m), (4, x), (4, y), (4, z), (4, u)]) fun i => C.D (g v (s5 i)) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have l : (tn c.L d.L).length = 4 * 4 := by rw [tn_len, h3.1, h4.1]
  rw [five _ _ _ _ _ _ fun i => C.D (g v i), D_ipk _ _ 4 (by rw [lR]; omega)]
  refine sum_congr rfl fun i o => ?_
  rw [gR _ (mem_range.mp o), mul_comm, (h0.2.2 i (mem_range.mp o)).1, D_ipk _ _ (4 * 4 * (4 * 4)) ((min_le_left _ _).trans (by simp [t4, tn_len, h1.1, h2.1, h3.1, h4.1])), t4]
  simp only [List.getD_cons_zero, List.getD_cons_succ, g_drop]
  rw [tn_sum _ _ _ l, tn_sum _ _ _ h2.1]; simp only [tn_sum _ _ _ h4.1]
  exact congrArg _ (S4c (fun d k => (h1.2.2 d k).1) fun _ _ => S4c (fun d k => (h2.2.2 d k).1) fun _ _ => S4c (fun d k => (h3.2.2 d k).1) fun _ _ => S4c (fun d k => (h4.2.2 d k).1) fun _ _ => rfl)
def m2 (x y : Q) (d : ℕ) : Q := (if d % 2 = 1 then x else 1) * if d / 2 = 1 then y else 1
theorem dgt_D {a : Rd} {t} (h : C.RL1 a (4, t)) (x y) : C.D (dgt a.P x y) = S4 (rad.P 4 t) (m2 (C.D x) (C.D y)) ∧ ∀ n, n = 2 ∨ n = 3 → C.D (dgt a.P x y n) = S4 (rad.P 4 t) fun d => if d < n then m2 (C.D x) (C.D y) d else 0 := by
  have p := fun d k => (h.2.2 d k).2
  rw [forall_eq_or_imp, forall_eq]; simp only [dgt, S4, sum_range_succ, D_add, D_mul, p 0 (by norm_num), p 1 (by norm_num), p 2 (by norm_num), p 3 (by norm_num), m2, Nat.reduceLT, if_true, if_false, lt_irrefl, D_0]; refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring
end
variable (s : NL)
def amv (j i : ℕ) : Q := s.cd (Q.of (2 ^ i) * Q.of (2 ^ (j / 8))) (j % 8)
/-- symbol o of the lanes W under the key K -/
def uV (K W : List Q) (o : ℕ) : Q := vw (fun i => if i % 64 / 8 = o % 8 then cbQ (i / 64 * 8 + i % 8) else 0) (dK W (5 + o / 8)) + ∑ m ∈ range 40, vw (amv s (m % 8)) (dK W (m / 8)) * vw (amv s (m % 8 * 8 + o % 8)) (dK K (o / 8 + m / 8))
def kpV (K W : List Q) (u : ℕ) : Q := ∑ a ∈ range 5, dK W a * dK K (u + a)
def mV (K W : List Q) : Q := vw (fun i => if i % 64 / 8 < 4 then 0 else TH.getD (i % 64 / 8 - 4) 0 * cbQ (i / 64 * 8 + i % 8)) (dK W (5 + s.CX)) + vw (fun i => qs ((NL.R 4).map fun j => TH.getD j 0 * s.cd (Q.of (2 ^ i)) (4 + j))) (kpV K W s.CX)
/-- ci inverts the cell map (decidable) -/
def CiOK : Prop := ∀ t < 8, ∀ i < 128, ∑ j ∈ range 8, Q.of (2 ^ j) * amv s (t * 8 + j) i = Q.of (2 ^ i) * Q.of (2 ^ t)
variable {s} (cb : s.CB = cbQ)
include cb in
theorem cd_mem (a j) : s.cd a j ∈ F16 := by rw [NL.cd, om_eq cb (by omega)]; exact om16 cantorQ (by omega)
noncomputable def dUK (K : List Q) (c : List TowerField.K) (k : ℕ) : F16 := ⟨uV s K ((c.take s.nw).map KeccakPrograms.e) (if k < 8 * s.CX + 4 then k else k + 4), add_mem (vw_mem (fun i l => by split_ifs; exacts [cb_mem (by omega), zero_mem _, cb_mem (by omega), zero_mem _]) _)
  (sum_mem fun _ _ => mul_mem (vw_mem (fun _ _ => cd_mem cb _ _) _) (vw_mem (fun _ _ => cd_mem cb _ _) _))⟩
noncomputable def d0K (K : List Q) (c : List TowerField.K) : fix Q 64 := ⟨mV s K ((c.take s.nw).map KeccakPrograms.e), add_mem (vw_mem (fun i l => by
  split_ifs; exacts [zero_mem _, mul_mem (th_mem (by omega)) (f16_64 ⟨_, cb_mem (by omega)⟩)]) _) (vw_mem (fun i _ => by
    rw [qs_eq]; exact list_sum_mem fun x m => by obtain ⟨j, l, rfl⟩ := List.mem_map.mp m; exact mul_mem (th_mem (by have := List.mem_range.mp l; omega)) (f16_64 ⟨_, cd_mem cb _ _⟩)) _)⟩
theorem cell_sum (ci : CiOK s) (K W u) : ∑ j ∈ range 8, Q.of 2 ^ j * uV s K W (8 * u + j) = vw (fun i => Q.of (2 ^ (i % 64 / 8)) * cbQ (i / 64 * 8 + i % 8)) (dK W (5 + u)) + kpV K W u := by
  have a : ∀ t < 8, ∀ x, ∑ j ∈ range 8, Q.of (2 ^ j) * vw (amv s (t * 8 + j)) x = x * Q.of (2 ^ t) := fun t l x => by
    simp only [vw, mul_sum, ← mul_assoc]; rw [sum_comm]; nth_rw 2 [← vw_id x]; rw [vw, sum_mul]
    exact sum_congr rfl fun i o => by rw [← sum_mul, ci t l i (mem_range.mp o), mul_right_comm]
  rw [sum_congr rfl fun j o => by have o := mem_range.mp o; rw [x_pow j (by omega), uV, show (8 * u + j) % 8 = j by omega, show (8 * u + j) / 8 = u by omega, mul_add, mul_sum], sum_add_distrib, sum_comm (t := range 40)]
  refine congrArg₂ _ ?_ ?_
  · simp only [vw, mul_sum]; rw [sum_comm]; exact sum_congr rfl fun i _ => by simp [show i % 64 / 8 < 8 by omega, mul_assoc]
  · rw [sum_congr rfl fun m _ => by simp only [mul_left_comm (Q.of _), ← mul_sum, a _ (Nat.mod_lt m (by norm_num))]; rfl, show range 40 = range (8 * 5) from rfl, sum_split]
    refine sum_congr rfl fun y _ => ?_
    have := a 0 (by norm_num) (dK W y); rw [show Q.of (2 ^ 0) = 1 from rfl, mul_one] at this
    rw [← this, sum_mul]; exact sum_congr rfl fun j o => by rw [(dm (mem_range.mp o) y).1, (dm (mem_range.mp o) y).2, zero_mul, zero_add]; ring
theorem crd_uniq {z y : Q} (h : z ∉ fix Q 64) {a : ℕ → Q} (m : ∀ i < 8, a i ∈ F16) (e : y = ∑ i ∈ range 8, a i * z ^ i) (i : Fin 8) : algebraMap F16 Q ((crd8 cantorQ card_Q).choose z i y) = a i := by
  obtain ⟨b, hb⟩ := basis8 cantorQ card_Q h
  have sp := (crd8 cantorQ card_Q).choose_spec z h y
  generalize (crd8 cantorQ card_Q).choose z = f at sp
  have := Fintype.linearIndependent_iff.mp b.linearIndependent (fun i => f i y - ⟨a i, m i i.2⟩) (by simp only [hb, map_sub, sub_mul, sum_sub_distrib, Algebra.smul_def, sp]; rw [e, sum_range, sub_eq_zero]; rfl) i
  rw [sub_eq_zero.mp this]; rfl
section
variable (s) (z : FT) (w : LV) (i : ℕ)
def amT := (Array.range 64).map fun j => mat (amv s j)
def kro (k : ℕ) := if k < 8 * s.CX + 4 then k else k + 4
def KAT := ((NL.R (s.CK / 2)).map (prs2 (z.hd.drop 4))).toArray
def kaT := (NL.R (4 * s.CS)).map fun m => (NL.R (8 * s.CX + 20)).map fun k => Tm.view ((amT s).getD (m % 8 * 8 + kro s k % 8) #[]) ((KAT s z).getD (kro s k / 8 + m / 8) 0)
def ceT := ((NL.R (s.CX + 3)).map (prs2 (w.drop s.CS))).toArray
def sqT := ((NL.R (s.CS / 2)).map (prs2 w)).flatMap fun x => (NL.R 8).map fun j => Tm.view ((amT s).getD j #[]) x
def kpT (u : ℕ) := ipk ((NL.R (s.CS / 2)).map (prs2 w)) ((KAT s z).toList.drop (s.CX + u))
def syT := (NL.R (8 * s.CX + 20)).map fun k => Tm.view (((Array.range 8).map fun j => mat fun i => if i % 64 / 8 = j then s.CB (i / 64 * 8 + i % 8) else 0).getD (kro s k % 8) #[]) ((ceT s w).getD (kro s k / 8) 0)
def xT := (NL.R 12).map fun k => Tm.view (((Array.range 48).map fun k => mat fun i => if i / 16 = k / 12 ∧ i % 16 < s.dd + s.cf then s.om (2 ^ (i % 16) / 2 ^ (k % 12)) else 0).getD (12 * (i % 4) + k) #[]) (g z.g2.2 (6 + i / 4)) +
  .con (s.om (i * 2 ^ (s.dd + s.cf) / 2 ^ k))
def caT := (NL.R 8).map fun j => s.s4T (j % 4) (g z.hn (2 * i + j / 4))
def fdT (v : LV) := ipk ((NL.R 4).map fun i => ipk (t4 (z.N.map (·.L))) (v.drop (256 * i))) z.M.L
def zzT := (NL.R (max (s.kd + s.rho - 1) (s.kd + 127))).map fun i => (if i < s.kd + s.rho - 1 then vm 0 (g z.gl.1 i) else 0) + if i < s.kd + 127 then .sc (Q.of 2) (s.s4T (i % 4) (z.g2.1.toArray.getD (i / 4) 0)) else 0
def ypT := (NL.R s.rho).map fun j => let x := fun n => vm n (g z.sw (2 * j + 1)); let q := fun i => dgt ((z.N.map (·.P)).getD i []) (x (6 - 2 * i)) (x (7 - 2 * i))
  dgt z.M.P (x 8) (x 9) ((8 * s.CX + 20 + 255) / 256) * vm 0 (g z.sw (2 * j)) * (q 0 * q 1) * (q 2 * q 3)
theorem qT_eq : s.qT z w i = let x := g (xT s z i); let xf := (xT s z i).map ([1, ·]); let P := fun i => (z.N.map (·.P)).getD i []; let cr := (t4 (z.L.map (·.L))).take (8 * s.CLB + 4)
    let mc := mat fun i => Q.of (2 ^ (i % 64 / 8)) * s.CB (i / 64 * 8 + i % 8); let uh := fun (u : LV) => [sm u, g u 0 + g u 2, g u 0 + g u 1, g u 0]
    ((z.b * (.view mc ((ceT s w).getD (s.CX + 1) 0) + kpT s z w 1) + fr z.b 1 * (.view mc ((ceT s w).getD (s.CX + 2) 0) + kpT s z w 2) + ipk (sqT s w) ((kaT s z).map (s.crf cr z.U)) + s.crf cr z.U (syT s w)) *
      (dgt (uh z.B.L) (x 0) (x 1) * dgt (uh z.A.L) (x 2) (x 3)) + ipk (caT s z i) ((List.range' 2 6).foldl (fun y i => y ++ [if i % 2 = 1 then g y (i - 1) * z.ze else fr (g y (i / 2)) 1]) [1, z.ze]),
    .view (mat fun i => if i % 64 / 8 < 4 then 0 else TH.getD (i % 64 / 8 - 4) 0 * s.CB (i / 64 * 8 + i % 8)) ((ceT s w).getD s.CX 0) + .sc (Q.of 2) (ipk (caT s z i) (bt [[1, x 4], [1, x 4 + x 5], [1, x 4 + x 6]] 0 3)) +
      .view (mat fun i => qs ((NL.R 4).map fun j => TH.getD j 0 * s.cd (Q.of (2 ^ i)) (4 + j))) (kpT s z w 0) +
      dgt (P 0) (x 6) (x 7) * dgt (P 1) (x 4) (x 5) * (dgt (P 2) (x 2) (x 3) * dgt (P 3) (x 0) (x 1)) * (dgt z.M.P (x 8) (x 9) * ipk [fdT z (zzT s z), fdT z ((zzT s z).drop 1024)] [1, x 10]) +
      ipk ((NL.R ((s.rho + 15) / 16)).map fun j => ipk (bt xf 0 4) ((ypT s z).drop (16 * j))) (bt xf 4 8) * (fdT z (syT s w) + ipk (sqT s w) ((kaT s z).map (fdT z)))) := rfl
end
variable {Msg Cell : Type} [Fintype Cell] {C : Cx Msg Cell} (h : s.Sh) {z : FT} {w : LV}
include h
omit h in
theorem gR' (v : LV) (a n b i) (p) [Decidable p] : g ((NL.R n).map (fun k => g v (a + k)) ++ if p then v.drop b else []) i = if i < n then g v (a + i) else if p then g v (b + (i - n)) else 0 := by
  split_ifs with x y y <;> simp [g, NL.R, List.getElem?_append, *]
theorem nums : ((36 ≤ s.CLB ∧ s.CLB ≤ 39) ∧ (s.cb = 0 ∧ s.CX = s.CLB ∨ s.cb = 1 ∧ s.CX = s.CLB * 2)) ∧ s.CS = 10 ∧ s.CX + 7 ≤ s.CK / 2 :=
  ⟨⟨h.num.2.1.2, (Nat.le_one_iff_eq_zero_or_eq_one.1 h.num.1.2.2).imp (fun e => by simp [NL.CX, e]) fun e => by simp [NL.CX, e]⟩, by simp [NL.CS, h.md], by simp [NL.CK, NL.CS, h.md]; omega⟩
theorem ce_D {u} (l : u < s.CX + 3) : C.D ((ceT s w).getD u 0) = dK (C.dl w) (5 + u) := by
  rw [ceT, ga, (nums h).2.1, gR _ l, ← D_prs2, prs2, prs2, g_drop, g_drop, mul_add, add_assoc]
theorem ka_D {u} (l : u < s.CX + 7) : C.D ((KAT s z).getD u 0) = dK (C.dl (z.hd.drop 4)) u := by rw [KAT, ga, gR _ (l.trans_le (nums h).2.2), D_prs2]
theorem kp_D {u} (l : u < 3) : C.D (kpT s z w u) = kpV (C.dl (z.hd.drop 4)) (C.dl w) (s.CX + u) := by
  rw [kpT, (nums h).2.1, D_ipk _ _ 5 ((min_le_left _ _).trans (lR _ _).le)]
  exact sum_congr rfl fun a o => by have o := mem_range.mp o; rw [gR _ o, D_prs2, g_drop, ← ga, ka_D h (by omega)]
theorem crf_D {v0 l U o} (r : C.RRs s.MU v0 l U o) (T v : LV) : C.D (s.crf (T.take (8 * s.CLB + 4)) U v) =
    ∑ y ∈ range (2 ^ s.cb) ×ˢ range 320, (if (row s.cb s.CLB y.1 y.2).isSome then wt rad.L o.1 y.1 * C.D (g T y.2) else 0) * C.D (g v ((row s.cb s.CLB y.1 y.2).getD 0)) := by
  obtain ⟨o, _⟩ := o; obtain ⟨e, -, -, k⟩ := r; obtain ⟨⟨n, c⟩, -⟩ := nums h
  have t : ∀ i, C.D (g (T.take (8 * s.CLB + 4)) i) = if i < 8 * s.CLB + 4 then C.D (g T i) else 0 := fun i => by split <;> simp [g, List.getElem?_take, *]
  unfold NL.MU at e; dsimp only at e k ⊢; rw [sum_product]; split_ifs at e with w
  · cases List.map_eq_nil_iff.1 e; cases k
    rw [NL.crf, D_ipk _ _ 320 (by simp; omega), w, pow_zero, sum_range_one]; swap; nofun
    refine sum_congr rfl fun i _ => ?_
    rw [t, show row 0 s.CLB 0 i = if i < 8 * s.CLB + 4 then some i else none by unfold row; split_ifs <;> first | omega | rfl | (congr 1; omega)]; split <;> simp [wt]
  · match o, e, U, k with
    | [(_, x)], rfl, _, .cons k .nil =>
      rw [NL.crf, D_ipk _ _ _ ((min_le_left _ _).trans (lR _ _).le)]
      refine sum_congr rfl fun u m => ?_
      have m := mem_range.1 m
      rw [gR _ m, D_ipk _ _ 320 (by simp; omega), sum_mul, (k.2.2 u m).1]
      refine sum_congr rfl fun i _ => ?_
      rw [t, gR']; simp only [row, wt, Nat.mod_eq_of_lt m, show s.CLB * 2 ^ s.cb = s.CX from rfl]
      by_cases a : i < 8 * s.CLB; simp only [a, show i < 8 * s.CLB + 4 by omega, if_true, Option.isSome_some, Option.getD_some]; ring
      by_cases b : u = 0 <;> by_cases d : i < 8 * s.CLB + 4 <;> simp only [a, b, d, if_true, if_false, and_self, and_false, false_and, Option.isSome_some, Option.isSome_none, Option.getD_some, Bool.false_eq_true, D_0] <;> ring
theorem unsl {ι} (F : LV → Tm) (I : Finset ι) (c : ι → Q) (ix : ι → ℕ) (f : ∀ v, C.D (F v) = ∑ k ∈ I, c k * C.D (g v (ix k))) :
    C.D (F (syT s w)) + C.D (ipk (sqT s w) ((kaT s z).map F)) = ∑ k ∈ I, c k * trunc (8 * s.CX + 4 + 16) (fun k => uV s (C.dl (z.hd.drop 4)) (C.dl w) (if k < 8 * s.CX + 4 then k else k + 4)) (ix k) := by
  obtain ⟨n1, n2, -⟩ := nums h
  have sq : ∀ m < 40, C.D (g (sqT s w) m) = vw (amv s (m % 8)) (dK (C.dl w) (m / 8)) := fun m l => by
    rw [← D_prs2, ← varr 64 _ (show m % 8 < 64 by omega), sqT, n2]; congr 1
    unfold amT; generalize Array.map _ _ = A; interval_cases m <;> rfl
  rw [kaT, List.map_map, n2, D_ipk _ _ 40 ((min_le_right _ _).trans (lR _ _).le), sum_congr rfl fun m o => by rw [gR _ (mem_range.mp o), Function.comp, f, mul_sum, sq m (mem_range.mp o)], f, sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [mul_left_comm _ (c k), ← mul_sum, ← mul_add, syT, trunc]; congr 1
  generalize ix k = j
  by_cases l : j < 8 * s.CX + 20
  · have e : kro s j = if j < 8 * s.CX + 4 then j else j + 4 := rfl
    have : kro s j < 8 * s.CX + 24 := by rw [e]; split_ifs <;> omega
    rw [if_pos l, ← e, gR _ l, varr _ _ (by omega), ce_D h (by omega), h.cb, uV]
    exact congrArg _ (sum_congr rfl fun m o => by have := mem_range.mp o; rw [gR _ l, amT, varr _ _ (by omega), ka_D h (by omega)])
  · simp [g, NL.R, l]
theorem s4_D {q} (l : q < 4) (t) : C.D (s.s4T q t) = TowerProofs.om cbQ (BitVec.toNat (C.D t) / 2 ^ (16 * q) % 2 ^ 16) := by
  rw [s4T, varr _ _ l, vw16 _ _ (by omega), om_low (Nat.mod_lt _ (by positivity)) (by norm_num), h.cb]
  exact sum_congr rfl fun b o => by rw [Nat.testBit_mod_two_pow, decide_eq_true (mem_range.mp o), Bool.true_and, Nat.testBit_div_two_pow, add_comm]; rfl
theorem pos_lt {i n} (l : i < s.t) (e : n < 2 ^ s.nb) : n + 2 ^ s.nb * i < 2 ^ 16 := by
  obtain ⟨_, -, -, k, -⟩ := h.cert; have := Nat.mul_le_mul_left (2 ^ s.nb) (Nat.succ_le_of_lt l); rw [Nat.mul_succ, mul_comm _ s.t] at this; omega
theorem x_D {i k n} (l : i < s.t ∧ k < 12) (e : n < 2 ^ s.nb ∧ ∀ b < s.nb, n.testBit b = (C.D (g z.g2.2 (6 + i / 4))).bit (16 * (i % 4) + b)) : C.D (g (xT s z i) k) = TowerProofs.om cbQ ((n + 2 ^ s.nb * i) / 2 ^ k) := by
  have := Nat.div_le_self (i * 2 ^ s.nb) (2 ^ k); have := pos_lt h l.1 e.1; have := mul_comm i (2 ^ s.nb); have := h.num.2.2.2.2.2.1
  rw [xT, gR _ l.2, D_add, D_con, varr _ _ (by omega), show s.dd + s.cf = s.nb from rfl, om_eq h.cb (by omega), ← om_k e.1 (by omega), show (12 * (i % 4) + k) / 12 = i % 4 by omega, show (12 * (i % 4) + k) % 12 = k by omega]
  simp only [ite_and]
  rw [vw16 (fun b => if b < s.nb then s.om (2 ^ b / 2 ^ k) else 0) _ (by omega), ← sum_subset (range_mono this) fun b _ o => by rw [if_neg (mt mem_range.mpr o), zero_mul]]
  exact congrArg (· + _) (sum_congr rfl fun b o => by
    have o := mem_range.mp o; rw [if_pos o, e.2 b o, om_eq h.cb ((Nat.div_le_self _ _).trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega)))])
omit h in
theorem prod_dig (X : ℕ → Q) : ∀ t < 2, ∀ i < 4, ∀ j < 4, ∀ k < 4, ∀ l < 4, ∀ m < 4, ∏ b ∈ range 11, (if (256 * i + (m + 4 * l + 16 * (k + 4 * j)) + 1024 * t).testBit b then X b else 1) =
    X 10 ^ t * (m2 (X 8) (X 9) i * (m2 (X 6) (X 7) j * (m2 (X 4) (X 5) k * (m2 (X 2) (X 3) l * m2 (X 0) (X 1) m)))) := fun t _ i _ j _ k _ l _ m _ => by
  generalize e : 256 * i + (m + 4 * l + 16 * (k + 4 * j)) + 1024 * t = n
  have p : ∀ b (c : Prop) [Decidable c], (n / 2 ^ b % 2 = 1 ↔ c) → (if n.testBit b then X b else 1) = if c then X b else 1 := fun b c _ y => if_congr (by rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, y]) rfl rfl
  simp only [prod_range_succ, prod_range_zero, m2]
  rw [p 0 (m % 2 = 1) (by omega), p 1 (m / 2 = 1) (by omega), p 2 (l % 2 = 1) (by omega), p 3 (l / 2 = 1) (by omega), p 4 (k % 2 = 1) (by omega), p 5 (k / 2 = 1) (by omega), p 6 (j % 2 = 1) (by omega),
    p 7 (j / 2 = 1) (by omega), p 8 (i % 2 = 1) (by omega), p 9 (i / 2 = 1) (by omega), p 10 (t = 1) (by omega), show X 10 ^ t = if t = 1 then X 10 else 1 by interval_cases t <;> simp]; ring
omit h in
theorem pow_bits (y : Q) : ∀ n c, c < 2 ^ n → y ^ c = ∏ b ∈ range n, if c.testBit b then y ^ 2 ^ b else 1
  | 0, c, l => by obtain rfl : c = 0 := by omega
                  simp
  | n + 1, c, l => by
    rw [prod_range_succ', ← Nat.div_add_mod c 2, pow_add, pow_mul, pow_bits (y ^ 2) n _ (by omega), Nat.div_add_mod]
    exact congrArg₂ _ (prod_congr rfl fun b _ => by rw [Nat.testBit_succ, ← pow_mul, ← pow_succ']) (by rcases Nat.mod_two_eq_zero_or_one c with e | e <;> simp [e])
omit h in
theorem SealedDecoders.five {v l M N o} (r : C.RRs [4, 4, 4, 4, 4] v l (M :: N) o) : ∃ a b c d m x y z u, N = [a, b, c, d] ∧ o.1 = [(4, m), (4, x), (4, y), (4, z), (4, u)] ∧
    C.RL1 M (4, m) ∧ C.RL1 a (4, x) ∧ C.RL1 b (4, y) ∧ C.RL1 c (4, z) ∧ C.RL1 d (4, u) := by
  obtain ⟨o, _⟩ := o; obtain ⟨a, -, -, b⟩ := r; dsimp only at a b ⊢
  match o, a, N, b with
  | [(_, _), (_, _), (_, _), (_, _), (_, _)], rfl, _, .cons h0 (.cons h1 (.cons h2 (.cons h3 (.cons h4 .nil)))) => exact ⟨_, _, _, _, _, _, _, _, _, rfl, rfl, h0, h1, h2, h3, h4⟩
omit h in
theorem cr_D {v l L o} (r : C.RRs [5, 4, 4, 4] v l L o) (F : ℕ → Q) : ∑ y ∈ range 320, wt rad.L o.1 y * F (a5 y) = ∑ k ∈ range 320, C.D (g (t4 (L.map (·.L))) k) * F k := by
  obtain ⟨o, _⟩ := o; obtain ⟨a, -, -, b⟩ := r; dsimp only at a b ⊢
  match o, a, L, b with
  | [(_, _), (_, _), (_, _), (_, _)], rfl, [a, b, c, d], .cons h0 (.cons h1 (.cons h2 (.cons h3 .nil))) =>
    have l : (tn c.L d.L).length = 4 * 4 := by rw [tn_len, h2.1, h3.1]
    refine Eq.trans (b := ∑ y ∈ range (5 * (4 * (4 * (4 * 1)))), _) rfl (Eq.trans ?_ (tn_sum _ _ (4 * 5) l F).symm)
    rw [show (List.map (·.L) [a, b, c, d]).getD 1 [] = b.L from rfl, tn_sum _ _ _ h1.1]; simp only [wt_sum, sum_range_one, wt.eq_1, one_mul, tn_sum _ _ _ h3.1]
    exact sum_congr rfl fun i x => congrArg₂ _ (h0.2.2 i (mem_range.mp x)).1.symm (S4c (fun d k => (h1.2.2 d k).1.symm) fun _ _ => S4c (fun d k => (h2.2.2 d k).1.symm) fun _ _ =>
      S4c (fun d k => (h3.2.2 d k).1.symm) fun _ _ => congrArg F (by have := mem_range.mp x; unfold a5; omega))
omit h in
theorem uh_D {v A B o} (r : C.RRs [4, 4] v [] [A, B] o) {p} (l : p < 2 ^ 32) {x : ℕ → Tm} (e : ∀ k < 4, C.D (x k) = TowerProofs.om cbQ (p / 2 ^ k)) :
    (cmb XP 16 fun i => ∑ j ∈ range 16, if j &&& i = 0 then wt rad.L o.1 (sw j) else 0).eval (TowerProofs.om cbQ p) =
      C.D (dgt [sm B.L, g B.L 0 + g B.L 2, g B.L 0 + g B.L 1, g B.L 0] (x 0) (x 1) * dgt [sm A.L, g A.L 0 + g A.L 2, g A.L 0 + g A.L 1, g A.L 0] (x 2) (x 3)) := by
  obtain ⟨o, _⟩ := o; obtain ⟨a, -, -, b⟩ := r; dsimp only at a b ⊢
  match o, a, b with
  | [(_, _), (_, _)], rfl, .cons h0 (.cons h1 .nil) =>
    rw [cmb, Polynomial.eval_finset_sum, sum_congr rfl fun i o => by rw [Polynomial.eval_mul, Polynomial.eval_C, XP_om cantorQ 4 i (mem_range.mp o) p l, prod_congr rfl fun b o => by rw [← e b (mem_range.mp o)],
      sum_congr rfl fun j o => by have := mem_range.mp o; rw [wt, wt, wt, ← (h0.2.2 _ (Nat.mod_lt _ (by norm_num))).1, ← (h1.2.2 _ (Nat.mod_lt _ (by norm_num))).1]]]
    obtain ⟨_, _, _, _, ea⟩ := List.length_eq_four.mp h0.1; obtain ⟨_, _, _, _, eb⟩ := List.length_eq_four.mp h1.1
    simp [ea, eb, sum_range_succ, prod_range_succ, sw, dgt, g, Nat.testBit_eq_decide_div_mod_eq]; ring
omit h in
set_option maxHeartbeats 800000 in
theorem bt4 {X : LV} (lx : X.length = 12) : ∀ a, a = 0 ∨ a = 4 → (bt (X.map ([1, ·])) a (a + 4)).length = 16 ∧ ∀ i < 16, C.D (g (bt (X.map ([1, ·])) a (a + 4)) i) = ∏ b ∈ range 4, if i.testBit b then C.D (g X (a + b)) else 1 := by
  iterate 12 (obtain _ | ⟨_, X⟩ := X; · cases lx)
  rintro _ (rfl | rfl) <;> refine ⟨rfl, fun i k => ?_⟩ <;> interval_cases i <;> simp [bt, btF, tn, g, prod_range_succ, Nat.testBit_eq_decide_div_mod_eq] <;> ring
omit h in
theorem bt3 {a b c : Tm} (x : C.D b = C.D a ^ 2) (y : C.D c = C.D a ^ 4) : ∀ i < 8, C.D (g (bt [[1, a], [1, b], [1, c]] 0 3) i) = C.D a ^ i := fun i k => by
  rw [show bt [[1, a], [1, b], [1, c]] 0 3 = tn (tn [1, c] [1, b]) [1, a] from rfl]; interval_cases i <;> simp [tn, g, x, y] <;> ring
omit h in
theorem four (A B : Bool × ℕ → Q) {a a' b b' c d} (h1 : A (true, 0) = a) (h2 : A (true, 1) = a') (h3 : B (true, 0) = b) (h4 : B (true, 1) = b') (h5 : A (false, 0) = c) (h6 : B (false, 0) = d) (h7 : A (false, 1) = 0) :
    ∑ y ∈ univ ×ˢ range 2, A y * B y = a * b + a' * b' + c * d := by simp [sum_product, sum_range_succ, *]
attribute [local irreducible] syT sqT kaT kpT ceT xT zzT ypT s5 zv TowerField.io S4 m2 bt fdT ipk NL.crf dgt uV mV TH in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
theorem h3 (ci : CiOK s) (π pm inst ρ K) : H3 π s pm inst (dUK h.cb K) (d0K h.cb K) ρ K := by
  intro z W sd gm c0 m2' c v l oL oU v' oA o cs b0 b1 _ eK g1 ln hs rL rU rA hz g2 r5 lW hW ck fin P w x
  obtain ⟨n1, n2, -⟩ := nums h; obtain ⟨nq, hq, q2⟩ : ∃ n, (8 * s.CX + 20 + 255) / 256 = n ∧ (n = 2 ∨ n = 3) := ⟨_, rfl, by omega⟩
  obtain ⟨-, -, kd, rho, t, nb, -, r2, -⟩ := h.num
  generalize hC : cx π ρ = C at *
  obtain ⟨N0', N1, N2, N3, m, a, b, d, e, eN, eo, r⟩ := SealedDecoders.five r5
  have fd : ∀ v, C.D (fdT z v) = ∑ k ∈ range 1024, wt rad.L o.1 k * C.D (g v (s5 k)) := fun v => by rw [fdT, eN, eo]; exact fold_D r v
  have w0 : ∀ i < 8, w i = C.D (co z.g2 i) := fun i k => hC ▸ g2.co k
  have ga' : ∀ (y : Tm) n (u : Tm) j, j ≤ n → C.D (g ((List.range n).scanl (fun x _ => x * y) u) j) = C.D u * C.D y ^ j := fun y n u j k => by
    rw [← List.length_range (n := n)] at k; generalize List.range n = L at k
    induction L generalizing u j with
    | nil => obtain rfl : j = 0 := by simpa using k
             simp [g]
    | cons _ L ih => rw [List.scanl_cons]; cases j with | zero => simp [g] | succ j => exact (ih _ j (by simpa using k)).trans (by rw [D_mul]; ring)
  rw [D_sm, List.map_cons, List.sum_cons, CharTwo.add_eq_zero, D_ipk _ _ s.t (by simp [lW]), sum_range] at fin
  refine (r5.2.1.trans ((zero_add _).trans fin.symm)).trans (Eq.trans (sum_congr rfl fun (j : Fin s.t) _ => ?_) (sum_add_distrib.trans (congrArg _ (sum_product _ _ _).symm)))
  have c1 := ck j j.2; obtain ⟨-, eW⟩ := hW j
  rw [show g (W.zipIdx.map fun x => (s.qT z x.1 x.2).2) j = (s.qT z (W.getD j []) j).2 by simp [g, lW], gaT, NL.R, ga' _ _ _ _ (by omega), ← pow_succ', ← w0 0 (by norm_num)]
  generalize W.getD j [] = y at c1 eW ⊢
  obtain ⟨n, hn, ex⟩ : ∃ n, (n < 2 ^ s.nb ∧ ∀ b < s.nb, n.testBit b = (C.D (g z.g2.2 (6 + j / 4))).bit (16 * (j % 4) + b)) ∧ algebraMap F16 Q (x j) = TowerProofs.om cbQ (n + 2 ^ s.nb * j) := ⟨_, ⟨Nat.ofBits_lt_two_pow _, fun b k => by
    have u := fun i (k : i < 25) => hC ▸ g2.ln ⟨i, k⟩
    rw [Nat.testBit_ofBits_lt _ _ k]; dsimp only [Fin.ofNat] at u ⊢
    rw [w0 _ (by omega), NL.co, prs2, pk, D_add, D_sc, u _ (by omega), u _ (by omega), u _ (by omega), sh64, KeccakPrograms.e, SlotProgramsModel.q2_add, KeccakPrograms.e]
    simp only [Q.bit, SlotProgramsModel.q2, BitVec.getLsbD_append, BitVec.ofNat_eq_ofNat, BitVec.xor_zero, BitVec.zero_xor]
    rw [if_pos (c := 16 * (j.1 % 4) + b < 64) (by omega)]; split_ifs <;> exact congrArg₂ _ (congrArg c.1 (Fin.ext (by dsimp only; omega))) (by omega)⟩, rfl⟩
  have hx := fun k (u : k < 12) => x_D h (C := C) ⟨j.2, u⟩ hn
  have lp : n + 2 ^ s.nb * j < 2 ^ 32 := (pos_lt h j.2 hn.1).trans (by norm_num)
  generalize n + 2 ^ s.nb * j = p at ex hx lp
  have xp : ∀ k i, i < 2 ^ k → algebraMap F16 Q ((XP i).eval (x j)) = ∏ b ∈ range k, if i.testBit b then TowerProofs.om cbQ (p / 2 ^ b) else 1 := fun k i u => by
    rw [← XP_om cantorQ k i u p lp, ← ex, ← XP_map (algebraMap F16 Q), Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
  have dU : ∀ i, algebraMap F16 Q (trunc (8 * s.CX + 4 + 16) (dUK h.cb K (cs j)) i) = trunc (8 * s.CX + 4 + 16) (fun k => uV s (C.dl (z.hd.drop 4)) (C.dl y) (if k < 8 * s.CX + 4 then k else k + 4)) i := fun i => by
    rw [← eK, eW]; unfold trunc; split; exacts [rfl, map_zero _]
  have sh := fun k => (om_shift cantorQ ((Nat.div_le_self p (2 ^ k)).trans_lt lp)).trans (congrArg _ ((Nat.div_div_eq_div_mul ..).trans (congrArg _ (pow_succ 2 k).symm)))
  rw [qT_eq] at c1 ⊢
  simp only [D_add, D_mul (_ + _), h.cb, vmat, D_mul z.b, D_mul (fr _ _), D_fr, ce_D h (show s.CX + 1 < s.CX + 3 by omega), ce_D h (show s.CX + 2 < s.CX + 3 by omega), kp_D h (show 1 < 3 by omega), kp_D h (show 2 < 3 by omega), ← cell_sum ci] at c1
  rw [add_assoc _ (C.D (ipk (sqT ..) _)), add_comm (C.D (ipk (sqT ..) _)), unsl h _ _ _ _ (crf_D h rU _), ← uh_D rA lp fun k u => hx k (by omega), CharTwo.add_eq_zero, D_ipk (caT s z j) _ 8 (by rw [caT, lR]; omega),
    sum_congr rfl (s₁ := range 8) (g := fun i => C.D (g (caT s z j) i) * C.D z.ze ^ i) fun i u => congrArg _ (by have := mem_range.mp u; interval_cases i <;> simp [g, List.range'] <;> ring), mul_comm] at c1
  have es : algebraMap F16 Q (P.es oA.1 ((N0 π s pm inst).co oL.1 oU.1 (C.D z.b)) (C.D z.ze) (x j) (cs j)) = C.D (ipk (caT s z j) (bt [[1, g (xT s z j) 4], [1, g (xT s z j) 4 + g (xT s z j) 5], [1, g (xT s z j) 4 + g (xT s z j) 6]] 0 3)) := by
    rw [SP.es, map_sum, D_ipk (caT s z j) _ 8 (by rw [caT, lR]; omega), sum_range]
    refine sum_congr rfl fun i _ => (map_mul _ _ _).trans (congrArg₂ _ (crd_uniq hz (a := fun i => C.D (g (caT s z j) i)) (fun i u => by rw [caT, gR _ u, s4_D h (by omega)]; exact om16 cantorQ (Nat.mod_lt _ (by positivity))) (Eq.trans ?_ c1) i) ?_)
    · refine congrArg₂ _ (by rw [ex, SP.uh, show P.BK = XP from funext fun _ => XP_map _ _]; rfl) ?_
      refine ((sum_congr rfl fun (i : Fin (8 * s.CX + 4 + 16)) _ => congrArg _ ((congrArg _ (if_pos i.2).symm).trans (dU i))).trans (sum_range fun i => (N0 π s pm inst).co oL.1 oU.1 (C.D z.b) i * trunc (8 * s.CX + 4 + 16) _ i).symm).trans ?_
      generalize uV s _ _ = U
      have dp := fun {ι} (I : Finset ι) co pl => dot_push I co pl (8 * s.CX + 4 + 16) (trunc (8 * s.CX + 4 + 16) fun k => U (if k < 8 * s.CX + 4 then k else k + 4))
      simp only [TowerProofs.dot] at dp
      show ∑ i ∈ range (8 * s.CX + 4 + 16), _ = _
      simp only [TowerProofs.NL.co, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, dp, N0, nlQ, sum_product, Option.elim_some, show s.CLB * 2 ^ s.cb = s.CX from rfl]
      rw [add_assoc, add_comm]
      refine congrArg₂ _ (congrArg₂ _ (congrArg _ (sum_congr rfl fun i u => ?_)) (congrArg₂ _ rfl (sum_congr rfl fun i u => ?_)))
        (sum_congr rfl fun i u => (congrArg _ (cr_D rL fun k => (row s.cb s.CLB i k).elim 0 (trunc (8 * s.CX + 4 + 16) (trunc (8 * s.CX + 4 + 16) fun k => U (if k < 8 * s.CX + 4 then k else k + 4))))).trans ?_) <;> have := mem_range.mp u
      · rw [trunc, trunc, if_pos (by omega), if_pos (by omega), if_neg (by omega)]; congr 2; omega
      · rw [trunc, trunc, if_pos (by omega), if_pos (by omega), if_neg (by omega)]; congr 2; omega
      · rw [mul_sum]; refine sum_congr rfl fun k _ => ?_
        cases row s.cb s.CLB i k; simp
        simp only [Option.elim_some, Option.isSome_some, if_true, Option.getD_some, trunc, mul_assoc]; split <;> rfl
    · have tt : ∀ y : Q, (y * y + y) * (y * y + y) + (y * y + y) = y ^ 4 + y := fun y => by linear_combination (y ^ 3 + y ^ 2) * two0 (K := Q)
      have y4 : algebraMap F16 Q (x j ^ 16 + x j) = C.D (g (xT s z j) 4) := by
        rw [hx 4 (by omega), ← sh 3, ← sh 2, tt, ← sh 1, ← sh 0, tt, pow_zero, Nat.div_one, map_add, map_pow, ex]
        generalize TowerProofs.om cbQ p = y; linear_combination (-(2 * y ^ 13 + 3 * y ^ 10 + 2 * y ^ 7 + y ^ 4)) * two0 (K := Q)
      have y5 := (hx 5 (by omega)).trans (sh 4).symm; have y6 := (hx 6 (by omega)).trans (sh 5).symm
      rw [← sh 4] at y6; rw [← hx 4 (by omega)] at y5 y6
      rw [map_pow, y4]; generalize g (xT s z j) 4 = X4, g (xT s z j) 5 = X5, g (xT s z j) 6 = X6 at y5 y6
      have a2 : C.D X4 + C.D X5 = C.D X4 ^ 2 := by rw [y5]; linear_combination C.D X4 * two0 (K := Q)
      have a4 : C.D X4 + C.D X6 = C.D X4 ^ 4 := by rw [y6, tt]; linear_combination C.D X4 * two0 (K := Q)
      exact (bt3 ((D_add _ _).trans a2) ((D_add _ _).trans a4) i i.2).symm
  have dg := fun {q t} (u : C.RL1 q (4, t)) => dgt_D u
  have T1 : ∀ t < 2, TowerProofs.dot 1024 (wt rad.P o.1) (P.pu sd (w 0) x (j, true, t)) = w 0 ^ (j.1 + 1) * C.D (g (xT s z j) 10) ^ t * (C.D (dgt z.M.P (g (xT s z j) 8) (g (xT s z j) 9)) * (C.D (dgt N0'.P (g (xT s z j) 6) (g (xT s z j) 7)) *
      (C.D (dgt N1.P (g (xT s z j) 4) (g (xT s z j) 5)) * (C.D (dgt N2.P (g (xT s z j) 2) (g (xT s z j) 3)) * C.D (dgt N3.P (g (xT s z j) 0) (g (xT s z j) 1)))))) := fun t u => by
    rw [(dg r.1 ..).1, (dg r.2.1 ..).1, (dg r.2.2.1 ..).1, (dg r.2.2.2.1 ..).1, (dg r.2.2.2.2 ..).1, ← five_prod, eo]
    exact (five _ _ _ _ _ _ fun i => w 0 ^ (j.1 + 1) * algebraMap F16 Q ((XP (i + 1024 * t)).eval (x j))).trans (S4c (fun _ _ => rfl) fun i k1 => S4c (fun _ _ => rfl) fun _ k2 => S4c (fun _ _ => rfl) fun _ k3 => S4c (fun _ _ => rfl) fun _ k4 =>
      S4c (fun _ _ => rfl) fun _ k5 => by rw [xp 11 _ (by omega), prod_congr rfl fun b o => by rw [← hx b (by have := mem_range.mp o; omega)], prod_dig (fun b => C.D (g (xT s z j) b)) t u _ k1 _ k2 _ k3 _ k4 _ k5, mul_assoc])
  have T2 : ∀ t, TowerProofs.dot 1024 (wt rad.L o.1) (P.wi gm m2' cs (j, true, t)) = C.D (fdT z ((zzT s z).drop (1024 * t))) := fun t => by
    rw [fd]; refine sum_congr rfl fun i _ => congrArg _ ?_
    show trunc (16 * s.HH + s.r1) (fun i => TowerField.io thQ (KeccakPrograms.lo (gm.getD i 0))) (s5 i + 1024 * t) + Q.of 2 * algebraMap F16 Q (trunc (16 * s.HH + 127) (dF m2') (s5 i + 1024 * t)) = _
    rw [g_drop, add_comm (1024 * t), zzT, show s.kd + s.rho - 1 = 16 * s.HH + s.r1 by omega, kd]; generalize s5 i + 1024 * t = k
    have pre : ∀ {L b y m c}, Got (π := π) ρ L b y m c → ∀ i < L, m.getD i 0 = C.D (g y.1 i) := fun q i u => by
      obtain ⟨r, rfl⟩ := q.msg; rw [hC, List.getD_append _ _ _ _ (by rw [dl_len, q.len]; exact u), D_g]
    by_cases u' : k < max (16 * s.HH + s.r1) (16 * s.HH + 127)
    · rw [gR _ u', D_add, trunc, trunc]; refine congrArg₂ _ ?_ ?_ <;> split_ifs with u
      · obtain ⟨a, ea⟩ := ln (C.D (g z.gl.1 k)) (by rw [D_g, List.getD_eq_getElem _ _ (by rw [dl_len, g1.len]; exact u)]; exact List.getElem_mem _)
        rw [vm_e (by norm_num) ea, pre g1 k u, ea, KeccakPrograms.e, show KeccakPrograms.lo (SlotProgramsModel.q2 a 0) = a from SlotProgramsModel.lo_q2 .., pow_zero, pow_one]
      exacts [rfl, by rw [D_sc, s4_D h (by omega), ga, ← pre g2 _ (by omega)]; rfl, by simp]
    · rw [trunc, trunc, if_neg (by omega), if_neg (by omega), g, List.getD_eq_default _ _ (by rw [lR]; omega)]; simp
  have pu : ∀ t i, P.pu sd (w 0) x (j, false, t) i = w 0 ^ (j.1 + 1) * if s5 i + 1024 * t < 256 * nq then zv XP (fun a : Sd => TowerField.io thQ (.ofFin a)) sd (s5 i + 1024 * t) (x j) else 0 := fun t i => by
    have zm : ∀ i, P.zm i = true ↔ i < 256 * nq := fun i => by dsimp only [P, P0, spQ]; rw [decide_eq_true_eq]; omega
    unfold SP.pu; dsimp only; rw [if_neg Bool.false_ne_true, if_congr (zm _) rfl rfl]; rfl
  have T3 : TowerProofs.dot 1024 (wt rad.P o.1) (P.pu sd (w 0) x (j, false, 0)) = w 0 ^ (j.1 + 1) * C.D (ipk ((NL.R ((s.rho + 15) / 16)).map fun i => ipk (bt ((xT s z j).map ([1, ·])) 0 4) ((ypT s z).drop (16 * i))) (bt ((xT s z j).map ([1, ·])) 4 8)) := by
    have lx : (xT s z j).length = 12 := by rw [xT, lR]
    have bq := bt4 (C := C) lx
    rw [D_ipk ((NL.R ((s.rho + 15) / 16)).map _) _ _ ((min_le_left _ _).trans (lR _ _).le), sum_congr rfl (g := fun i => ∑ k ∈ range 16, algebraMap F16 Q ((XP (k + 16 * i)).eval (x j)) * C.D (g (ypT s z) (k + 16 * i))) fun i u => by
      have u := mem_range.mp u
      rw [gR _ u, D_ipk _ _ 16 ((min_le_left _ _).trans (bq 0 (.inl rfl)).1.le), sum_mul, (bq 4 (.inr rfl)).2 i (by omega)]
      refine sum_congr rfl fun k q => ?_
      have q := mem_range.mp q
      rw [(bq 0 (.inl rfl)).2 k q, g_drop, add_comm (16 * i), mul_right_comm, xp (4 + 4) _ (by omega), prod_range_add, add_comm k]
      exact congrArg (· * _) (congrArg₂ _ (prod_congr rfl fun b o => by have o := mem_range.mp o; rw [zero_add, hx b (by omega), show 16 * i = 2 ^ 4 * i from rfl, Nat.testBit_two_pow_mul_add _ q, if_pos o])
        (prod_congr rfl fun b o => by have o := mem_range.mp o; rw [hx _ (by omega), show 16 * i = 2 ^ 4 * i from rfl, Nat.testBit_two_pow_mul_add _ q, if_neg (c := 4 + b < 4) (by omega), Nat.add_sub_cancel_left])),
      show ∑ i ∈ range ((s.rho + 15) / 16), ∑ k ∈ range 16, _ = _ from (sum_split 16 _ fun q => algebraMap F16 Q ((XP q).eval (x j)) * C.D (g (ypT s z) q)).symm, ← sum_subset (range_mono (show s.r1 + 1 ≤ 16 * ((s.rho + 15) / 16) by omega)) fun q _ u => by rw [g, List.getD_eq_default _ _ (by rw [ypT, lR]; have := mt mem_range.mpr u; omega)]; simp, sum_range, mul_sum]
    refine Eq.trans (b := ∑ q : Fin (s.r1 + 1), TowerProofs.dot 1024 (wt rad.P o.1) fun i => (fun i => w 0 ^ (j.1 + 1) * (TowerField.io thQ (.ofFin (sd q).1) * algebraMap F16 Q ((XP q.1).eval (x j))) * if i < 256 * nq then TowerField.io thQ (.ofFin (sd q).2) ^ i else 0) (s5 i)) ?_ (sum_congr rfl fun q _ => ?_)
    · simp only [TowerProofs.dot]; rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
      simp only [pu, mul_zero 1024, add_zero, zv]; split_ifs; exacts [by simp only [mul_sum]; exact sum_congr rfl fun _ _ => by ring, by simp]
    · have vq := fun n u => vm_e (C := C) (n := n) u (hs q).2
      rw [ypT, gR _ (q.2.trans_eq rho.symm), hq, eN, eo]
      refine (five _ _ _ _ _ _ fun i => w 0 ^ (j.1 + 1) * (TowerField.io thQ (.ofFin (sd q).1) * algebraMap F16 Q ((XP q.1).eval (x j))) * if i < 256 * nq then TowerField.io thQ (.ofFin (sd q).2) ^ i else 0).trans ?_
      simp only [List.map_cons, List.getD_cons_zero, List.getD_cons_succ, D_mul, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, Nat.reduceDiv, (dg r.1 ..).2 nq q2, (dg r.2.1 ..).1, (dg r.2.2.1 ..).1, (dg r.2.2.2.1 ..).1, (dg r.2.2.2.2 ..).1,
        vm_e (by norm_num : 0 < 10) (hs q).1]
      simp (disch := omega) only [vq]
      generalize TowerField.io thQ (.ofFin (sd q).2) = Y
      refine Eq.trans (S4c (fun _ _ => rfl) fun i k1 => S4c (fun _ _ => rfl) fun _ k2 => S4c (fun _ _ => rfl) fun _ k3 => S4c (fun _ _ => rfl) fun _ k4 => S4c (fun _ _ => rfl) fun _ k5 => congrArg _ ?_)
        ((five_prod (A := fun d => if d < nq then m2 (Y ^ 2 ^ 8) (Y ^ 2 ^ 9) d else 0) (B := m2 (Y ^ 2 ^ 6) (Y ^ 2 ^ 7)) (C := m2 (Y ^ 2 ^ 4) (Y ^ 2 ^ 5)) (D := m2 (Y ^ 2 ^ 2) (Y ^ 2 ^ 3)) (E := m2 (Y ^ 2 ^ 0) (Y ^ 2 ^ 1)) _).trans (by rw [pow_zero 2, pow_one (TowerField.io _ _)]; ac_rfl))
      by_cases k : i < nq
      · rw [if_pos (by omega), if_pos k, pow_bits Y 11 _ (by omega)]; exact (prod_dig (fun b => Y ^ 2 ^ b) 0 two_pos _ k1 _ k2 _ k3 _ k4 _ k5).trans (by rw [pow_zero, one_mul])
      · rw [if_neg (by omega), if_neg k, zero_mul]
  have T4 : TowerProofs.dot 1024 (wt rad.P o.1) (P.pu sd (w 0) x (j, false, 1)) = 0 := sum_eq_zero fun i _ => by
    rw [pu, if_neg (by omega), mul_zero, mul_zero]
  have T5 : TowerProofs.dot 1024 (wt rad.L o.1) (P.wi gm m2' cs (j, false, 0)) = C.D (fdT z (syT s y)) + C.D (ipk (sqT s y) ((kaT s z).map (fdT z))) := by
    rw [unsl h _ _ _ _ fd]; refine sum_congr rfl fun i _ => congrArg _ ?_
    unfold SP.wi; dsimp only; rw [if_neg Bool.false_ne_true, mul_zero, add_zero]; exact dU _
  have eR : rad = P.R := by dsimp only [P, P0, spQ]
  rewrite [eR] at T1 T2 T3 T4 T5
  have TT := four (fun y => TowerProofs.dot 1024 (wt P.R.P o.1) (P.pu sd (w 0) x (j, y))) (fun y => TowerProofs.dot 1024 (wt P.R.L o.1) (P.wi gm m2' cs (j, y))) (T1 0 two_pos) (T1 1 one_lt_two) (T2 0) (T2 1) T3 T5 T4
  refine Eq.trans ?_ (congrArg (HAdd.hAdd _) TT).symm
  rewrite [es, show P.d0 (cs j) = mV s (C.dl (z.hd.drop 4)) (C.dl y) by rw [← eK, eW]; simp only [P, P0, spQ, d0K], show P.χ = Q.of 2 by dsimp only [P, P0, spQ]]
  simp only [sum_range_succ _ 1, sum_range_one, D_add, D_mul, D_sc, vmat, h.cb, eN, add_zero, ce_D h (show s.CX < s.CX + 3 by omega), kp_D h (show 0 < 3 by omega), mV,
    D_ipk [_, _] _ 2 (min_le_left _ _), List.map_cons, List.getD_cons_zero, List.getD_cons_succ, show ∀ a b : Tm, g [a, b] 0 = a ∧ g [a, b] 1 = b from fun _ _ => ⟨rfl, rfl⟩, D_1, mul_zero, List.drop_zero, mul_one]
  ring
#print axioms h3
end TowerProofs.ReferenceVerifier.GeneratorTree
