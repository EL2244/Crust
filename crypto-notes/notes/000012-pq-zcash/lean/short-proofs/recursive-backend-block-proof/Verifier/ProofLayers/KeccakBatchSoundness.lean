import Verifier.ProofLayers.KeccakLayerForms
/-! The batch of KeccakLayerWeights' shape as TerminalLayers.FG; its relation gives true Keccak-f calls. -/
set_option linter.deprecated false
namespace TerminalVerifier.KeccakLayerWeights
open Finset SampledLists.BuiltInstances SampledLists.TerminalLayers TowerProofs.KeccakPerm
def Eq16 (x y : ℕ → Z2) : Prop := ∀ p < 1600, x p = y p
def rcb (r p : ℕ) : Z2 := if rc[r]!.toNat.testBit p then 1 else 0
def rnd (r : ℕ) (x : ℕ → Z2) (p : ℕ) : Z2 := gateB chi (lN.adj x) p + rcb r p
def rnds (r : ℕ) (x : ℕ → Z2) : ℕ → ℕ → Z2
  | 0 => x
  | n + 1 => rnd (r + n) (rnds r x n)
theorem rnd_congr {x y} (h : Eq16 x y) (r) : rnd r x = rnd r y := by
  have : lN.adj x = lN.adj y := funext fun i => sum_congr rfl fun j _ => by
    by_cases e : j < 1600
    · rw [h j e]
    · rw [show lN.f δ j = 0 from if_neg e]; simp
  funext p; rw [rnd, rnd, this]
theorem rnds_congr {x y} (h : Eq16 x y) (r) : ∀ n, Eq16 (rnds r x n) (rnds r y n)
  | 0 => h
  | n + 1 => fun p _ => congrFun (rnd_congr (rnds_congr h r n) _) p
theorem rnds_add (r x m) : ∀ n, rnds r x (m + n) = rnds (r + m) (rnds r x m) n
  | 0 => rfl
  | n + 1 => by rw [← add_assoc, rnds, rnds, rnds_add r x m n, add_assoc]
def bo (a : Z2) : Bool := a = 1
def lanes (x : ℕ → Z2) (l : List TowerField.K) : Prop := Rep (fun j z => bo (x (64 * j + z))) l
theorem rnd_rep {x l} (h : lanes x l) (r) : lanes (rnd r x) (TowerProofs.KeccakPerm.chi rc[r]!.toNat (lin l)) := fun j a z b => by
  rw [← lay_rep h _ j a z b, layB]
  have m := @linB_map Z2 Bool _ ⟨xor⟩ bo (by decide) fun j z => x (64 * j + z)
  have n : ∀ d, nx j d < 25 := fun d => by unfold nx; omega
  have e : ∀ d, pos ((xo (64 * j + z) + d) % 5) (ro (64 * j + z)) = 64 * nx j d + z := fun d => by simp only [pos, xo, ro, nx]; split_ifs <;> omega
  have t : (j = 0 ∧ rc[r]!.toNat.testBit z) ↔ rc[r]!.toNat.testBit (64 * j + z) := by
    by_cases y : j = 0
    · simp [y]
    · simp [y, Nat.testBit_lt_two_pow ((UInt64.toNat_lt rc[r]!).trans_le (Nat.pow_le_pow_right two_pos (show 64 ≤ 64 * j + z by omega)))]
  rw [m, m, m, ← l_adj _ a b, ← l_adj _ (n 1) b, ← l_adj _ (n 2) b, if_congr t rfl rfl]
  simp only [rnd, gateB, rcb]
  rw [chi_out _ _ (by unfold xo; split <;> omega), e, e, (pos_ok.2 _ (by omega)).2.2]
  generalize lN.adj x _ = p, lN.adj x _ = q, lN.adj x _ = u, Nat.testBit _ _ = c
  revert p q u c; decide
/-- 24 rounds are Keccak-f -/
theorem rnds_rep {x l} (h : lanes x l) : lanes (rnds 0 x 24) (fL l) := by
  have : ∀ n, lanes (rnds 0 x n) (((List.range n).map (rc[·]!.toNat)).foldl (fun a c => TowerProofs.KeccakPerm.chi c (lin a)) l) := fun n => by
    induction n with
    | zero => exact h
    | succ n ih => rw [List.range_succ, List.map_append, List.foldl_append, rnds, zero_add]; exact rnd_rep ih n
  rw [fL_eq_fast, Fast.fL, show RC = (List.range 24).map (rc[·]!.toNat) by decide +kernel]; exact this 24
theorem back (m r) {x y z : ℕ → Z2} (h1 : ∀ j < 3520, y j = idN.adj (gateB (in1 m) (idN.adj fun j => x j + rcb r j)) j)
    (h2 : ∀ j < 3520, z j = iN.adj (gateB (in2 m) (idN.adj y)) j) : Eq16 (rnd r z) x := fun p h => by
  obtain ⟨a, b, c⟩ := pos_ok.2 p (by omega)
  have P := fun i e => pos_ok.1 i e _ b
  rw [rnd_congr (fun j e => h2 j (by omega)), rnd, gateB, out_congr chi (v' := (in2 m).out ((in1 m).out fun i => x (pos i (ro p)) + rcb r (pos i (ro p)))) fun i e y => ?_,
    chi_inv _ _ _ (by unfold xo; split <;> omega), c, add_assoc, z2, add_zero]
  rw [l_inv _ (by change i < 5 at y; unfold pos; split <;> omega), gateB, (P i e).2.1, (P i e).2.2]
  refine congrFun (out_congr _ fun i e _ => ?_) _
  rw [id_adj _ (P i e).1, h1 _ (P i e).1, id_adj _ (P i e).1, gateB, (P i e).2.1, (P i e).2.2]
  exact congrFun (out_congr _ fun i e _ => id_adj _ (P i e).1) _
namespace Sh
variable (B : Sh) {s : ℕ} (hs : 0 < B.s8 ∧ 8 * B.s8 ≤ s) {ua : List ℕ} (un : Grid ua → ℕ) {tail : ℕ → ℕ} {ps : ℕ → List (ℕ × ℕ)} (st : ∀ d, Steps (tail d) (B.nsy d) (ps d))
/-- the schedule runs 24 rounds within J layers -/
structure Sch : Prop where
  ht : B.ht = 0
  c0 : B.cr[0]! = B.bw[0]!
  cs : ∀ i, i + 1 < B.C → B.cr[i + 1]! = B.cr[i]! + B.fw[i]! + B.bw[i + 1]!
  ce : 0 < B.C ∧ B.cr[B.C - 1]! + B.fw[B.C - 1]! = 24
  le : ∀ i < B.C, B.fw[i]! ≤ B.J ∧ 2 * B.bw[i]! ≤ B.J
section
variable (x : Grid ua → B.G → Z2) {i : Grid ua} {h : ℕ} (hh : h < 2 * (B.mm * B.C)) (hi : B.here un i h)
noncomputable def wr (i : Grid ua) (h d : ℕ) : ℕ → Z2 := res (wires (fun e => B.lay hs un st (e + 1)) x d i) h
include hh hi
theorem wr_succ (d) {j} (e : j < 3520) : let c := fun j => if B.gt (d + 1) h ≠ none ∧ (B.rcd (d + 1) h).toNat.testBit j then (1 : Z2) else 0
    B.wr hs un st x i h (d + 1) j = (B.post (d + 1) h).adj (gateB (B.g (d + 1) h) ((B.pre (d + 1) h).adj fun j =>
      B.wr hs un st x i h d j + if h % 2 ≠ 0 ∧ (d + 1) % 2 ≠ 0 then c j else 0)) j + if h % 2 = 0 then c j else 0 := by
  intro c
  rw [wr, res, dif_pos ⟨hh, e⟩, wires]
  refine (lay_ev ..).trans (congrArg₂ _ (congrArg (fun y => (B.post (d + 1) h).adj (gateB (B.g (d + 1) h) y) j) (funext fun k => sum_congr rfl fun j m => congrArg _ ?_))
    (by simp only [lay, kc, hi, true_and, ite_and, c]))
  simp only [wr, res, hh, mem_range.1 m, and_self, dite_true, Pi.add_apply, lay, kc, hi, true_and, c, ite_and]
theorem wr_idle (d) (n : B.gt (d + 1) h = none) : Eq16 (B.wr hs un st x i h (d + 1)) (B.wr hs un st x i h d) := fun p e => by
  obtain ⟨a, -, c⟩ := pos_ok.2 p (by omega)
  rw [wr_succ B hs un st x hh hi d (by omega)]
  simp (disch := omega) only [pre, post, g, n, ne_eq, not_true, and_false, false_and, ite_false, ite_self, add_zero, Option.getD_none, id_adj, gateB, id_out _ a, c]
theorem wr_fw (e : h % 2 = 0) : ∀ d, Eq16 (B.wr hs un st x i h d) (rnds B.cr[B.st h]! (res (x i) h) (min d B.fw[B.st h]!))
  | 0 => fun _ _ => by rw [Nat.zero_min]; rfl
  | d + 1 => fun p y => by
    have ih := wr_fw e d
    by_cases c : d + 1 ≤ B.fw[B.st h]!
    · rw [min_eq_left (by omega)] at ih ⊢
      rw [wr_succ B hs un st x hh hi d (by omega), rnds, ← rnd_congr ih]
      simp (disch := omega) [pre, post, g, gt, rcd, e, c, id_adj, rnd, rcb]
    · rw [wr_idle B hs un st x hh hi d (by simp [gt, e, c]) p y, ih p y, min_eq_right (by omega), min_eq_right (by omega)]
theorem wr_bw (ht : B.ht = 0) (e : h % 2 ≠ 0) (l : B.bw[B.st h]! ≤ B.cr[B.st h]!) : (∀ m ≤ B.bw[B.st h]!, Eq16 (rnds (B.cr[B.st h]! - m) (B.wr hs un st x i h (2 * m)) m) (res (x i) h)) ∧
    ∀ d, Eq16 (B.wr hs un st x i h (2 * B.bw[B.st h]! + d)) (B.wr hs un st x i h (2 * B.bw[B.st h]!)) := by
  refine ⟨fun m => ?_, fun d => ?_⟩
  · induction m with
    | zero => exact fun _ _ _ => rfl
    | succ m ih =>
      intro c p y
      rw [← ih (by omega) p y, add_comm m, rnds_add, show _ - (1 + m) + 1 = B.cr[B.st h]! - m by omega, show 2 * (1 + m) = 2 * m + 1 + 1 by omega]
      refine rnds_congr (back (h / 2 / B.C < B.m31) _ (y := B.wr hs un st x i h (2 * m + 1)) (z := B.wr hs un st x i h (2 * m + 1 + 1)) (fun j z => ?_) fun j z => ?_) _ _ p y <;>
        rw [wr_succ B hs un st x hh hi _ z]
      · simp [pre, post, g, gt, rcd, e, ht, rcb, show 2 * m + 1 ≤ 2 * B.bw[B.st h]! by omega, show (2 * m + 1) / 2 = m by omega, Nat.sub_sub]
      · simp [pre, post, g, gt, e, show 2 * m + 1 + 1 ≤ 2 * B.bw[B.st h]! by omega, show (2 * m + 1 + 1) % 2 = 0 by omega]
  · induction d with
    | zero => exact fun _ _ => rfl
    | succ d ih => exact fun p y => (wr_idle B hs un st x hh hi _ (by simp [gt, e]) p y).trans (ih p y)
end
variable {K P V E : Type} [Field K] [Algebra Z2 K] (X : K) (a : E → ℕ → ℕ → K) (c : E → K) (cl : Grid ua → ℕ → ℕ → Option (P × V))
/-- weights f on the 1,600 state wires of half h -/
def onH (h : ℕ) (f : ℕ → K) (w : B.G) : K := if w.1.1 = h ∧ w.2.1 < 1600 then f w.2 else 0
def jw (u j : ℕ) : K := if j / 80 = u then X ^ (j % 80) else 0
/-- a e n j = weight of bit j of (In | Out) of call n in pack e; cl i k j = cell of bit j of state k of unit i -/
noncomputable def fg : FG K P (Fin s) V B.G E (Fin (B.mm * B.C) × Fin 20) ua where
  J := B.J
  Ls e := B.lay hs un st (e + 1)
  A e i := ∑ n ∈ range B.mm with n * B.nu + un i < B.N, (B.onH (2 * (n * B.C) + 1) (a e (n * B.nu + un i)) +
    B.onH (2 * (n * B.C + (B.C - 1))) fun j => a e (n * B.nu + un i) (1600 + j))
  c := c
  Jn k := if k.1.1 % B.C = 0 then 0 else B.onH (2 * k.1 + 1) (jw X k.2) + B.onH (2 * (k.1 - 1)) (jw X k.2)
  cell i w := if w.2.1 < 1600 then cl i (w.1 / 2) w.2 else none
theorem onH_dot {h} (e : h < 2 * (B.mm * B.C)) (f) (y : B.G → Z2) : B.onH h f ⬝ᵥ upb K y = ∑ j ∈ range 1600, f j * algebraMap Z2 K (res y h j) := by
  rw [dotProduct, Fintype.sum_prod_type, sum_eq_single ⟨h, e⟩ (fun b _ n => sum_eq_zero fun j _ => by rw [onH, if_neg fun z => n (Fin.ext z.1), zero_mul]) (by simp)]
  refine Eq.trans (sum_congr rfl fun j _ => ?_) ((Finset.sum_range (n := 3520) fun j => if j < 1600 then f j * algebraMap Z2 K (res y h j) else 0).symm.trans ?_)
  · simp [onH, upb, res, e]
  · rw [← sum_filter]; exact sum_congr (Finset.ext fun j => by simp only [mem_filter, mem_range]; omega) fun _ _ => rfl
/-- **the batch's relation gives true Keccak-f calls** -/
theorem fg_sound [Fintype P] [Fintype V] (S : B.Sch) (hX : LinearIndependent Z2 fun t : Fin 80 => X ^ t.1) {W} (R : (B.fg hs un st X a c cl).Rel W) :
    let In := fun i n => res ((B.fg hs un st X a c cl).top W i) (2 * (n * B.C) + 1)
    let Out := fun i n => res ((B.fg hs un st X a c cl).top W i) (2 * (n * B.C + (B.C - 1)))
    (∀ i, ∀ n < B.mm, n * B.nu + un i < B.N → ∀ l, lanes (In i n) l → lanes (Out i n) (fL l)) ∧
      ∀ e, ∑ i, ∑ n ∈ range B.mm with n * B.nu + un i < B.N, ∑ j ∈ range 1600, (a e (n * B.nu + un i) j * algebraMap Z2 K (In i n j) +
        a e (n * B.nu + un i) (1600 + j) * algebraMap Z2 K (Out i n j)) = c e := by
  let x := fun i g => ((B.fg hs un st X a c cl).cell i g).elim 0 fun a => W a.1 a.2
  have C0 := S.ce.1
  have lt : ∀ n < B.mm, n * B.C + B.C ≤ B.mm * B.C := fun n e => by nlinarith
  refine ⟨fun i n e p l y => ?_, fun e => ?_⟩
  swap
  · refine Eq.trans (sum_congr rfl fun i _ => ?_) (R.1 e)
    simp only [fg, sum_dotProduct, add_dotProduct, sum_add_distrib]
    refine congrArg₂ _ ?_ ?_ <;> refine sum_congr rfl fun n m => (B.onH_dot ?_ _ _).symm <;> have := lt n (mem_range.1 (mem_filter.1 m).1) <;> omega
  have := lt n e
  have jn : ∀ t, t + 1 < B.C → Eq16 (B.wr hs un st x i (2 * (n * B.C + (t + 1)) + 1) B.J) (B.wr hs un st x i (2 * (n * B.C + t)) B.J) := fun t q j z => by
    have r := R.2 i (⟨n * B.C + (t + 1), by omega⟩, ⟨j / 80, by omega⟩)
    simp only [fg, (dm (j := n) (mem_range.2 q)).2, Nat.succ_ne_zero, ite_false, add_dotProduct] at r
    rw [B.onH_dot (by omega), B.onH_dot (by omega), ← sum_add_distrib] at r
    have := Fintype.linearIndependent_iff.1 hX (fun u => B.wr hs un st x i (2 * (n * B.C + (t + 1)) + 1) B.J (80 * (j / 80) + u) +
      B.wr hs un st x i (2 * (n * B.C + t)) B.J (80 * (j / 80) + u)) (Eq.trans (sum_of_injOn (fun u : Fin 80 => 80 * (j / 80) + u.1) (fun u _ v _ w => Fin.ext (Nat.add_left_cancel w))
        (fun u _ => mem_range.2 (by dsimp only; omega)) (fun k _ w => ?_) fun u _ => ?_) r) ⟨j % 80, by omega⟩
    · rw [Nat.div_add_mod] at this; exact CharTwo.add_eq_zero.1 this
    · rw [jw, if_neg fun v => w ⟨⟨k % 80, by omega⟩, by simp, by dsimp only; omega⟩]; simp
    · rw [jw, if_pos (by omega), show (80 * (j / 80) + u.1) % 80 = u by omega, Algebra.smul_def, map_add, mul_comm, mul_add]; rfl
  have one : ∀ t < B.C, B.bw[t]! ≤ B.cr[t]! → Eq16 (B.wr hs un st x i (2 * (n * B.C + t)) B.J)
      (rnds (B.cr[t]! - B.bw[t]!) (B.wr hs un st x i (2 * (n * B.C + t) + 1) B.J) (B.bw[t]! + B.fw[t]!)) := fun t q l j z => by
    have d := dm (j := n) (mem_range.2 q)
    have e0 : 2 * (n * B.C + t) / 2 = n * B.C + t := by omega
    have e1 : (2 * (n * B.C + t) + 1) / 2 = n * B.C + t := by omega
    have f := B.wr_fw hs un st x (i := i) (h := 2 * (n * B.C + t)) (by omega) (by rwa [here, e0, d.1]) (by omega) B.J
    have b := B.wr_bw hs un st x (i := i) (h := 2 * (n * B.C + t) + 1) (by omega) (by rwa [here, e1, d.1]) S.ht (by omega)
    simp only [Sh.st, e0, e1, d.2] at f b
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (S.le t q).2
    rw [f j z, min_eq_right (S.le t q).1, rnds_add, Nat.sub_add_cancel l, hk]
    refine rnds_congr (fun j z => Eq.trans ?_ (((b l).1 _ le_rfl j z).symm.trans (rnds_congr ((b l).2 k) _ _ j z).symm)) _ _ j z
    rw [res, res, dif_pos ⟨by omega, by omega⟩, dif_pos ⟨by omega, by omega⟩]; simp only [x, fg, e0, e1]
  have all : ∀ t < B.C, Eq16 (B.wr hs un st x i (2 * (n * B.C + t)) B.J) (rnds 0 (B.wr hs un st x i (2 * (n * B.C) + 1) B.J) (B.cr[t]! + B.fw[t]!)) := fun t => by
    induction t with
    | zero => exact fun q => by simpa only [S.c0, Nat.sub_self, add_zero] using one 0 q S.c0.ge
    | succ t ih =>
      intro q j z
      rw [one _ q (by rw [S.cs t q]; omega) j z, S.cs t q, Nat.add_sub_cancel, add_assoc (_ + _), rnds_add 0 _ (_ + _), zero_add]
      exact rnds_congr (fun j z => (jn t q j z).trans (ih (by omega) j z)) _ _ j z
  intro j u z v
  rw [← rnds_rep y j u z v, ← S.ce.2]; exact congrArg bo (all _ (by omega) _ (by omega))
end Sh
end TerminalVerifier.KeccakLayerWeights
#print axioms TerminalVerifier.KeccakLayerWeights.Sh.fg_sound
