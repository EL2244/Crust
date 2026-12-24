import Verifier.KeccakWeightPull
import TowerProofs.KeccakPermutation
import KeccakJunctionFront
/-! KeccakLayerWeights' transposed linear steps and gate tables: what they are the transposes of. -/
set_option linter.deprecated false
namespace TerminalVerifier.KeccakLayerWeights
open Finset SampledLists.BuiltInstances
/-- a step on weights, the same over every additive type -/
structure Nt where
  f : ∀ {M : Type} [Add M] [Zero M], (ℕ → M) → ℕ → M
  nat : ∀ {M N : Type} [Add M] [Zero M] [Add N] [Zero N] (φ : M → N), (∀ a b, φ (a + b) = φ a + φ b) → φ 0 = 0 → ∀ w j, f (fun i => φ (w i)) j = φ (f w j)
section
variable {M : Type} [Add M] [Zero M]
def cut (n : ℕ) (g : ℕ → M) (i : ℕ) : M := if i < n then g i else 0
def gps (es : List ℕ) (p : ℕ → M) := es.foldl (fun q e => cut 320 (gp q e)) p
def thF (es : List ℕ) (a : ℕ → M) : ℕ → M := cut 1600 fun i => a i + cut 320 (fun i => cut 320 (par a) i + gps es (cut 320 (par a)) i) (i % 320)
variable {N : Type} [Add N] [Zero N] (φ : M → N) (ha : ∀ a b, φ (a + b) = φ a + φ b) (h0 : φ 0 = 0)
include h0
omit [Add M] [Add N] in
theorem cut_nat (n g) : cut n (fun i => φ (g i)) = fun i => φ (cut n g i) := funext fun i => by unfold cut; split <;> simp [h0]
include ha
theorem gps_nat : ∀ es p, gps es (fun i => φ (p i)) = fun i => φ (gps es p i)
  | [], _ => rfl
  | e :: es, p => by
    have : gp (fun i => φ (p i)) e = fun i => φ (gp p e i) := funext fun i => by simp [gp, ha]
    simp only [gps, List.foldl_cons, this, cut_nat φ h0]; exact gps_nat es _
theorem thF_nat (es a) : thF es (fun i => φ (a i)) = fun i => φ (thF es a i) := by
  have : par (fun i => φ (a i)) = fun i => φ (par a i) := funext fun i => by simp [par, ha]
  simp only [thF, this, cut_nat φ h0, gps_nat φ ha h0, ← ha]
end
def idN : Nt := ⟨cut 3520, fun φ _ z w j => congrFun (cut_nat φ z _ w) j⟩
def lN : Nt := ⟨fun t => thF [1] (cut 1600 fun i => t (src i)), fun φ a z w j => by rw [cut_nat φ z _ fun i => w (src i), thF_nat φ a z]⟩
def iN : Nt := ⟨fun a => cut 1600 fun i => thF [1, 2, 4, 8, 16, 32, 128] a (dst i), fun φ a z w j => by
  rw [thF_nat φ a z, cut_nat φ z _ fun i => thF _ w (dst i)]⟩
theorem rd_tab (n g) : rd (tab n g) = cut n g := funext fun i => by
  unfold rd tab cut; split <;> simp [*]
theorem rd_theta (a es) : rd (theta a es) = thF es (rd a) := by
  have : ∀ (es : List ℕ) p, rd (es.foldl (fun q e => tab 320 (gp (rd q) e)) p) = gps es (rd p) := fun es => by
    induction es with
    | nil => exact fun _ => rfl
    | cons e es ih => exact fun p => by rw [List.foldl_cons, ih, rd_tab]; rfl
  simp only [theta, thF, rd_tab, this]
theorem rd_lT (t) : rd (lT t) = lN.f (rd t) := by rw [lT, rd_theta, rd_tab]; rfl
theorem rd_iT (t) : rd (iT t) = iN.f (rd t) := by rw [iT, rd_tab, rd_theta]; rfl
def δ (i k : ℕ) : Z2 := if i = k then 1 else 0
/-- the map on bits of which T is the transpose -/
def Nt.adj (T : Nt) (x : ℕ → Z2) (i : ℕ) : Z2 := ∑ j ∈ range 3520, T.f δ j i * x j
variable {K : Type} [Field K] [Algebra Z2 K]
theorem Nt.mat (T : Nt) (w : ℕ → K) (j) : T.f (cut 3520 w) j = ∑ i ∈ range 3520, w i * algebraMap Z2 K (T.f δ j i) := by
  rw [← T.nat (fun c : ℕ → Z2 => ∑ i ∈ range 3520, w i * algebraMap Z2 K (c i)) (fun a b => by simp [mul_add, sum_add_distrib]) (by simp)]
  exact congrArg (T.f · j) (funext fun i => by simp [cut, δ, apply_ite (algebraMap Z2 K)])
theorem Nt.dot (T : Nt) (w : ℕ → K) (x) : ∑ j ∈ range 3520, T.f (cut 3520 w) j * algebraMap Z2 K (x j) = ∑ i ∈ range 3520, w i * algebraMap Z2 K (T.adj x i) := by
  simp only [T.mat, adj, map_sum, map_mul, sum_mul, mul_sum, mul_assoc]; exact sum_comm
theorem cut_lt {M} [Zero M] {n} {g : ℕ → M} {i} (h : i < n) : cut n g i = g i := if_pos h
theorem id_adj (x) {i} (h : i < 3520) : idN.adj x i = x i := by
  rw [Nt.adj, sum_eq_single i (fun j m n => by simp [idN, cut_lt (mem_range.1 m), δ, n]) (by simp [h])]; simp [idN, cut_lt h, δ]
theorem sd : ∀ i < 1600, src i < 1600 ∧ dst i < 1600 ∧ src (dst i) = i ∧ dst (src i) = i := by decide +kernel
def s1 (e i : ℕ) := (i + 64 * (e % 5)) % 320
def s2 (e i : ℕ) := (i / 64 + 5 - e % 5) % 5 * 64 + (i + e) % 64
theorem z2 (a : Z2) : a + a = 0 := CharTwo.add_self_eq_zero a
theorem gp2 (p : ℕ → Z2) (e e') {i} (h : i < 320) : gps [e, e'] p i = (p i + p (s1 e i) + p (s2 e i)) + (p (s1 e' i) + p (s1 e (s1 e' i)) + p (s2 e (s1 e' i))) +
    (p (s2 e' i) + p (s1 e (s2 e' i)) + p (s2 e (s2 e' i))) := by
  simp (disch := omega) only [gps, List.foldl, gp, cut_lt]; rfl
theorem gp_sq (p : ℕ → Z2) : ∀ e ∈ [1, 2, 4, 8, 16, 32], gps [e, e] p = gps [2 * e] p := fun e m => funext fun i => by
  by_cases h : i < 320
  · have : ∀ e ∈ [1, 2, 4, 8, 16, 32], ∀ i < 320, s1 e (s1 e i) = s1 (2 * e) i ∧ s2 e (s2 e i) = s2 (2 * e) i ∧ s2 e (s1 e i) = s1 e (s2 e i) := by decide +kernel
    obtain ⟨a, b, c⟩ := this e m i h
    rw [gp2 p e e h, a, b, c]
    refine Eq.trans ?_ (cut_lt h).symm
    show _ = p i + p (s1 (2 * e) i) + p (s2 (2 * e) i)
    linear_combination z2 (p (s1 e i)) + z2 (p (s2 e i)) + z2 (p (s1 e (s2 e i)))
  · exact (if_neg h).trans (if_neg h).symm
theorem gp_inv (p : ℕ → Z2) {i} (h : i < 320) : gps [1, 2, 4, 8, 16, 32, 128] (gps [1] p) i = p i := by
  have k : ∀ e e' l, e ∈ [1, 2, 4, 8, 16, 32] ∧ 2 * e = e' → gps (e :: l) (gps [e] p) = gps l (gps [e'] p) := fun e _ l m =>
    m.2 ▸ congrArg (gps l) (gp_sq p e m.1)
  rw [k 1 2 _ (by decide), k 2 4 _ (by decide), k 4 8 _ (by decide), k 8 16 _ (by decide), k 16 32 _ (by decide), k 32 64 _ (by decide)]
  have : ∀ i < 320, s1 64 (s1 128 i) = s2 128 i ∧ s2 64 (s1 128 i) = s1 64 i ∧ s1 64 (s2 128 i) = s2 64 i ∧ s2 64 (s2 128 i) = s1 128 i := by decide +kernel
  obtain ⟨a, b, c, d⟩ := this i h
  rw [show ∀ e e', gps [e'] (gps [e] p) = gps [e, e'] p from fun _ _ => rfl, gp2 p 64 128 h, a, b, c, d]
  linear_combination z2 (p (s1 64 i)) + z2 (p (s2 64 i)) + z2 (p (s1 128 i)) + z2 (p (s2 128 i))
theorem inv_l (t : ℕ → Z2) : iN.f (lN.f t) = cut 1600 t := funext fun j => by
  by_cases h : j < 1600
  swap; · exact (if_neg h).trans (if_neg h).symm
  obtain ⟨-, d, e, -⟩ := sd j h
  generalize ha : (cut 1600 fun i => t (src i)) = a
  have p : cut 320 (par (thF [1] a)) = gps [1] (cut 320 (par a)) := funext fun c => by
    by_cases y : c < 320
    swap; · exact (if_neg y).trans (if_neg y).symm
    generalize hq : gps [1] (cut 320 (par a)) = q
    simp (disch := omega) only [par, thF, hq, cut_lt, Nat.mod_eq_of_lt, show ∀ k, (c + k) % 320 = (c + k % 320) % 320 from fun _ => by omega, Nat.reduceMod, add_zero]
    generalize a c = a0, a (c + 320) = a1, a (c + 640) = a2, a (c + 960) = a3, a (c + 1280) = a4, q c = q
    revert a0 a1 a2 a3 a4 q; decide
  have : dst j % 320 < 320 := by omega
  simp only [iN, lN, ha, cut_lt h]
  rw [thF, p, cut_lt d, cut_lt this, gp_inv _ this, thF, cut_lt d, cut_lt this, add_assoc, add_comm (gps ..), z2, add_zero, ← ha, cut_lt d, e]
/-- π θ after the checker's inverse is the identity -/
theorem l_inv (y) {i} (h : i < 1600) : lN.adj (iN.adj y) i = y i := by
  have e : (fun j => lN.f δ j i) = lN.f (δ · i) := funext fun j => (lN.nat (fun c : ℕ → Z2 => c i) (fun _ _ => rfl) rfl δ j).symm
  have := iN.dot (K := Z2) (fun j => lN.f δ j i) y
  rw [e, show cut 3520 (lN.f (δ · i)) = lN.f (δ · i) from funext fun j => ite_eq_left_iff.2 fun n => (if_neg (by omega)).symm, inv_l,
    sum_eq_single i (fun j _ n => by simp [cut, δ, n]) (by simp; omega), cut_lt h] at this
  simpa [δ, Nt.adj] using this.symm
theorem l_adj (x) {j z} (hj : j < 25) (hz : z < 64) : lN.adj x (64 * j + z) = TowerProofs.KeccakPerm.linB (fun j z => x (64 * j + z)) j z := by
  obtain ⟨-, d, e, -⟩ := sd (64 * j + z) (by omega)
  have r : ∀ j < 25, ∀ z < 64, TowerProofs.KeccakPerm.src j < 25 ∧ dst (64 * j + z) = 64 * TowerProofs.KeccakPerm.src j + (z + 64 - TowerProofs.KeccakPerm.rho (TowerProofs.KeccakPerm.src j)) % 64 := by decide +kernel
  obtain ⟨r1, r2⟩ := r j hj z hz
  have a : ∀ k < 1600, δ (src k) (64 * j + z) = δ k (dst (64 * j + z)) := fun k y => if_congr ⟨fun w => by rw [← w, (sd k y).2.2.2], fun w => by rw [w, e]⟩ rfl rfl
  have S : ∀ c < 320, ∑ k ∈ range 1600, δ (k % 320) c * x k = par x c := fun c y => by
    have : ∀ o, o % 320 = 0 → ∑ k ∈ range 320, δ ((o + k) % 320) c * x (o + k) = x (c + o) := fun o w => by
      rw [sum_eq_single c (fun k m n => by have := mem_range.1 m; rw [δ, if_neg (by omega), zero_mul]) (by simp [y]), δ, if_pos (by omega), one_mul, add_comm]
    rw [sum_range_add _ 1280 320, sum_range_add _ 960 320, sum_range_add _ 640 320, sum_range_add _ 320 320, this _ rfl, this _ rfl, this _ rfl, this _ rfl]
    simpa [par] using this 0 rfl
  rw [TowerProofs.KeccakPerm.linB, Nt.adj, sum_range_add _ 1600 1920, sum_eq_zero (s := range 1920) fun k _ => by
    rw [show lN.f δ (1600 + k) = 0 from if_neg (by omega)]; simp, add_zero]
  generalize TowerProofs.KeccakPerm.src j = l at *
  generalize hu : (z + 64 - TowerProofs.KeccakPerm.rho l) % 64 = u at *
  have P : ∀ c < 320, par (δ · (64 * l + u)) c = δ c ((64 * l + u) % 320) := fun c y => by
    simp only [par, δ]; split_ifs <;> first | rfl | omega
  rw [sum_congr rfl (g := fun k => δ k (64 * l + u) * x k + δ (k % 320) (64 * ((l + 4) % 5) + u) * x k + δ (k % 320) (64 * ((l + 1) % 5) + (u + 63) % 64) * x k) fun k m => ?_,
    sum_add_distrib, sum_add_distrib, S _ (by omega), S _ (by omega), sum_eq_single (64 * l + u) (fun k _ n => by simp [δ, n]) (by simp; omega)]
  · simp only [δ, par, TowerProofs.KeccakPerm.colB, ite_true, one_mul, mul_add, add_right_comm (64 * _)]
  have := mem_range.1 m
  have Q : ∀ c < 320, par (cut 1600 fun i => δ (src i)) c (64 * j + z) = δ c ((64 * l + u) % 320) := fun c y => by
    rw [← P c y]; simp (disch := omega) only [par, cut_lt, Pi.add_apply, a, r2]
  simp (disch := omega) only [lN, thF, gps, List.foldl, gp, cut_lt, Pi.add_apply, Q, a, r2]
  rw [← add_mul, ← add_mul, ← add_assoc (δ (k % 320) _), ← add_assoc (δ (k % 320) _), z2, zero_add, add_assoc]
  congr 3 <;> exact if_congr (by omega) rfl rfl
/-! Gates. -/
def Gt.form (g : Gt) (t : ℕ) (v : ℕ → Z2) : Z2 := ∑ i ∈ range 11, if t ∈ g.tr.getD i [] then v i else 0
def Gt.out (g : Gt) (v : ℕ → Z2) (o : ℕ) : Z2 := ∑ p ∈ range g.pr.length, (if (g.pr.getD p (0, 0)).2 = o then g.form (11 + (g.pr.getD p (0, 0)).1) v * g.form (14 + p) v else 0) + g.form o v
def Gt.Ok (g : Gt) : Prop := g.nl ≤ 3 ∧ (∀ p ∈ g.pr, p.1 < g.nl ∧ p.2 < 11) ∧ ∀ l ∈ g.tr, l.Nodup ∧ ∀ t ∈ l, t < 11 + g.nl ∨ 14 ≤ t ∧ t < 14 + g.pr.length
theorem gt_ok : chi.Ok ∧ ∀ m, (in1 m).Ok ∧ (in2 m).Ok := by unfold Gt.Ok; decide
theorem out_congr (g : Gt) {v v'} (h : ∀ i < 11, i < g.tr.length → v i = v' i) : g.out v = g.out v' := by
  have : ∀ t, g.form t v = g.form t v' := fun t => sum_congr rfl fun i m => ite_congr rfl (fun y => h i (mem_range.1 m) (by
    by_contra n; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 n)] at y)) fun _ => rfl
  funext o; simp only [Gt.out, this]
theorem five (g : Gt) (h : g.tr.length = 5) (v) : g.out v = g.out ([v 0, v 1, v 2, v 3, v 4].getD · 0) := out_congr g fun i _ y => by
  rw [h] at y; interval_cases i <;> rfl
theorem chi_out (v) : ∀ o < 5, chi.out v o = v o + (v ((o + 1) % 5) + 1) * v ((o + 2) % 5) := fun o h => by
  have : ∀ a b c d e : Z2, ∀ o < 5, let v := ([a, b, c, d, e].getD · 0); chi.out v o = v o + (v ((o + 1) % 5) + 1) * v ((o + 2) % 5) := by decide +kernel
  rw [five chi rfl, this _ _ _ _ _ o h]; interval_cases o <;> rfl
theorem chi_inv (m v) : ∀ o < 5, chi.out ((in2 m).out ((in1 m).out v)) o = v o := fun o h => by
  have : ∀ m, ∀ a b c d e : Z2, ∀ o < 5, let v := ([a, b, c, d, e].getD · 0); let u := ((List.range 11).map ((in1 m).out v)).toArray
    let u := (in2 m).out (u.getD · 0); u o + (u ((o + 1) % 5) + 1) * u ((o + 2) % 5) = v o := by decide +kernel
  rw [five (in1 m) (by cases m <;> rfl), chi_out _ o h, out_congr (in2 m) (v' := (((List.range 11).map ((in1 m).out ([v 0, v 1, v 2, v 3, v 4].getD · 0))).toArray.getD · 0))
    fun i y _ => by simp [y], this m _ _ _ _ _ o h]
  interval_cases o <;> rfl
end TerminalVerifier.KeccakLayerWeights
