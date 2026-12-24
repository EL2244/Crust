import TowerProofs.NlFrontRounds
import TowerProofs.OneTreeCommitment
/-! The front of the NL leaf: top coins, quotient by m, layers with pads and glue, ring switch, masks. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP
/-- Instances I < 2^NI, positions p < 4096 and symbol rows in round order. Mw, Mt l k = forms A, B, C (k = 0, 1, 2) of layer l on the bits (row, c) of the instance
and on the layer below; gl k eta I p = the glue entry of the top layer, a form on all instances; pf i = the form of public word i. -/
structure NL (F K Cell : Type) where
  (NI cb off kd dp nc nt P0 : ℕ)
  (RD MU : List ℕ)
  (bs xj : ℕ → K)
  cd : F → ℕ → K
  ro : ℕ → ℕ → Option ℕ
  (rp rm pc : ℕ → ℕ)
  Mw : ℕ → ℕ → ℕ → T2 K
  Mt : ℕ → ℕ → T2 K
  gl : ℕ → K → ℕ → ℕ → T3 K
  chk : ℕ → ℕ → Bool
  uw : T2 K
  pf : ℕ → T3 K
  R : Rad K
  ch : ℕ → Cell → Option K
  c2 : Cell → Option (K × K)
  ct : Cell → Option (Fin nc → K)
  ca : Cell → Option ((Fin 3 → K) × (Fin 4 → K))
  cs : Cell → Option ((Fin 4 → K) × (Fin 4 → K))
structure Co (K : Type) where
  r : List K
  (E k mo : ℕ → K)
  (c1 c2 v : K)
  l : List K
variable {F K Msg Cell : Type} [Field F] [Field K] [Algebra F K] [Fintype K] [CharP K 2]
def Co.fd (a : Co K) (X : T2 K) : K := dot 4096 a.E fun p => mle a.r (X · p)
def mY (y : K) : K := y ^ 3 + y + 1
theorem eqT_ne : ∀ (r : List K) (_ : ∀ x ∈ r, x ≠ 0 ∧ x ≠ 1), ∀ i < 2 ^ r.length, eqT r i ≠ 0
  | [], _, i, h => by simp_all [eqT]
  | x :: r, a, i, h => mul_ne_zero (by have := a x (by simp); split_ifs; exacts [sub_ne_zero.mpr this.2.symm, this.1])
      (eqT_ne r (fun y m => a y (by simp [m])) _ (by rw [List.length_cons, pow_succ] at h; omega))
namespace NL
variable (N : NL F K Cell) (dK : Msg → ℕ → K) (W : T3 K) (pd px : ℕ → K)
def ws (w x : T2 K) : K := ∑ y ∈ range N.RD.prod ×ˢ range 16, w y.1 y.2 * x y.1 y.2
def gv (g : T3 K) : K := ∑ I ∈ range (2 ^ N.NI), N.ws (g I) (W I)
def form (l k : ℕ) (T : T2 K) : T2 K := fun I p => N.ws (N.Mw l k p) (W I) + dot 4096 (N.Mt l k p) (T I)
def low : ℕ → T2 K
  | 0 => 0
  | l + 1 => fun I p => N.form W l 0 (low l) I p * N.form W l 1 (low l) I p + N.form W l 2 (low l) I p
def tform (η : K) (k : ℕ) : T2 K := fun I p => N.form W (N.dp + 1) k (N.low W (N.dp + 1)) I p + N.gv W (N.gl k η I p)
def top (η : K) : T2 K := fun I p => N.tform W η 0 I p * N.tform W η 1 I p + N.tform W η 2 I p
def Rt (l : ℕ) : T2 K := fun I p => if N.chk l p then N.low W l I p else 0
/-- each group of top rows is a multiple of m(Y); the lower tables vanish on check positions; the public words are right -/
def Rel : Prop := (∀ I < 2 ^ N.NI, ∀ h < 2 ^ (N.nc * N.nt - N.NI), ∃ a b, ∀ η, dot 4096 (N.uw h) (N.top W η I) = a * mY η + b * (mY η * η)) ∧
  (∀ l ≤ N.dp + 1, ∀ I < 2 ^ N.NI, ∀ p < 4096, N.Rt W l I p = 0) ∧ ∀ i < 16, N.gv W (N.pf i) + px i = 0
def core (r : List K) (U : ℕ → K) (v : K) (l : List K) : IP Msg Cell (Co K) :=
  (q2 dK (N.ch 2) N.c2 r v l).bind fun q => (rr dK N.ch N.R 3 [4, 4, 4, 4, 4, 4] q.2.1 q.2.2).bind fun o => send 2 fun a => chal N.ca fun c =>
  let u := dot 4096 (wt N.R.P o.1) U
  .ret ⟨q.1, wt N.R.L o.1, ([c.2 0, u * dK a 0, u].getD · 0), fun i => (if i < 8 then c.2 2 else c.2 3) * ten (mon (List.ofFn c.1)) (i % 8), c.2 1, 1, o.2.1 + c.2 0 * dK a 0,
    o.2.2 ++ (List.range 1).map fun _ => c.2 0 * if N.P0 < 4096 then wt N.R.L o.1 N.P0 else 0⟩
def nU (l : ℕ) (a : Co K) (q : ℕ) : K := ∑ k ∈ range 3, a.k k * dot 4096 a.E (N.Mt l k · q) + a.c1 * if N.chk l q then a.E q else 0
def nW (l : ℕ) (a : Co K) : T2 K := fun y c => ∑ k ∈ range 3, a.k k * dot 4096 a.E (N.Mw l k · y c)
def down : ℕ → List K → (ℕ → K) → T3 K → K → List K → IP Msg Cell (List K × T2 K × K × List K)
  | 0, r, U, G, v, l => (N.core dK r U v l).bind fun a => .ret (a.r, fun y c => N.nW 0 a y c + mle a.r (G · y c), a.v, a.l)
  | n + 1, r, U, G, v, l => (N.core dK r U v l).bind fun a => down n a.r (N.nU (n + 1) a) (fun _ y c => N.nW (n + 1) a y c + mle a.r (G · y c)) a.v a.l
noncomputable def layers : IP Msg Cell (List K × T2 K × K × List K) :=
  (tops N.ct N.nt).bind fun c => send 4 fun Q => chal (N.ch 4) fun η =>
  (N.core dK (c.take N.NI) (fun p => ∑ h ∈ range (2 ^ (N.nc * N.nt - N.NI)), ten (mon (c.drop N.NI)) h * N.uw h p) (mY η * dK Q 0 + mY η * η * dK Q 1) [mY η, mY η * η]).bind fun a =>
  check (∀ x ∈ a.r, x ≠ 0 ∧ x ≠ 1) <| N.down dK N.dp a.r (N.nU (N.dp + 1) a) (fun I y c => N.nW (N.dp + 1) a y c +
    (∑ k ∈ range 3, a.k k * a.fd (fun J p => N.gl k η J p I y c) + a.c2 * ∑ i ∈ range 16, a.mo i * N.pf i I y c) / eqT a.r I) (a.v + a.c2 * ∑ i ∈ range 16, a.mo i * px i) a.l
theorem ws_add (a b x) : N.ws (fun y c => a y c + b y c) x = N.ws a x + N.ws b x := by simp only [ws, add_mul, sum_add_distrib]
theorem ws_sum {ι : Type} (s : Finset ι) (c : ι → K) (a : ι → T2 K) (x) : N.ws (fun y z => ∑ i ∈ s, c i * a i y z) x = ∑ i ∈ s, c i * N.ws (a i) x := by
  simp only [ws, sum_mul, mul_sum, mul_assoc]; exact sum_comm
theorem ws_mle (r w) : mle r (fun I => N.ws w (W I)) = N.ws w fun y c => mle r (W · y c) := by simp only [ws, mle, folds_sum]
theorem pull (l) (a : Co K) (T) : mle a.r (fun I => dot 4096 (N.nU l a) (T I) + N.ws (N.nW l a) (W I)) =
    ∑ k ∈ range 3, a.k k * a.fd (N.form W l k T) + a.c1 * a.fd fun I p => if N.chk l p then T I p else 0 := by
  simp only [Co.fd, dot, mle, ← folds_sum]
  rw [← mle, ← mle, ← mle, ← mle_cmul, mle, mle, mle, ← mle_add]
  refine congrArg (folds a.r · 0) (funext fun I => ?_)
  unfold nW dot; rw [ws_sum]
  simp only [ws_sum, nU, form, dot, mul_add, add_mul, sum_add_distrib, sum_mul, mul_sum, mul_assoc, ite_mul, mul_ite, zero_mul, mul_zero]
  generalize range 4096 = s
  rw [sum_comm, sum_congr rfl fun _ _ => sum_comm]; ring
variable [Fintype Cell] {ε : ℝ}
structure OK (ε : ℝ) : Prop where
  e0 : 0 ≤ ε
  ch : ∀ a : ℕ, a ≤ 9 → Draw ε (a / Fintype.card K) (N.ch a)
  c2 : Draw ε (4 / Fintype.card K) N.c2
  ct : Draw ε (N.nc / Fintype.card K) N.ct
  ca : Draw ε (4 / Fintype.card K) N.ca
  cs : Draw ε (2 / Fintype.card K) N.cs
  R : ∀ m ∈ 4 :: N.RD ++ N.MU, N.R.OK m ∧ m ≤ 5
  ni : N.cb ≤ N.NI ∧ N.NI ≤ N.nc * N.nt ∧ N.MU.prod = 2 ^ N.cb
  p0 : (∀ h, N.uw h N.P0 = 0) ∧ (∀ l k p, N.Mt l k p N.P0 = 0) ∧ ∀ l, N.chk l N.P0 = false
  gl : ∀ k I p J y c, Deg 2 (N.gl k · I p J y c)
  cd : (∀ a c, Bit (N.cd a c)) ∧ ∀ a, algebraMap F K a = ∑ c ∈ range 16, N.bs c * N.cd a c
  bs : Function.Injective fun T : Finset (Fin 16) => ∑ i ∈ T, N.bs i
  xj : ∀ e : ℕ → F, ∑ j ∈ range 8, N.xj j * algebraMap F K (e j) = 0 → ∀ j < 8, e j = 0
variable {N W} (h : N.OK ε)
theorem core_len (r U v l) : Safe 0 (fun a => a.r.length = r.length) (N.core dK r U v l) :=
  (q2_len dK _ _ _).bind fun _ z => (safe_true le_rfl _ fun _ => trivial).bind fun _ _ _ => safe_chal0 le_rfl fun _ => z
include h
theorem core_safe {r U v l} (X G : T3 K) (T : T2 K) (pe : ℕ → K) (hU : U N.P0 = 0)
    (b : v ≠ pdot l pd + mle r (fun I => dot 4096 U (fun p => X 0 I p * X 1 I p + X 2 I p) + N.ws (G I) (W I)) ∨ (∃ I < 2 ^ r.length, ∃ p < 4096, T I p ≠ 0) ∨ ∃ i < 16, pe i ≠ 0) :
    Safe ε (fun a => a.v ≠ pdot a.l pd + (∑ k ∈ range 3, a.k k * a.fd (X k) + a.c1 * a.fd T) + N.ws (fun y c => mle a.r (G · y c)) (fun y c => mle a.r (W · y c)) +
      a.c2 * ∑ i ∈ range 16, a.mo i * pe i) (N.core dK r U v l) := by
  have r4 : ∀ m ∈ [4, 4, 4, 4, 4, 4], N.R.OK m ∧ Draw ε (((2 + 1) * (m - 1) : ℕ) / Fintype.card K) (N.ch ((2 + 1) * (m - 1))) := fun m l => by
    rw [show m = 4 by simpa using l]; exact ⟨(h.R 4 (by simp)).1, h.ch 9 le_rfl⟩
  have p6 : [4, 4, 4, 4, 4, 4].prod = 4096 := by norm_num
  refine Safe.bind (φ := fun q => q.2.1 ≠ pdot q.2.2 pd + (dot 4096 U (fun p => mle q.1 (X 0 · p) * mle q.1 (X 1 · p) + mle q.1 (X 2 · p)) +
    N.ws (fun y c => mle q.1 (G · y c)) fun y c => mle q.1 (W · y c)) ∨ (∃ p < 4096, mle q.1 (T · p) ≠ 0) ∨ ∃ i < 16, pe i ≠ 0) ?_ fun q x => ?_
  · rcases b with b | ⟨I, i, p, j, b⟩ | b
    · exact (q2_safe dK (h.ch 2 (by norm_num)) h.c2 (fun g : (ℕ → K) → K => dot 4096 U (fun p => g (X 0 · p) * g (X 1 · p) + g (X 2 · p)) + N.ws (fun y c => g (G · y c)) fun y c => g (W · y c))
        (fun f a => (Deg.sum _ fun _ _ => Deg.cmul _ (((a _).mul (a _)).add ((a _).le one_le_two))).add (Deg.sum _ fun _ _ => (a _).mul (a _))) pd r id v l
        (by simpa only [mle_eq, ip, id] using b)).mono fun _ => .inl
    · exact (q2_nz dK (h.ch 2 (by norm_num)) h.c2 r (T · p) v l ⟨I, i, b⟩).mono fun _ z => .inr (.inl ⟨p, j, z⟩)
    · exact safe_true h.e0 _ fun _ => .inr (.inr b)
  generalize hg : N.ws (fun y c => mle q.1 (G · y c)) (fun y c => mle q.1 (W · y c)) = g at x
  refine Safe.bind (φ := fun o => o.2.1 ≠ pdot o.2.2 pd + g + dot 4096 (wt N.R.P o.1) U * ((dot 4096 (wt N.R.L o.1) (fun p => mle q.1 (X 0 · p)) +
    (if N.P0 < 4096 then wt N.R.L o.1 N.P0 else 0) * pd o.2.2.length) * dot 4096 (wt N.R.L o.1) (fun p => mle q.1 (X 1 · p)) + dot 4096 (wt N.R.L o.1) fun p => mle q.1 (X 2 · p)) ∨
    dot 4096 (wt N.R.L o.1) (fun p => mle q.1 (T · p)) ≠ 0 ∨ ∃ i < 16, pe i ≠ 0) ?_ fun o y a => ?_
  · rcases x with x | x | x
    · refine (Leafs.Safe.and (rr_safe dK {0} (d := 2) (fun _ f => f 0 * f 1 + f 2) (fun n _ f a => by rw [two_mul]; exact ((a 0).mul (a 1)).add ((a 2).le (by omega))) pd g _ r4
        (fun _ : ℕ => U) (fun (k : ℕ) p => mle q.1 (X k · p) + if k = 0 ∧ p = N.P0 then pd (q.2.2.length + 54) else 0) _ _ fun e => x ?_) (rr_len dK _ _ _)).mono fun o z => .inl ?_
      · rw [e, p6, add_assoc, add_comm g, dot]
        exact congrArg (_ + ·) (congrArg (· + g) (sum_congr rfl fun p _ => by by_cases c : p = N.P0 <;> simp [c, hU]))
      · have := z.1; rw [p6, show q.2.2.length + 54 = o.2.2.length from z.2.symm] at this
        simpa only [sum_singleton, dot, mul_add, sum_add_distrib, true_and, one_ne_zero, false_and, if_false, add_zero, OfNat.ofNat_ne_zero, mul_ite, mul_zero, sum_ite_eq', mem_range, ite_mul, zero_mul] using this
    · exact (rr_nz dK _ r4 _ _ _ (p6 ▸ x)).mono fun _ z => .inr (.inl (p6 ▸ z))
    · exact safe_true h.e0 _ fun _ => .inr (.inr x)
  refine safe_chal h.ca _ ?_ fun c n => n
  simp only [Co.fd, hg, pdot_app, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_one, List.getD_cons_succ, List.getD_cons_zero, add_zero]
  generalize dot 4096 (wt N.R.P o.1) U = u, dot 4096 (wt N.R.L o.1) = D, (if N.P0 < 4096 then wt N.R.L o.1 N.P0 else 0) = e, pd o.2.2.length = t at y ⊢
  have sp : ∀ (x y : K) (T : ℕ → K), ∑ i ∈ range 16, (if i < 8 then x else y) * T (i % 8) * pe i = x * ∑ i ∈ range 8, T i * pe i + y * ∑ i ∈ range 8, T i * pe (8 + i) := fun x y T => by
    simp [sum_range_succ]; ring
  simp only [sp]
  refine (pr_prod2 (b := fun c => (∃ i < 16, pe i ≠ 0) ∧ ∑ i ∈ range 8, ten (mon (List.ofFn c)) i * pe i = 0 ∧ ∑ i ∈ range 8, ten (mon (List.ofFn c)) i * pe (8 + i) = 0) (by positivity) fun c n => le_trans (pr_mono fun z e' => ?_)
    (aff_pr 4 (o.2.1 - (pdot o.2.2 pd + g + u * (dK a 0 * D (fun p => mle q.1 (X 1 · p)) + D fun p => mle q.1 (X 2 · p))))
      ([dK a 0 - (D (fun p => mle q.1 (X 0 · p)) + e * t), -D fun p => mle q.1 (T · p), -∑ i ∈ range 8, ten (mon (List.ofFn c)) i * pe i, -∑ i ∈ range 8, ten (mon (List.ofFn c)) i * pe (8 + i)].getD · 0) ?_)).trans
    ((add_le_add (b := ((3 : ℕ) : ℝ) / Fintype.card K) ?_ le_rfl).trans (le_of_eq (by push_cast; ring)))
  · simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 2 + 1 from rfl, List.getD_cons_succ, List.getD_cons_zero]; linear_combination e'
  · by_contra z; push Not at z
    have z0 := z.2 0 (by norm_num); have z1 := z.2 1 (by norm_num); have z2 := z.2 2 (by norm_num); have z3 := z.2 3 (by norm_num)
    simp only [List.getD_cons_succ, List.getD_cons_zero, sub_eq_zero, neg_eq_zero] at z z0 z1 z2 z3
    exact y.elim (fun y => y (z0 ▸ z.1)) fun y => y.elim (· z1) fun y => n ⟨y, z2, z3⟩
  · by_cases z : ∃ i < 8, pe i ≠ 0
    · exact (pr_mono fun c e => by simpa [prs_eq, eqP, tf_eq, mon] using e.2.1).trans (prs_nz 3 1 0 pe z)
    by_cases z' : ∃ i < 8, pe (8 + i) ≠ 0
    · exact (pr_mono fun c e => by simpa [prs_eq, eqP, tf_eq, mon] using e.2.2).trans (prs_nz 3 1 0 (fun i => pe (8 + i)) z')
    · rw [pr_false fun _ ⟨⟨i, l, e⟩, _⟩ => (Nat.lt_or_ge i 8).elim (fun m => z ⟨i, m, e⟩) fun m => z' ⟨i - 8, by omega, by rwa [Nat.add_sub_cancel' m]⟩]; positivity
omit h in
theorem fd_gv (a : Co K) (g : ℕ → ℕ → T3 K) : a.fd (fun J p => N.gv W (g J p)) = N.gv W fun I y c => a.fd fun J p => g J p I y c := by
  simp only [Co.fd, dot, mle_eq, ip, gv, ws_sum]; simp only [mul_sum]
  generalize range 4096 = s
  rw [sum_comm (s := range (2 ^ N.NI))]; exact sum_congr rfl fun _ _ => sum_comm
omit h in
theorem fd_add (a : Co K) (X Y : T2 K) : a.fd (fun I p => X I p + Y I p) = a.fd X + a.fd Y := by simp only [Co.fd, dot, mle, mle_add, mul_add, sum_add_distrib]
theorem nU0 (l a) : N.nU l a N.P0 = 0 := by simp [nU, dot, h.p0.2.1, h.p0.2.2]
theorem down_safe : ∀ n r U G v l, U N.P0 = 0 → r.length = N.NI →
    (v ≠ pdot l pd + mle r (fun I => dot 4096 U (N.low W (n + 1) I) + N.ws (G I) (W I)) ∨ ∃ j ≤ n, ∃ I < 2 ^ N.NI, ∃ p < 4096, N.Rt W j I p ≠ 0) →
    Safe ε (fun o => o.1.length = N.NI ∧ o.2.2.1 ≠ pdot o.2.2.2 pd + N.ws o.2.1 fun y c => mle o.1 (W · y c)) (N.down dK n r U G v l)
  | 0, r, U, G, v, l, u, e, b => (Leafs.Safe.and (core_safe dK pd h (N.form W 0 · (N.low W 0)) G (N.Rt W 0) 0 u (b.imp_right fun ⟨j, m, z⟩ => .inl (by rwa [e, ← Nat.le_zero.mp m])))
      (core_len dK _ _ _ _)).bind fun a z => ⟨z.2.trans e, fun x => z.1 (by
        unfold Rt; rw [← pull]; simp only [ws_add] at x; simp [x, low, dot, ws_mle, add_assoc])⟩
  | n + 1, r, U, G, v, l, u, e, b => by
    by_cases lo : ∃ j ≤ n, ∃ I < 2 ^ N.NI, ∃ p < 4096, N.Rt W j I p ≠ 0
    · exact (Leafs.Safe.and (safe_true h.e0 _ fun _ => trivial) (core_len dK _ _ _ _)).bind fun a z => down_safe n _ _ _ _ _ (nU0 h _ _) (z.2.trans e) (.inr lo)
    refine (Leafs.Safe.and (core_safe dK pd h (N.form W (n + 1) · (N.low W (n + 1))) G (N.Rt W (n + 1)) 0 u (b.imp_right fun ⟨j, m, z⟩ => .inl (by
      rwa [e, ← show j = n + 1 by by_contra y; exact lo ⟨j, by omega, z⟩]))) (core_len dK _ _ _ _)).bind fun a z => down_safe n _ _ _ _ _ (nU0 h _ _) (z.2.trans e) (.inl fun x => z.1 ?_)
    unfold Rt; rw [← pull, x, ← ws_mle]
    simp only [ws_add, mle, mle_add, Pi.zero_apply, mul_zero, sum_const_zero]; ring
theorem layers_safe (n : ¬ N.Rel W px) : Safe ε (fun o => o.1.length = N.NI ∧ o.2.2.1 ≠ pdot o.2.2.2 pd + N.ws o.2.1 fun y c => mle o.1 (W · y c)) (N.layers dK px) := by
  have tl : ∀ c : List K, c.length = N.nc * N.nt → (c.take N.NI).length = N.NI := fun c e => by have := h.ni.2.1; simp; omega
  by_cases lo : ∃ j ≤ N.dp, ∃ I < 2 ^ N.NI, ∃ p < 4096, N.Rt W j I p ≠ 0
  · exact (Leafs.Safe.and (safe_true h.e0 _ fun _ => trivial) (tops_len _)).bind fun c x _ => safe_chal0 h.e0 fun _ => (Leafs.Safe.and (safe_true h.e0 _ fun _ => trivial)
      (core_len dK _ _ _ _)).bind fun a z => safe_check fun _ => down_safe dK pd h _ _ _ _ _ _ (nU0 h _ _) (z.2.trans (tl c x.2)) (.inr lo)
  let S := fun (c : List K) η => mle (c.take N.NI) fun I => dot 4096 (fun p => ∑ h ∈ range (2 ^ (N.nc * N.nt - N.NI)), ten (mon (c.drop N.NI)) h * N.uw h p) (N.top W η I)
  let B := (∃ I < 2 ^ N.NI, ∃ p < 4096, N.Rt W (N.dp + 1) I p ≠ 0) ∨ ∃ i < 16, N.gv W (N.pf i) + px i ≠ 0
  refine Safe.bind (φ := fun c => c.length = N.nc * N.nt ∧ (¬ B → ∀ a b, (fun η => a * mY η + b * (mY η * η)) ≠ S c)) ?_ fun c x Q =>
    safe_chal (h.ch 4 (by norm_num)) (fun η => ¬ B ∧ (dK Q 0 - pd 0) * mY η + (dK Q 1 - pd 1) * (mY η * η) = S c η) ?_ fun η y => ?_
  · by_cases b : B
    · exact (Leafs.Safe.and (safe_true h.e0 _ fun _ => trivial) (tops_len _)).mono fun _ z => ⟨z.2, fun y => absurd b y⟩
    obtain ⟨I, i, g, j, t⟩ : ∃ I < 2 ^ N.NI, ∃ g < 2 ^ (N.nc * N.nt - N.NI), (fun η => dot 4096 (N.uw g) (N.top W η I)) ∉ Submodule.span K {mY, fun η => mY η * η} := by
      by_contra z; simp only [B] at b; push Not at z lo b
      refine n ⟨fun I i g j => ?_, fun l m => ?_, b.2⟩
      · obtain ⟨a, b, e⟩ := Submodule.mem_span_pair.mp (z I i g j); exact ⟨a, b, fun η => (congrFun e η).symm⟩
      · rcases m.eq_or_lt with rfl | m
        exacts [b.1, lo l (by omega)]
    obtain ⟨φ, p1, p2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem t inferInstance
    have pw : 2 ^ (N.nc * N.nt) = 2 ^ N.NI * 2 ^ (N.nc * N.nt - N.NI) := by rw [← pow_add, Nat.add_sub_cancel' h.ni.2.1]
    have dm : ∀ I < 2 ^ N.NI, ∀ g, (I + 2 ^ N.NI * g) % 2 ^ N.NI = I ∧ (I + 2 ^ N.NI * g) / 2 ^ N.NI = g := fun I i g =>
      ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i], by rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt i, zero_add]⟩
    refine (Leafs.Safe.and (tops_safe h.ct _ N.NI (fun y => φ fun η => dot 4096 (N.uw (y / 2 ^ N.NI)) (N.top W η (y % 2 ^ N.NI))) ⟨I + 2 ^ N.NI * g, by rw [pw]; nlinarith,
      by simpa only [dm I i] using p1⟩) (tops_len _)).mono fun c z => ⟨z.2, fun _ a b e => z.1 (Eq.trans ?_ ((Submodule.mem_bot K).mp
        (p2 ▸ Submodule.mem_map_of_mem (Submodule.mem_span_pair.mpr ⟨a, b, e⟩))))⟩
    rw [tf_eq, prs_eq, show (eqP (c.take N.NI) ++ mon (c.drop N.NI)).length = N.nc * N.nt by simp [eqP, mon, z.2, h.ni.2.1], pw, sum_split, sum_comm]
    simp only [← smul_eq_mul, ← map_smul, ← map_sum]
    refine congrArg φ (funext fun η => ?_)
    simp only [S, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mle_eq, ip, ten_eq, tl c z.2]
    refine sum_congr rfl fun I m => ?_
    simp only [dm I (mem_range.mp m), dot, mul_sum, sum_mul, mul_assoc]
    exact sum_comm
  · by_cases b : B
    · rw [pr_false fun _ z => z.1 b]; positivity
    have m3 : Deg 3 (mY : K → K) := ((Deg.pow 3).add (Deg.id.le (by norm_num))).add (Deg.const 1)
    have t2 : ∀ k I p, Deg 2 (N.tform W · k I p) := fun k I p => (Deg.const _).add (Deg.sum _ fun _ _ => Deg.sum _ fun _ _ => (h.gl ..).mulc _)
    refine (pr_mono fun _ z => z.2).trans ((((m3.le (by norm_num)).cmul _).add ((m3.mul Deg.id).cmul _)).pr ?_ (x.2 b _ _))
    simp only [S, mle_eq, ip, dot]
    exact Deg.sum _ fun _ _ => Deg.cmul _ (Deg.sum _ fun _ _ => Deg.cmul _ (((t2 ..).mul (t2 ..)).add ((t2 ..).le (by norm_num))))
  refine (Leafs.Safe.and (core_safe (W := W) dK pd h (N.tform W η) 0 (N.Rt W (N.dp + 1)) (fun i => N.gv W (N.pf i) + px i) (by simp [h.p0.1]) ?_) (core_len dK _ _ _ _)).bind
    fun a z => safe_check fun ne => down_safe dK pd h _ _ _ _ _ _ (nU0 h _ _) (z.2.trans (tl c x.1)) (.inl fun e => z.1 ?_)
  · rw [tl c x.1]
    refine (not_and_or.mp y).elim (fun b => .inr (not_not.mp b)) fun y => .inl fun e => y ?_
    simp only [ws, Pi.zero_apply, zero_mul, sum_const_zero, add_zero] at e
    rw [show pdot [mY η, mY η * η] pd = mY η * pd 0 + mY η * η * pd 1 by simp [pdot, dot, sum_range_succ]] at e
    exact Eq.trans (by ring) (sub_eq_of_eq_add' e)
  have l := z.2.trans (tl c x.1)
  have q : ∀ Z : T3 K, mle a.r (fun I => N.ws (fun y c => Z I y c / eqT a.r I) (W I)) = N.gv W Z := fun Z => by
    rw [mle_eq, ip, gv, ← l]
    refine sum_congr rfl fun I m => ?_
    have := eqT_ne _ ne I (mem_range.mp m)
    simp only [ws, mul_sum]; exact sum_congr rfl fun _ _ => by field_simp
  simp only [ws_add, ← add_assoc] at e
  rw [mle, mle_add, ← mle, ← mle, pull, q] at e
  unfold tform Rt
  simp only [fd_add, fd_gv]
  simp only [mul_add, sum_add_distrib, mul_sum _ _ a.c2, ← mul_assoc, gv, ws_add, ws_sum] at e ⊢
  rw [sum_comm (s := range (2 ^ N.NI)), sum_comm (s := range (2 ^ N.NI))] at e
  simp only [← mul_sum (range (2 ^ N.NI))] at e
  rw [show N.ws (fun y c => mle a.r fun I => (0 : T3 K) I y c) (fun y c => mle a.r (W · y c)) = 0 by simp [ws, mle_eq, ip]]
  linear_combination e - (∑ i ∈ range 16, a.c2 * a.mo i * px i) * two0 (K := K)
end NL
end TowerProofs
