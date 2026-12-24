import TowerProofs.SeededPin
/-! The one-tree commitment of the NL leaf: seeded pin, gadget, batched end check; extractor. -/
open Finset Classical Polynomial
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP SeededPinCounts
/-- n points, w pinned rows over F of degree < 16 H, rho = r + 1 seeds from Sd, agreement As -/
structure SP (F K Sd Q Msg Cell S : Type) [Field F] [Field K] [Algebra F K] where
  (n w H r As t nh : ℕ)
  pt : Fin n → F
  B : ℕ → F[X]
  e : Sd → K
  χ : K
  kk : Subfield K
  dU : S → ℕ → F
  d0 : S → K
  (dK dG : Msg → ℕ → K)
  dF : Msg → ℕ → F
  seed : Cell → Option (Fin (r + 1) → Sd × Sd)
  ch : ℕ → Cell → Option K
  R : Rad K
  good : K → Prop
  crd : K → Fin 8 → K →ₗ[F] F
  qch : Cell → Option (Q × K)
  ps : Q → Fin t → Fin n
  ix : ℕ → ℕ
  zm : ℕ → Bool
variable {F K Sd Q Msg Cell S α : Type} [Field F] [Field K] [Algebra F K] [Fintype K] [CharP K 2] [Fintype Sd] [Fintype Q]
def sw (j : ℕ) : ℕ := j % 4 * 4 + j / 4
theorem sum_sw (f : ℕ → K) : ∑ j ∈ range 16, f (sw j) = ∑ j ∈ range 16, f j := by simp [sum_range_succ, sw]; ring
def readF (l : ℕ) : (t : ℕ) → (Fin t → ℕ) → ((Fin t → S) → IOP Msg Cell S α) → IOP Msg Cell S α
  | 0, _, k => k Fin.elim0
  | t + 1, x, k => .read l (x 0) fun s => readF l t (fun i => x i.succ) fun c => k (Fin.cons s c)
theorem readF_safe [Fintype Cell] {ε Φ T l} : ∀ t x (k : (Fin t → S) → IOP Msg Cell S α),
    (∀ c, (∀ i, (T[l]?.bind fun u => u (x i)) = some (c i)) → IOP.Safe ε Φ (k c) T) → IOP.Safe ε Φ (readF l t x k) T
  | 0, _, _, h => h _ (·.elim0)
  | t + 1, _, _, h => fun _ e => readF_safe t _ _ fun _ a => h _ (Fin.cases e a)
theorem desc_mul (f : K →ₗ[F] F) (D : F[X]) (h : K[X]) : desc f (D.map (algebraMap F K) * h) = D * desc f h := by
  ext n; simp only [desc_coeff, coeff_mul, map_sum, coeff_map, ← Algebra.smul_def, map_smul, smul_eq_mul]
theorem dual {K : Type} [Field K] (D p : K[X]) (n : ℕ) (h : ∀ q : K[X], q.degree < n → p ≠ D * q) : ∃ φ : K[X] →ₗ[K] K, φ p ≠ 0 ∧ ∀ q : K[X], q.degree < n → φ (D * q) = 0 := by
  obtain ⟨φ, a, b⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := (degreeLT K n).map (LinearMap.mulLeft K D)) (x := p)
    (fun ⟨q, m, e⟩ => h q (mem_degreeLT.mp m) e.symm) inferInstance
  exact ⟨φ, a, fun q l => (Submodule.mem_bot K).mp (b ▸ Submodule.mem_map_of_mem ⟨q, mem_degreeLT.mpr l, rfl⟩)⟩
namespace SP
variable (P : SP F K Sd Q Msg Cell S)
local notation "ι" => algebraMap F K
noncomputable def BK (j : ℕ) : K[X] := (P.B j).map ι
noncomputable def uh (o : List (ℕ × K)) : K[X] := cmb P.BK 16 fun i => ∑ j ∈ range 16, if j &&& i = 0 then wt P.R.L o (sw j) else 0
noncomputable def es (o : List (ℕ × K)) (co : ℕ → K) (ζ : K) (x : F) (c : S) : F :=
  ∑ a, P.crd ζ a ((P.uh o).eval (ι x) * ∑ i : Fin P.w, co i * ι (P.dU c i)) * (x ^ 16 + x) ^ (a : ℕ)
noncomputable def pu (s : Fin (P.r + 1) → Sd × Sd) (γ : K) (x : Fin P.t → F) (k : Fin P.t × Bool × ℕ) (i : ℕ) : K := let i := P.ix i + 1024 * k.2.2
  γ ^ (k.1.1 + 1) * if k.2.1 then ι ((P.B i).eval (x k.1)) else if P.zm i then zv P.B P.e s i (x k.1) else 0
def wi (g g2 : Msg) (c : Fin P.t → S) (k : Fin P.t × Bool × ℕ) (i : ℕ) : K := let i := P.ix i + 1024 * k.2.2
  if k.2.1 then trunc (16 * P.H + P.r) (P.dG g) i + P.χ * ι (trunc (16 * P.H + 127) (P.dF g2) i) else ι (trunc P.w (P.dU (c k.1)) i)
/-- the batched end check, from the draw of positions on: run the rounds, read the queried positions and test the combined claim -/
noncomputable def fin (s : Fin (P.r + 1) → Sd × Sd) (g g2 : Msg) (o : List (ℕ × K)) (co : ℕ → K) (ζ : K) (a : α) : IOP Msg Cell S α :=
  (chal P.qch fun q => (rr P.dK P.ch P.R 2 [4, 4, 4, 4, 4] 0 []).bind fun b => .ret (q, b)).andThen fun z => readF 0 P.t (fun j => P.ps z.1.1 j) fun c =>
    if z.2.2.1 = ∑ j : Fin P.t, z.1.2 ^ (j.1 + 1) * (P.d0 (c j) + P.χ * ι (P.es o co ζ (P.pt (P.ps z.1.1 j)) (c j))) + ∑ k ∈ univ ×ˢ univ ×ˢ range P.nh,
      dot 1024 (wt P.R.P z.2.1) (P.pu s z.1.2 (fun j => P.pt (P.ps z.1.1 j)) k) * dot 1024 (wt P.R.L z.2.1) (P.wi g g2 c k) then .ret a else .rej
noncomputable def gad (A : ℕ → K) (v : K) : IP Msg Cell (List (ℕ × K) × K × Msg) :=
  (rr P.dK P.ch P.R 2 [4, 4] v []).bind fun o => send (2 * P.H) fun h => check (o.2.1 = ∑ a ∈ range P.H, dot 16 (wt P.R.P o.1) (fun j => A (sw j + 16 * a)) * P.dK h a) <|
  chal (P.ch (P.r + P.H)) fun ζ => check (P.good ζ) <| send (4 * P.H + 32) fun g2 =>
  check (∑ a ∈ range (P.H + 7), ι (P.dF g2 (15 + 16 * a)) * (P.BK a).eval ζ = (cmb P.BK P.H (P.dK h)).eval ζ) (.ret (o.1, ζ, g2))
/-- the front ends in the claim v = <A, sum co_i f_i> -/
noncomputable def V (front : IP Msg Cell ((ℕ → K) × (ℕ → K) × K)) : IOP Msg Cell S ((Fin (P.r + 1) → Sd × Sd) × Msg) :=
  .commit 0 <| (chal P.seed fun s => send (16 * P.H + P.r) fun g => front.bind fun a => (P.gad a.2.1 a.2.2).bind fun b => .ret (s, g, a.1, b)).andThen fun z =>
    P.fin z.1 z.2.1 z.2.2.2.2.2 z.2.2.2.1 z.2.2.1 z.2.2.2.2.1 (z.1, z.2.1)
def Ag (s : Fin (P.r + 1) → Sd × Sd) (g : Msg) (x : Fin P.n) (c : S) : Prop :=
  (cmb P.BK (16 * P.H + P.r) (P.dG g)).eval (ι (P.pt x)) = P.d0 c + ∑ i : Fin P.w, zv P.B P.e s i (P.pt x) * ι (P.dU c i)
def Fit (u : Tab S) (s : Fin (P.r + 1) → Sd × Sd) (g : Msg) (f : ℕ → ℕ → F) : Prop := P.As ≤ #{x : Fin P.n | ∃ c, u x = some c ∧ P.Ag s g x c ∧ ∀ i < P.w, P.dU c i = (cmb P.B (16 * P.H) (f i)).eval (P.pt x)} + P.r
/-- the extractor: the rows that fit the tree on all but r points of the agreement set of g -/
noncomputable def ex (T : List (Tab S)) (o : (Fin (P.r + 1) → Sd × Sd) × Msg) : ℕ → ℕ → F := epsilon (P.Fit (T.headD fun _ => none) o.1 o.2)
variable [Fintype Cell]
structure OK (ε : ℝ) : Prop where
  e0 : 0 ≤ ε
  pt : Function.Injective P.pt
  mon : Mon P.B
  comp : ∀ a, ∀ j < 16, P.B (j + 16 * a) = (P.B a).comp (X ^ 16 + X) * P.B j
  gram : ∀ z, ∀ i < 16, ∀ j < 16, lam z (P.BK i * P.BK j) = if i ||| j = 15 then 1 else 0
  e : Function.Injective P.e
  kk : P.χ ∉ P.kk ∧ (∀ a, ι a ∈ P.kk) ∧ (∀ a, P.e a ∈ P.kk) ∧ (∀ c, P.d0 c ∈ P.kk) ∧ ∀ m i, P.dG m i ∈ P.kk
  crd : ∀ ζ, P.good ζ → ∀ y, ∑ a, ι (P.crd ζ a y) * ζ ^ (a : ℕ) = y
  As : 16 * P.H + 3 * P.r + 1 ≤ P.As
  nh : 16 * P.H + P.r ≤ 1024 * P.nh ∧ 16 * P.H + 127 ≤ 1024 * P.nh ∧ P.w ≤ 1024 * P.nh ∧ ∀ i < P.w, P.zm i
  ix : ∀ f : ℕ → K, ∑ i ∈ range 1024, f (P.ix i) = ∑ i ∈ range 1024, f i
  R : P.R.OK 4 ∧ Draw ε ((6 : ℕ) / Fintype.card K) (P.ch 6)
  ze : Draw ε ((P.r + P.H : ℕ) / Fintype.card K) (P.ch (P.r + P.H))
  w0 : 0 < P.w ∧ 0 < Fintype.card Sd
  seed : Draw ε ((P.w / Fintype.card Sd) ^ (P.r + 1) * P.n.choose (16 * P.H + 2 * P.r + 1) / (P.As - (P.r + 1)).choose (16 * P.H + P.r)) P.seed
  q : ∃ μ, 0 ≤ μ ∧ (∀ I : Finset (Fin P.n), #I < max P.As (16 * P.H + 127 + P.r) → (pr fun w => ∀ j, P.ps w j ∈ I) ≤ μ) ∧ Draw ε (μ + P.t / Fintype.card K) P.qch
variable {P} {ε : ℝ} (h : P.OK ε)
include h
theorem fin_safe {u : Tab S} {s g g2 o co ζ} {a : α} (hI : #{x : Fin P.n | ∃ c, u x = some c ∧ P.Ag s g x c ∧
    (cmb P.B (16 * P.H + 127) (P.dF g2)).eval (P.pt x) = P.es o co ζ (P.pt x) c} < max P.As (16 * P.H + 127 + P.r)) : IOP.Safe ε (fun _ _ => False) (P.fin s g g2 o co ζ a) [u] := by
  obtain ⟨μ, μ0, hq, hd⟩ := h.q
  let er := fun (x : Fin P.n) c => (cmb P.BK (16 * P.H + P.r) (P.dG g)).eval (ι (P.pt x)) + (P.d0 c + ∑ i : Fin P.w, zv P.B P.e s i (P.pt x) * ι (P.dU c i)) +
    P.χ * ι ((cmb P.B (16 * P.H + 127) (P.dF g2)).eval (P.pt x) + P.es o co ζ (P.pt x) c)
  refine (safe_andThen _ _).mpr (safe_chal hd (fun q => ∃ c : Fin P.t → S, (∀ j, u (P.ps q.1 j) = some (c j)) ∧ ∑ j : Fin P.t, q.2 ^ (j.1 + 1) * er (P.ps q.1 j) (c j) = 0) ?_ fun q n => ?_)
  · refine (pr_prod2 (by positivity) fun w x => ?_).trans (add_le_add (hq _ hI) le_rfl)
    by_cases y : ∃ c : Fin P.t → S, ∀ j, u (P.ps w j) = some (c j)
    swap
    · rw [pr_false fun _ z => y (z.imp fun _ a => a.1)]; positivity
    obtain ⟨c, hc⟩ := y
    obtain ⟨j, hj⟩ := not_forall.mp x
    refine le_trans (pr_mono fun γ ⟨c', e, z⟩ => ?_) (pow_pr P.t (fun i => ∑ j : Fin P.t, if i = j + 1 then er (P.ps w j) (c j) else 0) ⟨j + 1, j.2, fun z => hj ?_⟩)
    · obtain rfl : c' = c := funext fun j => Option.some.inj ((e j).symm.trans (hc j))
      simp only [mul_sum, mul_ite, mul_zero]; rw [sum_comm]; exact Eq.trans (sum_congr rfl fun j _ => by simp) z
    simp only [add_left_inj, Fin.val_inj, sum_ite_eq, mem_univ, if_true, er] at z
    have k := h.kk
    have e2 : ι ((cmb P.B (16 * P.H + 127) (P.dF g2)).eval (P.pt (P.ps w j)) + P.es o co ζ (P.pt (P.ps w j)) (c j)) = 0 := by
      by_contra n
      refine k.1 (by
        rw [(eq_div_iff n).mpr (eq_neg_of_add_eq_zero_right z)]
        refine div_mem (neg_mem (add_mem ?_ (add_mem (k.2.2.2.1 _) (sum_mem fun i _ => mul_mem (sum_mem fun _ _ => mul_mem (mul_mem (k.2.2.1 _) (pow_mem (k.2.2.1 _) _)) (k.2.1 _)) (k.2.1 _))))) (k.2.1 _)
        simp only [cmb, BK, eval_finsetSum, eval_mul, eval_C, eval_map_algebraMap, aeval_algebraMap_apply]
        exact sum_mem fun i _ => mul_mem (k.2.2.2.2 _ _) (k.2.1 _))
    rw [e2, mul_zero, add_zero] at z; rw [map_add] at e2
    exact mem_filter.mpr ⟨mem_univ _, c j, hc j, CharTwo.add_eq_zero.mp z, (ι).injective (CharTwo.add_eq_zero.mp e2)⟩
  by_cases y : ∃ c : Fin P.t → S, ∀ j, u (P.ps q.1 j) = some (c j)
  swap
  · exact (safe_true h.e0 _ fun _ => trivial).bind fun b _ => readF_safe _ _ _ fun c e => absurd ⟨c, e⟩ y
  obtain ⟨c, hc⟩ := y
  refine (rr_safe P.dK (univ ×ˢ univ ×ˢ range P.nh) (d := 1) (fun k f => f k) (fun n k f a => by simpa using a k) 0
    (∑ j : Fin P.t, q.2 ^ (j.1 + 1) * (P.d0 (c j) + P.χ * ι (P.es o co ζ (P.pt (P.ps q.1 j)) (c j)))) _ (fun m l => by rw [show m = 4 by simpa using l]; exact h.R) (P.pu s q.2 fun j => P.pt (P.ps q.1 j)) (P.wi g g2 c) 0 []
    fun e => n ⟨c, hc, Eq.trans ?_ e.symm⟩).bind fun b z => readF_safe _ _ _ fun c' e => ?_
  · have tr : ∀ n ≤ 1024 * P.nh, ∀ a f : ℕ → K, ∑ b ∈ range P.nh, ∑ i ∈ range 1024, a (P.ix i + 1024 * b) * trunc n f (P.ix i + 1024 * b) = ∑ i ∈ range n, a i * f i := fun n l a f => by
      rw [sum_congr rfl fun b _ => h.ix fun i => a (i + 1024 * b) * trunc n f (i + 1024 * b), ← sum_split 1024 P.nh fun i => a i * trunc n f i,
        ← sum_subset (range_mono l) fun i _ m => by simp [trunc, mt mem_range.mpr m]]
      exact sum_congr rfl fun i m => by rw [trunc, if_pos (mem_range.mp m)]
    have it : ∀ n (f : ℕ → F) i, ι (trunc n f i) = trunc n (fun i => ι (f i)) i := fun n f i => by unfold trunc; split_ifs <;> simp
    rw [sum_comm, show [4, 4, 4, 4, 4].prod = 1024 by norm_num, sum_product, pdot, dot, List.length_nil, sum_range_zero, zero_add, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [sum_product, Fintype.sum_bool, pu, wi, if_true, Bool.false_eq_true, if_false, mul_assoc, ← mul_sum, it, mul_add _ (trunc _ _ _), sum_add_distrib, mul_left_comm _ P.χ]
    rw [tr _ h.nh.1 fun i => ι ((P.B i).eval _), tr _ h.nh.2.1 fun i => ι ((P.B i).eval _), tr _ h.nh.2.2.1 fun i => if P.zm i then zv P.B P.e s i _ else 0, sum_range (n := P.w)]
    simp only [er, h.nh.2.2.2 _ (Fin.is_lt _), if_true, cmb, BK, eval_finsetSum, eval_mul, eval_C, eval_map_algebraMap, aeval_algebraMap_apply, map_add, map_sum, map_mul, coe_aeval_eq_eval, mul_comm (ι (eval _ _))]
    ring
  · obtain rfl : c' = c := funext fun j => Option.some.inj ((e j).symm.trans (hc j))
    rw [if_neg]; · trivial
    simpa [pdot, dot] using z
theorem lam_cmb (z o n) (t : ℕ → K) : lam z (P.uh o * cmb P.BK (16 * n) t) = (cmb P.BK n fun a => dot 16 (wt P.R.L o) fun j => t (sw j + 16 * a)).eval z := by
  have g : ∀ j < 16, lam z (P.uh o * P.BK j) = wt P.R.L o (sw j) := fun j l => by
    simp only [uh, cmb, sum_mul, mul_assoc, map_sum (lam z), ← smul_eq_C_mul, smul_mul_assoc, map_smul, smul_eq_mul]
    rw [sum_congr rfl fun i m => by rw [h.gram z i (mem_range.mp m) j l], sum_comm]
    have : ∀ j < 16, ∀ k < 16, (∑ i ∈ range 16, if k &&& i = 0 ∧ i ||| j = 15 then 1 else 0) % 2 = if k = j then 1 else 0 := by decide +kernel
    rw [sum_congr rfl (g := fun k => if k = j then wt P.R.L o (sw k) else 0) fun k m => ?_]; · simp [l]
    have := congrArg (fun n : ℕ => wt P.R.L o (sw k) * n) (this j l k (mem_range.mp m))
    simp only [← CharP.cast_eq_mod K 2, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_sum, mul_ite, mul_one, mul_zero] at this
    rw [← this]; exact sum_congr rfl fun i _ => by by_cases a : k &&& i = 0 <;> simp [a]
  simp only [cmb, sum_split, mul_sum, map_sum (lam z), eval_finsetSum, eval_mul, eval_C, dot, sum_mul]
  refine sum_congr rfl fun a _ => (sum_sw _).symm.trans (sum_congr rfl fun j m => ?_)
  have l : sw j < 16 ∧ sw (sw j) = j := by have := mem_range.mp m; unfold sw; omega
  rw [mul_left_comm, ← smul_eq_C_mul, map_smul, BK, h.comp a _ l.1, Polynomial.map_mul, map_comp, mul_left_comm]
  simp only [Polynomial.map_add, Polynomial.map_pow, map_X]
  rw [lam_comp, ← BK, ← BK, g _ l.1, l.2, smul_eq_mul]; ring
theorem cmb_split (n) (t : ℕ → K) : cmb P.BK (16 * n) t = ∑ j ∈ range 16, (cmb P.BK n fun a => t (j + 16 * a)).comp (X ^ 16 + X) * P.BK j := by
  simp only [cmb, sum_split, Polynomial.sum_comp, mul_comp, C_comp, sum_mul]; rw [sum_comm]
  exact sum_congr rfl fun j m => sum_congr rfl fun a _ => by simp [BK, h.comp a j (mem_range.mp m), map_comp, mul_assoc]
/-- if y = Py / D is not a codeword, or the claim on it is false, D g2 differs from the descent of u^ Py -/
theorem gad_safe {D : F[X]} (D0 : D ≠ 0) (dD : D.natDegree ≤ P.r) {Py : K[X]} (dP : Py.degree < (16 * P.H + P.r : ℕ)) {A v}
    (hy : ∀ y, Py = D.map ι * cmb P.BK (16 * P.H) y → v ≠ dot (16 * P.H) A y) :
    Safe ε (fun b => D * cmb P.B (16 * P.H + 127) (P.dF b.2.2) ≠ ∑ a, desc (P.crd b.2.1 a) (P.uh b.1 * Py) * (X ^ 16 + X) ^ (a : ℕ)) (P.gad A v) := by
  have mK : Mon P.BK := h.mon.map ι
  obtain ⟨N, D', N0, dN, eN⟩ := conorm D0 (X ^ 16 + X)
  have y16 : (X ^ 16 + X : F[X]).natDegree = 16 := by compute_degree!
  have D1 : D' ≠ 0 := by rintro rfl; rw [mul_zero, eq_comm, comp_eq_zero_iff] at eN; exact eN.elim N0 fun e => by rw [e.2] at y16; simp at y16
  have dd := congrArg natDegree eN; rw [natDegree_mul D0 D1, natDegree_comp, y16] at dd
  have eK : D.map ι * D'.map ι = (N.map ι).comp (X ^ 16 + X) := by simpa [map_comp] using congrArg (Polynomial.map ι) eN
  obtain ⟨t, et⟩ := cmb_ex mK (16 * (P.r + P.H)) (D'.map ι * Py) (deg_mul_lt (natDegree_map_le) dP (by omega))
  refine Safe.bind (φ := fun o => ∀ m, o.2.1 = ∑ a ∈ range P.H, dot 16 (wt P.R.P o.1) (fun j => A (sw j + 16 * a)) * m a → ∃ p : K[X], p ≠ 0 ∧ p.degree < (P.r + P.H : ℕ) ∧
    ∀ z, p.eval z = (N.map ι).eval z * (cmb P.BK P.H m).eval z - lam z (P.uh o.1 * (D'.map ι * Py))) ?_ fun o x m => safe_check fun c => ?_
  · by_cases W : ∃ y, Py = D.map ι * cmb P.BK (16 * P.H) y
    · obtain ⟨y, ey⟩ := W
      refine (rr_safe P.dK (range P.H) (d := 1) (fun k f => f k) (fun n k f a => by simpa using a k) 0 0 _ (fun m l => by rw [show m = 4 by simpa using l]; exact h.R) (fun a j => A (sw j + 16 * a))
        (fun a j => y (sw j + 16 * a)) v [] fun e => hy y ey ?_).mono fun o z m c => ⟨N.map ι * cmb P.BK P.H fun a => m a - dot 16 (wt P.R.L o.1) fun j => y (sw j + 16 * a),
          mul_ne_zero (Polynomial.map_ne_zero N0) fun e => z ?_, deg_mul_lt natDegree_map_le (cmb_deg mK _ _) (by omega), fun z => ?_⟩
      · rw [e, dot, sum_split, sum_comm (s := range P.H), ← sum_sw]; simp [pdot, dot]
      · rw [c, sum_congr rfl fun a l => by rw [sub_eq_zero.mp (cmb_inj mK _ _ e a (mem_range.mp l))]]; simp [pdot, dot]
      · rw [ey, ← mul_assoc (D'.map ι), mul_comm (D'.map ι), eK, mul_left_comm, lam_comp, lam_cmb h]
        simp only [cmb, eval_mul, eval_finsetSum, eval_C, sub_mul, sum_sub_distrib, mul_sub]
    · obtain ⟨j, hj, n⟩ : ∃ j < 16, ∀ q : K[X], q.degree < P.H → (cmb P.BK (P.r + P.H) fun a => t (j + 16 * a)) ≠ N.map ι * q := by
        by_contra n; push Not at n
        choose! q dq eq using n
        choose! y ey using fun j l => cmb_ex mK _ _ (dq j l)
        refine W ⟨fun c => y (c % 16) (c / 16), mul_left_cancel₀ (Polynomial.map_ne_zero (f := ι) D1) ?_⟩
        rw [et, ← mul_assoc, mul_comm (D'.map ι), eK, cmb_split h, cmb_split h, mul_sum]
        refine sum_congr rfl fun j m => ?_
        have l := mem_range.mp m
        rw [eq j l, ey j l, mul_comp, mul_assoc]; congr; funext a; congr <;> omega
      obtain ⟨φ, p1, p2⟩ := dual _ _ _ n
      refine (rr_nz P.dK (d := 1) _ (fun m l => by rw [show m = 4 by simpa using l]; exact h.R) (fun j => φ (cmb P.BK (P.r + P.H) fun a => t (sw j + 16 * a))) v [] ⟨sw j, by unfold sw; simp; omega, by
        rwa [show sw (sw j) = j by unfold sw; omega]⟩).mono fun o z m _ => ⟨N.map ι * cmb P.BK P.H m - cmb P.BK (P.r + P.H) fun a => dot 16 (wt P.R.L o.1) fun j => t (sw j + 16 * a),
          fun e => z ?_, deg_sub_lt (deg_mul_lt natDegree_map_le (cmb_deg mK _ _) (by omega)) (cmb_deg mK _ _), fun z => by rw [et, lam_cmb h, eval_sub, eval_mul]⟩
      rw [← p2 _ (cmb_deg mK P.H m), sub_eq_zero.mp e]
      simp only [cmb, dot, ← smul_eq_C_mul, map_sum, map_smul, smul_eq_mul, mul_sum, sum_mul, mul_assoc]
      exact sum_comm
  obtain ⟨p, p0, dp, ep⟩ := x _ c
  refine safe_chal h.ze _ (poly_pr ((natDegree_lt_iff_degree_lt p0).mpr dp).le p0) fun ζ n => safe_check fun gd g2 => safe_check fun c2 e => n ?_
  have e := congrArg (fun q => lam ζ (D'.map ι * q.map ι)) e
  simp only [Polynomial.map_mul, ← mul_assoc] at e
  rw [mul_comm (D'.map ι), eK, lam_comp] at e
  rw [ep, ← c2, sub_eq_zero]
  refine Eq.trans (congrArg _ ?_) (e.trans (lam_mod _ ?_))
  · have : ∀ a j, j < 16 → lam ζ (P.BK (j + 16 * a)) = if j = 15 then (P.BK a).eval ζ else 0 := fun a j l => by
      rw [BK, h.comp a j l, Polynomial.map_mul, map_comp]
      simp only [Polynomial.map_add, Polynomial.map_pow, map_X]
      rw [lam_comp, ← BK, ← BK, lam_low _ ((mK j).2.trans_lt l)]
      split_ifs with y
      · rw [← y]; nth_rw 2 [← (mK j).2]; rw [(mK j).1.coeff_natDegree, mul_one]
      · rw [coeff_eq_zero_of_natDegree_lt (by rw [(mK j).2]; omega), mul_zero]
    rw [show 16 * P.H + 127 = 16 * (P.H + 7) + 15 by ring]
    simp only [cmb, Polynomial.map_sum, Polynomial.map_mul, map_C, map_sum (lam ζ)]
    simp only [← smul_eq_C_mul, map_smul, smul_eq_mul, ← BK.eq_1]
    rw [sum_range_add _ (16 * _), sum_split, sum_eq_zero (s := range 15) fun j m => by
      have l := mem_range.mp m; rw [add_comm, this _ j (by omega), if_neg (by omega), mul_zero], add_zero]
    exact sum_congr rfl fun a _ => by rw [sum_congr rfl fun j m => by rw [this a j (mem_range.mp m)]]; simp
  · rw [mul_left_comm, ← mul_sub]
    refine Dvd.dvd.mul_left ?_ _
    generalize P.uh o.1 * Py = q
    have : q = ∑ a, (desc (P.crd ζ a) q).map ι * C ζ ^ (a : ℕ) := by
      ext n; simp only [finsetSum_coeff, ← C_pow, coeff_mul_C, coeff_map, desc_coeff, h.crd ζ gd]
    nth_rw 2 [this]
    rw [Polynomial.map_sum, ← sum_sub_distrib]
    exact dvd_sum fun a _ => by
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, map_X, ← mul_sub]; exact (sub_dvd_pow_sub_pow _ _ _).mul_left _
/-- The commitment is knowledge sound round by round for any front that keeps false claims false (hW) and nonzero row vectors nonzero (hN). -/
theorem sound {front} {Rel : (ℕ → ℕ → F) → Prop}
    (hW : ∀ f, ¬ Rel f → Safe ε (fun a => a.2.2 ≠ dot (16 * P.H) a.2.1 fun c => ∑ i : Fin P.w, a.1 i * ι (f i c)) front)
    (hN : ∀ e : ℕ → F, (∃ i < P.w, e i ≠ 0) → Safe ε (fun a => ∑ i : Fin P.w, a.1 i * ι (e i) ≠ 0) front) :
    IOP.Safe ε (fun T o => Rel (P.ex T o)) (P.V front) [] := by
  intro u
  have mK : Mon P.BK := h.mon.map ι
  have As := h.As
  let U : Fin P.w → Fin P.n → F := fun i x => ((u x).map (P.dU · i)).getD 0
  have cnt := (Nat.cast_le (α := ℝ)).mpr (pin_basis (AlgebraicClosure K) h.mon h.pt U (fun x => ((u x).map P.d0).getD 0) (16 * P.H) P.r P.As (by omega) (by omega) h.e)
  rw [Nat.cast_mul, card_pr] at cnt
  refine (safe_andThen _ _).mpr (safe_chal h.seed _ ((le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))).mpr (le_of_mul_le_mul_right
    ((mul_right_comm _ _ _).le.trans (cnt.trans (le_of_eq ?_))) (Nat.cast_pos.mpr (by have := h.w0.2; simp; positivity)))) fun s n g => ?_)
  · have : (0 : ℝ) < Fintype.card Sd := Nat.cast_pos.mpr h.w0.2
    rw [← one_add_mul, show 1 + (P.w - 1) = P.w by have := h.w0.1; omega]; simp [div_pow, mul_pow]; field_simp
  by_cases ok : Rel (epsilon (P.Fit u s g))
  · refine (safe_true h.e0 _ fun _ => trivial).bind fun _ _ => (safe_true h.e0 _ fun _ => trivial).bind fun _ _ => (safe_true h.e0 _ fun _ => trivial).andThen
      fun _ _ => readF_safe _ _ _ fun _ _ => ?_
    split_ifs; exacts [ok, trivial]
  let A : Finset (Fin P.n) := {x | ∃ c, u x = some c ∧ P.Ag s g x c}
  by_cases hS : P.As ≤ #A
  swap
  · exact (safe_true h.e0 _ fun _ => trivial).bind fun _ _ => (safe_true h.e0 _ fun _ => trivial).bind fun _ _ => IOP.Safe.mono le_rfl (fun _ _ _ z => z.elim)
      (fin_safe h (lt_of_le_of_lt (card_le_card (t := A) fun x m => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp m).2.imp fun _ a => ⟨a.1, a.2.1⟩⟩) (by omega)))
  obtain ⟨D, hD⟩ : ∃ D : F[X], ∀ i, ∃ p, Sol P.pt (16 * P.H) P.r A (U i) D p := by
    by_contra z
    exact n ⟨_, cmb_deg mK _ (P.dG g), A, hS, fun x m => by obtain ⟨c, e, a⟩ := (mem_filter.mp m).2; simpa only [U, e, Option.map_some, Option.getD_some, Ag] using a, z⟩
  choose p hp using hD
  have D0 := (hp ⟨0, h.w0.1⟩).1; have dD := (hp ⟨0, h.w0.1⟩).2.1
  have on : ∀ {x : Fin P.n} {c}, u x = some c → P.Ag s g x c → ∀ i : Fin P.w, D.eval (P.pt x) * P.dU c i = (p i).eval (P.pt x) := fun {x c} e a i => by
    simpa only [U, e, Option.map_some, Option.getD_some] using (hp i).2.2.2 x (mem_filter.mpr ⟨mem_univ _, c, e, a⟩)
  have rts : ∀ (q : F[X]) (I : Finset (Fin P.n)) (n : ℕ), q ≠ 0 → q.degree < n → (∀ x ∈ I, q.eval (P.pt x) = 0) → #I < n := fun q I n a b c => by
    by_contra z; exact a (eq_zero_of_degree_lt_of_eval_index_eq_zero I h.pt.injOn (b.trans_le (by exact_mod_cast not_lt.mp z)) c)
  refine Safe.bind (φ := fun a => ∀ y, ∑ i : Fin P.w, (p i).map ι * C (a.1 i) = D.map ι * cmb P.BK (16 * P.H) y → a.2.2 ≠ dot (16 * P.H) a.2.1 y) ?_ fun a x => ?_
  · by_cases W : ∃ f, P.Fit u s g f
    · have fit := epsilon_spec W
      generalize epsilon (P.Fit u s g) = f at *
      have : ∀ i : Fin P.w, p i = D * cmb P.B (16 * P.H) (f i) := fun i => by
        by_contra z
        have := rts _ _ (sub_ne_zero.mpr z) (deg_sub_lt (hp i).2.2.1 (deg_mul_lt dD (cmb_deg h.mon _ _) le_rfl))
          (I := {x : Fin P.n | ∃ c, u x = some c ∧ P.Ag s g x c ∧ ∀ i < P.w, P.dU c i = (cmb P.B (16 * P.H) (f i)).eval (P.pt x)}) fun x m => by
          obtain ⟨c, e, a, b⟩ := (mem_filter.mp m).2; rw [eval_sub, eval_mul, ← b i i.2, on e a, sub_self]
        unfold Fit at fit; omega
      refine (hW f ok).mono fun a z y e c => z (c.trans (sum_congr rfl fun c m => congrArg _ (sub_eq_zero.mp (cmb_inj mK _ (fun c => y c - ∑ i : Fin P.w, a.1 i * ι (f i c)) ?_ c (mem_range.mp m)))))
      simp only [this, Polynomial.map_mul, mul_assoc, ← mul_sum] at e
      have := mul_left_cancel₀ (Polynomial.map_ne_zero D0) e
      simp only [cmb, map_sub, sub_mul, sum_sub_distrib, sub_eq_zero, map_sum, map_mul, sum_mul, Polynomial.map_sum, Polynomial.map_mul, map_C, BK] at this ⊢
      rw [← this, sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    · obtain ⟨i, n⟩ : ∃ i : Fin P.w, ∀ q : F[X], q.degree < (16 * P.H : ℕ) → p i ≠ D * q := by
        by_contra n; push Not at n
        choose q dq eq using n
        choose f ef using fun i => cmb_ex h.mon _ _ (dq i)
        refine W ⟨fun i => if l : i < P.w then f ⟨i, l⟩ else 0, hS.trans ((card_le_card fun x m => ?_).trans ((card_union_le _ {x | D.eval (P.pt x) = 0}).trans
          (Nat.add_le_add_left (Nat.lt_succ_iff.mp (rts D _ _ D0 ((natDegree_lt_iff_degree_lt D0).mp (by omega)) fun x m => (mem_filter.mp m).2)) _)))⟩
        obtain ⟨c, e, a⟩ := (mem_filter.mp m).2
        by_cases z : D.eval (P.pt x) = 0
        · simp [z]
        exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, c, e, a, fun i l => mul_left_cancel₀ z (by simp only [dif_pos l]; rw [← ef, ← eval_mul, ← eq, on e a ⟨i, l⟩])⟩)
      obtain ⟨φ, p1, p2⟩ := dual _ _ _ n
      refine (hN (fun i => if l : i < P.w then φ (p ⟨i, l⟩) else 0) ⟨i, i.2, by simpa using p1⟩).mono fun a z y e _ => z ((Module.forall_dual_apply_eq_zero_iff F _).mp fun ψ => ?_)
      have := p2 _ ((desc_deg ψ _).trans_lt (cmb_deg mK _ y))
      rw [← desc_mul, ← e, show desc ψ (∑ i : Fin P.w, (p i).map ι * C (a.1 i)) = ∑ i : Fin P.w, ψ (a.1 i) • p i by
        ext n; simp only [desc_coeff, finsetSum_coeff, coeff_mul_C, coeff_map, map_sum, ← Algebra.smul_def, map_smul, smul_eq_mul, coeff_smul, mul_comm (ψ _)]] at this
      simpa only [map_sum, map_smul, Fin.is_lt, dif_pos, mul_comm (a.1 _), ← Algebra.smul_def, smul_eq_mul, mul_comm (ψ _)] using this
  have dP : (∑ i : Fin P.w, (p i).map ι * C (a.1 i)).degree < (16 * P.H + P.r : ℕ) := (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun i _ => by
    rw [mul_comm]; exact deg_mul_lt (natDegree_C _).le (by rw [degree_map]; exact (hp i).2.2.1) le_rfl)
  refine (gad_safe h D0 dD dP x).bind fun b z => IOP.Safe.mono le_rfl (fun _ _ _ z => z.elim) (fin_safe h ((rts _ _ _ (sub_ne_zero.mpr z)
    (deg_sub_lt (deg_mul_lt dD (cmb_deg h.mon _ _) le_rfl) ((degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun j _ => ?_))) fun x m => ?_).trans_le (le_max_right _ _)))
  · rw [mul_comm]
    refine deg_mul_lt (d := 7 * 16) (natDegree_pow_le.trans (Nat.mul_le_mul (by omega) (by compute_degree))) ((desc_deg _ _).trans_lt
      (deg_mul_lt (d := 15) (natDegree_le_iff_degree_le.mpr (Order.le_of_lt_succ (cmb_deg mK 16 _))) dP le_rfl)) (by omega)
  · obtain ⟨c, e, a1, a2⟩ := (mem_filter.mp m).2
    simp only [eval_sub, eval_mul, a2, es, eval_finsetSum, desc_eval, eval_pow, eval_add, eval_X, eval_C, eval_map_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval, ← on e a1, mul_sum (univ : Finset (Fin 8)), sub_eq_zero]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← smul_eq_mul (D.eval _), ← map_smul, Algebra.smul_def]; congr 2
    simp only [mul_sum, map_mul]; exact sum_congr rfl fun _ _ => by ring
end SP
#print axioms SP.sound
end TowerProofs
