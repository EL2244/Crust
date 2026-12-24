import LayeredKeccakJoin
import FlatFrontEndSteps
import BinaryFieldTower

/-! Every layered circuit of quadratic gates on bits with a staged program gives a format of the front end. -/
open Finset Module
namespace SampledLists.BuiltInstances
open MaskedFront Pt PinProtocolCounts
abbrev Z2 := ZMod 2
variable {K G Wr Tm I : Type} [Field K] [Fintype K] [Algebra Z2 K] [Fintype G] [DecidableEq G]
  [Fintype Wr] [DecidableEq Wr] [Fintype Tm] [DecidableEq Tm] [Fintype I] {l : ℕ}

def upb (K : Type) [Field K] [Algebra Z2 K] (b : G → Z2) : G → K := fun g => algebraMap Z2 K (b g)
noncomputable def lft (K : Type) [Field K] [Algebra Z2 K] (f : Dual Z2 (G → Z2)) : Dual K (G → K) :=
  ∑ g, algebraMap Z2 K (f (Pi.single g 1)) • LinearMap.proj g
lemma lft_up (f : Dual Z2 (G → Z2)) (b) : lft K f (upb K b) = algebraMap Z2 K (f b) := by
  conv_rhs => rw [← univ_sum_single b, map_sum, map_sum]
  simp only [lft, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, upb, smul_eq_mul, ← map_mul]
  exact sum_congr rfl fun g _ => by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
lemma lft_zero : lft K (0 : Dual Z2 (G → Z2)) = 0 := by simp [lft]
/-- U ↦ Σ_g U_g f_g -/
noncomputable def pullb (K : Type) [Field K] [Algebra Z2 K] (f : G → Dual Z2 (G → Z2)) :
    Dual K (G → K) →ₗ[K] Dual K (G → K) := (LinearMap.pi fun g => lft K (f g)).dualMap
lemma pullb_up (f : G → Dual Z2 (G → Z2)) (U b) : pullb K f U (upb K b) = U (upb K fun g => f g b) :=
  congrArg U (funext fun g => lft_up _ _)

/-- a layer of gates Σ_p lf_p rt_gp + ln_g + cs_g, left operands placed in Cube h × Fin n -/
structure Gt (G : Type) where
  P : Type
  fin : Fintype P
  lf : P → Dual Z2 (G → Z2)
  rt : P → G → Dual Z2 (G → Z2)
  ln : G → Dual Z2 (G → Z2)
  cs : G → Z2
  (h n : ℕ)
  pl : P → Cube h × Fin n
  inj : Function.Injective pl
instance (g : Gt G) : Fintype g.P := g.fin
/-- t = 1 for a call, 0 for an absent call (no constants) -/
def Gt.ev (Γ : Gt G) (t : G → Z2) (b : G → Z2) (g : G) : Z2 := ∑ p, Γ.lf p b * Γ.rt p g b + Γ.ln g b + t g * Γ.cs g

/-- Circuit and program.  Layer i ≤ N has depth d = i+1.  dp w = the layer at which w is pulled (sums)
or whose wires it reads (views): N+1 outside feed and for Out, 0 for views of In, z.  sg t = stage - 1. -/
structure Circ (K G Wr Tm I : Type) [Field K] [Algebra Z2 K] (l N : ℕ) where
  Γ : ℕ → Gt G
  live : Cube l → G → Z2
  c0 : Cube l → G → Z2
  p : Prog K Wr Tm
  sum : Wr → Bool
  M : Wr → Cube l → Dual K (G → K)
  (rk dp : Wr → ℕ)
  sg : Tm → ℕ
  hco : ∀ w u, p.co w u ≠ 0 → rk u < rk w ∧ dp u ≤ dp w
  hct : ∀ w t, p.ct w t ≠ 0 → rk (p.lf t) < rk w ∧ rk (p.rt t) < rk w ∧ sg t ≤ dp w
  hdp : ∀ w, dp w ≤ N + 1
  hsg : ∀ t, sg t ≤ N ∧ dp (p.rt t) < sg t
  pl : ∀ i, Tm → Cube l × Cube (Γ i).h × Fin (Γ i).n
  uc : ∀ i, Cube l → Cube (Γ i).h → Fin (Γ i).n → Option Wr
  huc : ∀ i c a j u, uc i c a j = some u → dp u < i ∧ ∀ q, (Γ i).pl q ≠ (a, j)
  hpl : ∀ t, uc (sg t) (pl (sg t) t).1 (pl _ t).2.1 (pl _ t).2.2 = some (p.lf t)
  (g f : ℕ)
  row : Cube g → Option Wr
  bX : I → K
  ind : LinearIndependent Z2 bX
  /-- junction bit (j,i): the sum of its two sides -/
  je : Cube f → I → Dual Z2 (G → Z2)

namespace Circ
variable {N : ℕ} (C : Circ K G Wr Tm I l N) (b : Cube l → G → Z2)
def bw : ℕ → Cube l → G → Z2
  | 0 => b
  | i + 1 => fun c => (C.Γ i).ev (C.live c) (bw i c)
def stepv (v : Wr → K) (w : Wr) : K :=
  if C.sum w then C.p.k w + C.p.co w ⬝ᵥ v + ∑ t, C.p.ct w t * (v (C.p.lf t) * v (C.p.rt t))
  else ∑ c, C.M w c (upb K (C.bw b (C.dp w) c))
def val : Wr → K := (C.stepv b)^[univ.sup C.rk + 1] 0
lemma iter_eq : ∀ n v v' w, C.rk w < n → (C.stepv b)^[n] v w = (C.stepv b)^[n] v' w
  | 0, _, _, _, h => by omega
  | n + 1, v, v', w, h => by
    simp only [Function.iterate_succ_apply', stepv, dotProduct]
    congr 2
    · congr 1
      refine sum_congr rfl fun u _ => ?_
      by_cases e : C.p.co w u = 0
      · simp [e]
      · rw [iter_eq n v v' u (by have := C.hco w u e; omega)]
    · refine sum_congr rfl fun t _ => ?_
      by_cases e : C.p.ct w t = 0
      · simp [e]
      · have := C.hct w t e
        rw [iter_eq n v v' _ (by omega), iter_eq n v v' (C.p.rt t) (by omega)]
/-- val is THE solution of the program's equations -/
theorem val_iff (v : Wr → K) : C.stepv b v = v ↔ v = C.val b := by
  have k : ∀ w, C.rk w < univ.sup C.rk + 1 := fun w => Nat.lt_succ_of_le (le_sup (mem_univ w))
  refine ⟨fun h => funext fun w => ?_, ?_⟩
  · rw [← Function.iterate_fixed h (univ.sup C.rk + 1)]; exact C.iter_eq b _ _ _ _ (k w)
  · rintro rfl; funext w
    rw [val, ← Function.iterate_succ_apply' (C.stepv b), Function.iterate_succ_apply]
    exact C.iter_eq b _ _ _ _ (k w)

noncomputable def pulls (i : ℕ) : List Wr :=
  (univ.filter fun w => C.sum w ∧ C.dp w = i).toList.mergeSort fun a b => C.rk b ≤ C.rk a
lemma mem_pulls {i w} : w ∈ C.pulls i ↔ C.sum w ∧ C.dp w = i := by simp [pulls]
def views (i : ℕ) : Finset Wr := univ.filter fun w => ¬ C.sum w ∧ C.dp w = i
noncomputable def lay (i : ℕ) : Lay K (G → K) Wr Tm l where
  e := if i = N then 3 else 2
  h := (C.Γ i).h
  n := (C.Γ i).n
  pulls := C.pulls i
  Y a j := lft K (Function.extend (C.Γ i).pl (C.Γ i).lf 0 (a, j))
  R a j := pullb K (Function.extend (C.Γ i).pl (C.Γ i).rt 0 (a, j))
  lin := pullb K (C.Γ i).ln
  cst c := upb K (C.live c * (C.Γ i).cs)
  S := univ.filter fun t => C.sg t = i
  pl := C.pl i
  uc := C.uc i
  cover c a j h := by
    obtain ⟨u, e⟩ := Option.ne_none_iff_exists'.1 h
    rw [Function.extend_apply' _ _ _ (not_exists.2 (C.huc i c a j u e).2)]; exact lft_zero
  free c a j h := by
    obtain ⟨u, e⟩ := Option.ne_none_iff_exists'.1 h
    rw [Function.extend_apply' _ _ _ (not_exists.2 (C.huc i c a j u e).2)]
    ext U g; simp [pullb, lft_zero, LinearMap.pi_zero]
  Vw := C.views i
  M := C.M
noncomputable def top : Top K (G → K) Wr l :=
  ⟨C.g, C.f, C.row, fun j => ∑ i, C.bX i • lft K (C.je j i), C.pulls (N + 1), C.views (N + 1), C.M⟩

lemma sums {i w} (h : w ∈ C.pulls i) : IsSum C.p (C.val b) w := by
  have := congrFun ((C.val_iff b _).2 rfl) w
  rw [stepv, ite_eq_left (C.mem_pulls.1 h).1] at this
  exact this.symm
lemma vws {i w} (h : w ∈ C.views i) : C.val b w = ∑ c, C.M w c (upb K (C.bw b i c)) := by
  have := congrFun ((C.val_iff b _).2 rfl) w
  rw [stepv, ite_eq_right (mem_filter.1 h).2.1, (mem_filter.1 h).2.2] at this
  exact this.symm
theorem lay_true (i : ℕ) : (C.lay i).True C.p (C.val b) (fun c => upb K (C.bw b (i + 1) c))
    fun c => upb K (C.bw b i c) := by
  refine ⟨fun U c => ?_, fun _ => C.sums b, fun _ => C.vws b, fun t ht => ?_⟩
  · simp only [lay, lft_up, pullb_up, ← smul_eq_mul, ← map_smul, ← map_sum, ← map_add]
    congr 1; funext g
    simp only [upb, bw, Gt.ev, Pi.mul_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← map_mul, ← map_sum,
      ← map_add]
    congr 3
    refine (Fintype.sum_of_injective _ (C.Γ i).inj _ (fun z => Function.extend (C.Γ i).pl (C.Γ i).lf 0 z
      (C.bw b i c) * Function.extend (C.Γ i).pl (C.Γ i).rt 0 z g (C.bw b i c)) (fun z h => ?_)
      fun q => ?_).trans (Fintype.sum_prod_type _)
    · rw [Function.extend_apply' _ _ _ h]; simp
    · simp only [(C.Γ i).inj.extend_apply]
  · obtain rfl : C.sg t = i := (mem_filter.1 ht).2
    exact C.hpl t

lemma pull_inv (i : ℕ) : ∀ (L : List Wr) (a : Sup Wr Tm), L.Pairwise (fun a b => C.rk b ≤ C.rk a) →
    (∀ w ∈ L, C.dp w = i ∧ ∀ u, C.sum u → C.dp u = i → C.rk u < C.rk w → u ∈ L) →
    (∀ u ∈ a.1, C.dp u ≤ i ∧ (C.sum u → C.dp u = i → u ∈ L)) → (∀ t ∈ a.2, C.sg t ≤ i) →
    (∀ u ∈ (L.foldl (pullS C.p) a).1, u ∉ C.views i → C.dp u < i) ∧ ∀ t ∈ (L.foldl (pullS C.p) a).2, C.sg t ≤ i
  | [], a, _, _, h, h' => ⟨fun u e n => lt_of_le_of_ne (h u e).1 fun z => n (mem_filter.2
      ⟨mem_univ _, fun s => by simpa using (h u e).2 s z, z⟩), h'⟩
  | w :: L, a, s, c, h, h' => by
    obtain ⟨s1, s2⟩ := List.pairwise_cons.1 s
    obtain ⟨c1, c2⟩ := c w (by simp)
    have k : ∀ u, C.sum u → C.dp u = i → C.rk u < C.rk w → u ∈ L := fun u x y z =>
      (List.mem_cons.1 (c2 u x y z)).resolve_left (by rintro rfl; omega)
    refine pull_inv i L _ s2 (fun w' e => ⟨(c w' (by simp [e])).1, fun u x y z => k u x y
      (z.trans_le (s1 w' e))⟩) ?_ ?_
    · rintro u (⟨e, n⟩ | e)
      · exact ⟨(h u e).1, fun x y => (List.mem_cons.1 ((h u e).2 x y)).resolve_left n⟩
      · exact ⟨c1 ▸ (C.hco w u e).2, fun x y => k u x y (C.hco w u e).1⟩
    · rintro t (e | e)
      exacts [h' t e, c1 ▸ (C.hct w t e).2.2]
lemma pulls_inv (i : ℕ) (a : Sup Wr Tm) (h : ∀ u ∈ a.1, C.dp u ≤ i) (h' : ∀ t ∈ a.2, C.sg t ≤ i) :
    (∀ u ∈ ((C.pulls i).foldl (pullS C.p) a).1, u ∉ C.views i → C.dp u < i) ∧
      ∀ t ∈ ((C.pulls i).foldl (pullS C.p) a).2, C.sg t ≤ i :=
  C.pull_inv i _ a (by
    simpa only [pulls, decide_eq_true_eq] using List.pairwise_mergeSort (le := fun a b => decide (C.rk b ≤ C.rk a))
      (by simp only [decide_eq_true_eq]; omega) (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _)
    (fun w e => ⟨(C.mem_pulls.1 e).2, fun u x y _ => C.mem_pulls.2 ⟨x, y⟩⟩)
    (fun u e => ⟨h u e, fun x y => C.mem_pulls.2 ⟨x, y⟩⟩) h'
lemma sups_inv : ∀ d (a : Sup Wr Tm), (∀ u ∈ a.1, C.dp u < d) → (∀ t ∈ a.2, C.sg t < d) →
    sups C.p C.lay d a = (∅, ∅)
  | 0, _, h, h' => Prod.ext (Set.eq_empty_of_forall_notMem fun u e => by simpa using h u e)
      (Set.eq_empty_of_forall_notMem fun u e => by simpa using h' u e)
  | d + 1, a, h, h' => by
    obtain ⟨k1, k2⟩ := C.pulls_inv d a (fun u e => Nat.le_of_lt_succ (h u e)) fun u e => Nat.le_of_lt_succ (h' u e)
    refine sups_inv d _ ?_ fun t e => lt_of_le_of_ne (k2 t e.1) fun z => e.2 (mem_filter.2 ⟨mem_univ _, z⟩)
    rintro u (e | ⟨c, x, y, e⟩ | ⟨t, e, rfl⟩)
    exacts [k1 u e.1 e.2, (C.huc d c x y u e).1, (mem_filter.1 e).2 ▸ (C.hsg t).2]
/-- the depth conditions give the load test -/
theorem sched : sups C.p C.lay (N + 1) (C.top.sup C.p) = (∅, ∅) :=
  C.sups_inv _ _ (fun u e => (C.pulls_inv (N + 1) _ (fun u _ => C.hdp u) (by simp)).1 u e.1 e.2)
    fun t _ => Nat.lt_succ_of_le (C.hsg t).1
/-- rows are 0 and junction bits agree -/
def Rel : Prop := (∀ i w, C.row i = some w → C.val b w = 0) ∧ ∀ c j i, C.je j i (C.bw b (N + 1) c) = 0
end Circ

variable {F J Im Ω X Qs U ι : Type} [Field F] [Fintype F] [Algebra Z2 F] [Algebra F K] [IsScalarTower Z2 F K]
  [Fintype J] [DecidableEq J] [Fintype Im] [DecidableEq Im] [Fintype Ω] [Fintype Qs] [Fintype U] [DecidableEq U]
  [Fintype ι] [DecidableEq ι] {N r lr lc m : ℕ} (hF : finrank Z2 F = 32) (e : Basis U Z2 F) (hr : r ≤ 2 ^ lr)
  (C : X → Circ K G Wr Tm I l N) (cell : Cube l → G → Option (Fin r × Fin (2 ^ lc) × Fin (m + 1) × U))
  (ξ : Ω → J → K) (φ : Ω → J → Fin r → K) (Zs : Finset K) (im : Im → Fin r) (pos : Qs → Finset F)
/-- row(c): constants of V and committed bits -/
def rowb (st : X) (B : Fin r → Fin (2 ^ lc) → Fin (m + 1) → U → Z2) (c : Cube l) (g : G) : Z2 :=
  (C st).c0 c g + (cell c g).elim 0 fun a => B a.1 a.2.1 a.2.2.1 a.2.2.2
noncomputable def kd := mkKD hF e hr (mkXP lc 0 0 ξ φ (fun st _ _ =>
    (front (C st).p (C st).top (C st).lay (N + 1)).bind fun s =>
      ret { s with v := s.v - ∑ c, ten eqw s.τ c * s.U c (upb K ((C st).c0 c)) }) (fun _ s => s.ok) Zs im pos)
  (fun s i a j u => ∑ c, ten eqw s.τ c * s.U c fun g => if cell c g = some (i, a, j, u) then 1 else 0) (·.v)
noncomputable def fmt : Fmt (kd hF e hr C cell ξ φ Zs im pos) N where
  p st := (C st).p
  A st := (C st).top
  Ls st := (C st).lay
  x st B i c := upb K ((C st).bw (rowb C cell st B) i c)
  val st B := (C st).val (rowb C cell st B)
  cst st c := upb K ((C st).c0 c)
  emb i a j u c g := if cell c g = some (i, a, j, u) then 1 else 0
  lay st B i _ := ⟨(C st).lay_true _ i, by simp only [Circ.lay]; split_ifs <;> omega⟩
  top st := by simp [Circ.lay]
  sums st B _ := (C st).sums _
  outs st B _ := (C st).vws _
  sched st := (C st).sched
  row st B c := by
    funext g
    simp only [upb, Circ.bw, rowb, map_add, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rcases cell c g with _ | ⟨i, a, j, u⟩ <;> simp [ite_and]
  mid _ _ _ := rfl
  ck _ _ := id
  vl _ := rfl
  wt _ _ _ _ _ := rfl
theorem fmt_rel (st B) : (fmt hF e hr C cell ξ φ Zs im pos).Rel st B ↔ (C st).Rel (rowb C cell st B) :=
  and_congr Iff.rfl (forall₂_congr fun c j => by
    show (∑ i, (C st).bX i • lft K ((C st).je j i)) (upb K _) = 0 ↔ _
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, lft_up, smul_eq_mul]
    rw [FlatSoundness.packed_zero (C st).ind, funext_iff]; rfl)

/-- 1, X, .., X^(n-1) are independent over F2 for a generator X -/
theorem powers_ex : ∃ x : K, LinearIndependent Z2 fun i : Fin (finrank Z2 K) => x ^ (i : ℕ) := by
  have : Module.Finite Z2 K := Module.Finite.of_finite
  let B := Field.powerBasisOfFiniteOfSeparable Z2 K
  refine ⟨B.gen, ?_⟩
  rw [B.finrank]
  simpa only [← B.basis_eq_pow] using B.basis.linearIndependent

/-- **The front end with the back end of KD, no format hypothesis left** -/
theorem layered_front_inst (hK : finrank F K = 4) (τ : K →+ Z2) (hτ : (Zk τ).Nonempty) {η κ a σ0 : ℕ} {εp εg εQ : ℚ}
    (hk : κ + 1 = 2 ^ lc * (m + 1)) (hpin : ∀ (x : ι → F) v, SampledLists.PinOK (Fin η → F) ξ φ x v κ a 4 σ0 εp εg)
    (hQ : ∀ A : Finset F, A.card < a → UniformProbability.Pr (fun q => pos q ⊆ A) ≤ εQ) (hQ0 : 0 ≤ εQ) :
    let D := kd hF e hr C cell ξ φ (Zk τ) im pos
    Holds id (D.form.xtree ι η κ a εp (((m + σ0 : ℕ) : ℚ) / (2 ^ 127 : ℕ)) εg εQ
      fun st acc π => acc → ∃ x, π = (1, fun i => asmX D.P0.T D.P0.Xc (D.comp x i)) ∧
        (∀ i, (π.2 i).natDegree ≤ κ) ∧ (C st).Rel (rowb C cell st (D.bits x))) := by
  have := layered_front_k (fmt hF e hr C cell ξ φ (Zk τ) im pos) le_rfl le_rfl hk hpin (by norm_num)
    ((Zk_ok hF hK).1 τ) hQ hQ0
  simp only [fmt_rel] at this
  rw [← (Zk_ok hF hK).2.1 τ hτ]
  exact this
end SampledLists.BuiltInstances
#print axioms SampledLists.BuiltInstances.layered_front_inst
#print axioms SampledLists.BuiltInstances.Circ.val_iff
#print axioms SampledLists.BuiltInstances.powers_ex
