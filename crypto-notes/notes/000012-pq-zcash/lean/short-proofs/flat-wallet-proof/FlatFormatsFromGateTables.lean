import FlatFrontBackJoin
import LayeredCircuitFormat

/-! Every gate table T_l = A B + C with glue rows gives a format of the flat proof.  W = bit wires × one accumulator a
glue row; the accumulators carry "outputs on c sides" (weights set after eta). -/
open Polynomial Finset Module
namespace SampledLists.BuiltInstances
open MaskedFront Pt PinProtocolCounts Fold FlatSoundness
variable {K G Row Z Pp I : Type} [Field K] [Fintype K] [Algebra Z2 K] [Fintype G] [DecidableEq G]
  [Fintype Row] [DecidableEq Row] [Fintype Z] [DecidableEq Z] [Fintype Pp] [DecidableEq Pp] [Fintype I]
  {l hc f : ℕ}

/-- one layer.  bp: bit position (operands A, B, feeding the gates tg); else glue entry or tail pad
(operands ga, gb with three coordinates in Y, feeding the rows gr).  C also carries the words. -/
structure TL (K G H : Type) [Field K] [AddCommGroup H] [Module K H] (l f : ℕ) where
  (h n : ℕ)
  bp : Cube h → Fin n → Bool
  (A B : Cube h → Fin n → Dual Z2 (G → Z2))
  tg : Cube h → Fin n → G → Z2
  C : G → Dual Z2 (G → Z2)
  /-- weight Y^(t mod 3) th^z of a gate in a glue row -/
  ow : Cube f → G → K[X]
  how : ∀ j g, (ow j g).natDegree ≤ 4
  (ga gb : Cube l → Cube h → Fin n → Fin 3 → Dual K H)
  gr : Cube h → Fin n → Cube f → K
  gc : Cube l → Cube f → Fin 3 → Dual K H
  pE : Fin l → Fin 2 → Dual K H
  pH : Fin h → Dual K H × Dual K H
  ck : Cube h → Dual Z2 (G → Z2)
  Fm : Cube 2 → Dual K H
  pub : Cube 2 → K

section
variable {H : Type} [AddCommGroup H] [Module K H] (t : TL K G H l f)
abbrev WW (K G : Type) (f : ℕ) := (G → K) × (Cube f → K)
noncomputable def pv (g : Fin 3 → Dual K H) (ω : H) : K[X] := ∑ s : Fin 3, monomial s (g s ω)
def at3 (η : K) (g : Fin 3 → Dual K H) : Dual K H := ∑ s : Fin 3, η ^ (s : ℕ) • g s
lemma pv_eval (η : K) (g : Fin 3 → Dual K H) (ω) : at3 η g ω = (pv g ω).eval η := by
  simp [pv, at3, eval_finsetSum, mul_comm]
lemma pv_deg (g : Fin 3 → Dual K H) (ω) : (pv g ω).natDegree ≤ 2 :=
  natDegree_sum_le_of_forall_le _ _ fun s _ => (natDegree_monomial_le _).trans (by omega)
noncomputable def TL.io (η : K) : (G → K) →ₗ[K] WW K G f :=
  .prod .id (.pi fun j => ∑ g, (t.ow j g).eval η • .proj g)
noncomputable def TL.lay (η : K) : FlatSoundness.Lay K (WW K G f) H l where
  h := t.h
  n := t.n
  f := 2
  εt := 4 / Fintype.card K
  ep a i := if t.bp a i then t.io η (upb K (t.tg a i)) else (0, t.gr a i)
  A a i := if t.bp a i then lft K (t.A a i) ∘ₗ .fst _ _ _ else 0
  B a i := if t.bp a i then lft K (t.B a i) ∘ₗ .fst _ _ _ else 0
  C := t.io η ∘ₗ (.pi fun g => lft K (t.C g)) ∘ₗ .fst _ _ _ + .inr _ _ _ ∘ₗ .snd _ _ _
  gA c a i := if t.bp a i then 0 else at3 η (t.ga c a i)
  gB c a i := if t.bp a i then 0 else at3 η (t.gb c a i)
  gC c := .inr _ _ _ ∘ₗ .pi fun j => at3 η (t.gc c j)
  pE := t.pE
  pH := t.pH
  Ck a := lft K (t.ck a) ∘ₗ .fst _ _ _
  Fm := t.Fm
  pub := t.pub
/-- T_l = A B + C -/
def TL.ev (b : G → Z2) (g : G) : Z2 :=
  ∑ a, ∑ i, (if t.bp a i then t.A a i b * t.B a i b * t.tg a i g else 0) + t.C g b
/-- what the layer adds to glue row j: o, a b, c -/
noncomputable def TL.gl (ω : H) (c : Cube l) (b : G → Z2) (j : Cube f) : K[X] :=
  ∑ g, algebraMap Z2 K (t.ev b g) • t.ow j g +
    ∑ a, ∑ i, (if t.bp a i then 0 else t.gr a i j • (pv (t.ga c a i) ω * pv (t.gb c a i) ω)) + pv (t.gc c j) ω
lemma TL.gl_deg (ω c b j) : (t.gl ω c b j).natDegree ≤ 4 := by
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
    (natDegree_sum_le_of_forall_le _ _ fun g _ => (natDegree_smul_le _ _).trans (t.how j g))
    (natDegree_sum_le_of_forall_le _ _ fun a _ => natDegree_sum_le_of_forall_le _ _ fun i _ => ?_)))
    ((pv_deg _ _).trans (by omega)))
  split_ifs
  · simp
  · exact (natDegree_smul_le _ _).trans (natDegree_mul_le.trans (add_le_add (pv_deg _ _) (pv_deg _ _)))
lemma TL.gate (η : K) (ω : H) (b : Cube l → G → Z2) (P : Cube l → Cube f → K[X]) :
    (t.lay η).Gate ω (fun c => (upb K (t.ev (b c)), fun j => (P c j + t.gl ω c (b c) j).eval η))
      fun c => (upb K (b c), fun j => (P c j).eval η) := fun c => by
  have e : upb K (t.ev (b c)) = ∑ a, ∑ i, (if t.bp a i then (lft K (t.A a i) (upb K (b c)) *
      lft K (t.B a i) (upb K (b c))) • upb K (t.tg a i) else 0) + fun g => lft K (t.C g) (upb K (b c)) := by
    funext g
    simp [upb, TL.ev, lft_up, apply_ite (algebraMap Z2 K), ite_apply]
  trans t.io η (upb K (t.ev (b c))) + ((∑ a, ∑ i, if t.bp a i then 0 else
    (at3 η (t.ga c a i) ω * at3 η (t.gb c a i) ω) • (0, t.gr a i)) +
    ((0, fun j => (P c j).eval η) + (0, fun j => at3 η (t.gc c j) ω)))
  · ext j
    · simp [TL.io, Prod.fst_sum, apply_ite Prod.fst]
    · simp [TL.io, Prod.snd_sum, apply_ite Prod.snd, TL.gl, eval_finsetSum, pv_eval, upb, ite_apply,
        apply_ite (eval η), mul_comm]
      simp only [Algebra.smul_def, mul_comm]
      ring
  · rw [e, map_add, add_add_add_comm, map_sum, ← sum_add_distrib]
    refine congrArg₂ _ (sum_congr rfl fun a _ => ?_) (add_assoc _ _ _).symm
    rw [map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases k : t.bp a i <;> simp [TL.lay, k]
end

/-- tables, layout and loader output -/
structure Tab (K G Row Z Pp I : Type) [Field K] [Algebra Z2 K] (l hc : ℕ) where
  (f ns hu : ℕ)
  nm : Nm l f ↪ Fin ns × Fin 8
  T : ℕ → TL K G (Hd K Row Pp hc) l f
  bX : I → K
  ind : LinearIndependent Z2 bX
  je : Cube f → I → Dual Z2 (G → Z2)
  pQ : Fin 2 → Pp
  wp : G → Option (Cube hu × Z)
  u0 : Cube hu
  th : Z → K
  kap : Cube l → Cube hu → Z → Z2
  rf : Cube l → Cube hu → Cube hc × Row → Z2
  k0 : ∀ c, kap c u0 = 0
  r0 : ∀ c, rf c u0 = 0
  pa : Fin hu → Pp × Pp
  pb : Fin hc → Pp × Pp

namespace Tab
variable (τ : Tab K G Row Z Pp I l hc) (b : Cube hc × Row → Z → Z2) (pad : Pp → K)
def bw : ℕ → Cube l → G → Z2
  | 0 => fun c g => (τ.wp g).elim 0 fun a => τ.kap c a.1 a.2 + ∑ s, τ.rf c a.1 s * b s a.2
  | i + 1 => fun c => (τ.T i).ev (bw i c)
def om : Hd K Row Pp hc := (fun c => upb K (b c) ⬝ᵥ τ.th, pad, 1)
noncomputable def Gl : ℕ → Cube l → Cube τ.f → K[X]
  | 0 => 0
  | i + 1 => fun c j => Gl i c j + (τ.T i).gl (τ.om b pad) c (τ.bw b i c) j
lemma Gl_deg : ∀ i c j, (τ.Gl b pad i c j).natDegree ≤ 4
  | 0, _, _ => by simp [Gl]
  | i + 1, c, j => (natDegree_add_le _ _).trans (max_le (Gl_deg i c j) (TL.gl_deg ..))
def Chk : Prop := ∀ i < 4, (∀ c a, (τ.T i).ck a (τ.bw b i c) = 0) ∧ ∀ j, (τ.T i).Fm j (τ.om b pad) = (τ.T i).pub j
/-- closing rows, glue rows mod Y³+Y+1, check rows, public forms -/
def Rel : Prop := ((∀ c h i, τ.je h i (τ.bw b 4 c) = 0) ∧ ∀ c j, X ^ 3 + X + 1 ∣ τ.Gl b pad 4 c j) ∧ τ.Chk b pad
end Tab

/-- f is a parameter of W -/
noncomputable def Tab.fr (τ : Tab K G Row Z Pp I l hc) : Fr K (WW K G τ.f) Row Z Pp l hc where
  f := τ.f
  g := 8
  ns := τ.ns
  dq := 2
  dS := 4
  N := 4
  hu := τ.hu
  nm := τ.nm
  ε0 := 10 / Fintype.card K
  ε1 := 4 / Fintype.card K
  m := X ^ 3 + X + 1
  Jn h := (∑ i, τ.bX i • lft K (τ.je h i)) ∘ₗ .fst _ _ _
  Jg j := .proj j ∘ₗ .snd _ _ _
  pQ := τ.pQ
  Ls η i := (τ.T i).lay η
  emb := .inl _ _ _ ∘ₗ .pi fun g => (τ.wp g).elim 0 fun a => .proj a.2 ∘ₗ .proj (φ := fun _ => Z → K) a.1
  u0 := τ.u0
  th := τ.th
  kap c u := upb K (τ.kap c u)
  rf c u := upb K (τ.rf c u)
  pa := τ.pa
  pb := τ.pb
lemma Tab.ok (τ : Tab K G Row Z Pp I l hc) : τ.fr.OK := by
  have d : (X ^ 3 + X + 1 : K[X]).natDegree = 3 := by compute_degree!
  refine ⟨τ.nm.injective, ?_, le_rfl, fun _ _ _ => ?_, by show Monic (X ^ 3 + X + 1); monicity!,
    by show 0 < natDegree (X ^ 3 + X + 1); omega, by show natDegree (X ^ 3 + X + 1) + 2 = 5; omega,
    fun c => funext fun _ => by simp [fr, upb, τ.k0], fun c => funext fun _ => by simp [fr, upb, τ.r0]⟩
  · exact div_le_div_of_nonneg_right (by norm_num [fr]) (by positivity)
  · exact div_le_div_of_nonneg_right (by norm_num [fr, TL.lay]) (by positivity)
lemma Tab.wires (τ : Tab K G Row Z Pp I l hc) (b pad) : τ.fr.Wires (fun c => upb K (b c)) pad
    (fun η i c => (upb K (τ.bw b i c), fun j => (τ.Gl b pad i c j).eval η))
    (fun c h => ∑ i, τ.bX i * algebraMap Z2 K (τ.je h i (τ.bw b 4 c))) (τ.Gl b pad 4) := by
  refine ⟨fun η i _ => (τ.T i).gate η _ _ _, fun η => ?_, fun η c h => ?_, fun _ _ _ => rfl, τ.Gl_deg b pad 4⟩
  · ext c g
    · show algebraMap Z2 K ((τ.wp g).elim _ _) = ((τ.wp g).elim (0 : Dual K _) _) _
      cases τ.wp g
      · exact map_zero _
      · simp [Fr.wd, fr, upb, Algebra.smul_def]
    · exact eval_zero
  · simp [fr, lft_up]

variable {F R J Ω X Qs U ι : Type} [Field F] [Fintype F] [Algebra Z2 F] [Algebra F K] [IsScalarTower Z2 F K]
  [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J] [Fintype Ω] [Fintype Qs] [Fintype U] [DecidableEq U]
  [Fintype ι] [DecidableEq ι] {m n : ℕ}

/-- Everything but pins and queries.  The statement enters through the public values. -/
structure Shape (F K G Row Z I R X U : Type) [Field F] [Field K] [Fintype K] [Algebra Z2 F] [Algebra Z2 K]
    [Algebra F K] (l hc m n : ℕ) where
  hF : finrank Z2 F = 32
  hK : finrank F K = 4
  e : Basis U Z2 K
  et : K
  het : et ∈ Aset K
  hn : 2 ≤ n
  rR : R
  yi : Fin 7 → R × Fin (2 ^ m) × Fin n
  τ0 : Tab K G Row Z (R × Fin (2 ^ m) × Fin n) I l hc
  pub : X → ℕ → Cube 2 → K
  cl : Cube hc × Row → Z → Option ((R × Fin (2 ^ m) × Fin n) × U)

namespace Shape
variable (S : Shape F K G Row Z I R X U l hc m n) (ξ : Ω → J → K) (φ : Ω → J → R → K) (pos : Qs → Finset F)
def τ (st : X) : Tab K G Row Z (R × Fin (2 ^ m) × Fin n) I l hc :=
  { S.τ0 with T := fun i => { S.τ0.T i with pub := S.pub st i } }
noncomputable def bits (om : R × Fin (2 ^ m) × Fin n → K) (c : Cube hc × Row) (z : Z) : Z2 :=
  (S.cl c z).elim 0 fun a => S.e.repr (om a.1) a.2
noncomputable def fd := mkFD S.hF S.hK S.e S.het S.hn (mkXP m (4 * n - 1) (8 * n - 1) ξ φ
  (fun st _ _ => (S.τ st).fr.run) (fun _ s => s.ok) (Aset K) Fin.elim0 pos) rfl S.rR S.yi
  (fun s p u => ∑ c, ∑ z, if S.cl c z = some (p, u) then s.Wt c z else 0) (·.pw) (·.v)
noncomputable def fmt : FlatSoundness.Fmt (S.fd ξ φ pos) (WW K G S.τ0.f) l where
  P st := (S.τ st).fr
  ok st := (S.τ st).ok
  cl := S.cl
  x := _
  E := _
  Gl := _
  Chk st om := (S.τ st).Chk (S.bits om) om
  bit om c := upb K (S.bits om c)
  hbit om c z := by unfold upb bits; cases S.cl c z; exacts [map_zero _, rfl]
  wires st om := (S.τ st).wires _ om
  chk st om η := forall₂_congr fun i _ => and_congr (forall₂_congr fun c a =>
    ((map_eq_zero (algebraMap Z2 K)).symm.trans (by rw [← lft_up]; rfl))) Iff.rfl
  mid _ _ _ := rfl
  ck _ _ := id
  vl _ := rfl
  pw _ := rfl
  wt _ _ _ := rfl
theorem rel (st om) : (S.fmt ξ φ pos).Rel st om ↔ (S.τ st).Rel (S.bits om) om :=
  and_congr (and_congr (funext_iff.trans (forall_congr' fun _ => funext_iff.trans (forall_congr' fun _ =>
    (packed_zero S.τ0.ind _).trans funext_iff))) Iff.rfl) Iff.rfl
end Shape

/-- shapes exist (built on the zero table) -/
theorem shape_ex (hF : finrank Z2 F = 32) (hK : finrank F K = 4) (hn : 2 ≤ n) (rR : R) :
    Nonempty (Shape F K G Row Z (Fin (finrank Z2 K)) R X (Fin (finrank Z2 K)) l hc m n) := by
  have : Module.Finite Z2 K := Module.Finite.of_finite
  obtain ⟨et, het⟩ := et_ex hF hK
  obtain ⟨x, hx⟩ := powers_ex (K := K)
  obtain ⟨nm⟩ : Nonempty (Nm l 6 ↪ Fin (l + 1) × Fin 8) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  have p : R × Fin (2 ^ m) × Fin n := (rR, ⟨0, by positivity⟩, ⟨0, by omega⟩)
  exact ⟨⟨hF, hK, finBasis _ _, et, het, hn, rR, fun _ => p, ⟨6, l + 1, 7, nm, fun _ =>
    ⟨10, 3, fun _ _ => true, 0, 0, 0, 0, 0, by simp, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, _, hx, 0, fun _ => p,
    fun _ => none, fun _ => true, 0, 0, 0, fun _ => rfl, fun _ => rfl, fun _ => (p, p), fun _ => (p, p)⟩,
    0, fun _ _ => none⟩⟩

end SampledLists.BuiltInstances
#print axioms SampledLists.BuiltInstances.Shape.rel
#print axioms SampledLists.BuiltInstances.shape_ex
