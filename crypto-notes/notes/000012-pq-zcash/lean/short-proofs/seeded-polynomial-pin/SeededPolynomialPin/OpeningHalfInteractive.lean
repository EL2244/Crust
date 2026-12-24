import SeededPolynomialPin.SetSizeTightness
import SeededPolynomialPin.EvaluationGadget
import StratifiedQueries
/-! The opening half, end to end, interactive model. -/
open Polynomial Finset EvaluationGadget
set_option linter.unusedSectionVars false
namespace OneTreeOpening

lemma avg_le {α : Type*} (A Z : Finset α) (f : α → ℚ) (n : ℕ) (b : ℚ) (hb : 0 ≤ b) (hZ : #Z ≤ n)
    (h1 : ∀ x, f x ≤ 1) (h2 : ∀ x ∈ A, x ∉ Z → f x ≤ b) : (∑ x ∈ A, f x) / #A ≤ n / #A + b := by
  classical
  rcases Nat.eq_zero_or_pos #A with h0 | h0
  · simpa [h0] using hb
  have hq : (0 : ℚ) < #A := by exact_mod_cast h0
  have hle : ∀ x ∈ A, f x ≤ (if x ∈ Z then 1 else 0) + b := by
    intro x hx
    split_ifs with h
    · linarith [h1 x]
    · simpa using h2 x hx h
  rw [div_le_iff₀ hq]
  refine (sum_le_sum hle).trans ?_
  have : (#(A.filter (· ∈ Z)) : ℚ) ≤ n := by
    exact_mod_cast (card_le_card fun x hx => (mem_filter.1 hx).2).trans hZ
  rw [sum_add_distrib, sum_boole, sum_const, nsmul_eq_mul, add_mul, div_mul_cancel₀ _ hq.ne']
  linarith

lemma avg_const {α : Type*} (A : Finset α) (f : α → ℚ) (b : ℚ) (hb : 0 ≤ b)
    (h : ∀ x, f x ≤ b) : (∑ x ∈ A, f x) / #A ≤ b := by
  apply div_le_of_le_mul₀ (by positivity) hb
  refine (sum_le_sum fun x _ => h x).trans (by simp [mul_comm])

variable {B F ι : Type} [Field B] [Field F] [Algebra B F] [Fintype F]

lemma val_const {mu : ℕ} (ν : ℕ → F) (P : List F → F[X])
    (fin : List F → (Fin mu → F) → F → ℚ) (b : ℚ) (hb : 0 ≤ b) (h1 : ∀ x y z, fin x y z ≤ b) :
    ∀ l hist U y, val ν P fin l hist U y ≤ b
  | [], _, _, _ => h1 _ _ _
  | R :: l, hist, U, y => by
    rw [EvaluationGadget.val]
    split_ifs
    · exact avg_const univ _ b hb fun ρ => val_const ν P fin b hb h1 l _ _ _
    · exact hb

/-- public parameters of the row rounds, the challenge b, the gadget and the queries -/
structure Par (B F ι : Type) [Field B] [Field F] [Algebra B F] where
  mu : ℕ
  H : ℕ
  pt : ι → B
  ν : ℕ → F
  /-- pad rule: radix, history, current l, column d ↦ the polynomial multiplying p_d in the message -/
  pad : ℕ → List F → (ℕ → F) → ℕ → F[X]
  lg : List ℕ
  e : Idx lg ≃ Fin mu
  Fo : Finset F
  pb : F → PowerBasis B F
  t : ℕ
  strata : Fin t → Finset ι

/-- deterministic adaptive prover for the row rounds, the challenge b, the gadget and the queries -/
structure Prover (B F : Type) [Field B] [Field F] where
  row : List F → F[X]
  e1 : List F → F
  e2 : List F → F
  e3 : List F → F
  sc : List F → F → List F → F[X]
  h : List F → F → List F → F[X]
  g2 : List F → F → List F → F → B[X]

noncomputable def Par.kTot (π : Par B F ι) : ℕ := π.mu * π.H + Module.finrank B F * π.mu - 1

open Classical in
/-- probability that one uniform query per stratum lands in A every time -/
noncomputable def qVal (π : Par B F ι) (A : Finset ι) : ℚ :=
  (#((Fintype.piFinset π.strata).filter fun q => ∀ i, q i ∈ A) : ℚ) / #(Fintype.piFinset π.strata)

open Classical in
/-- gadget checks and the queries; x ∈ S is the check of g at x -/
noncomputable def finQ (π : Par B F ι) (S : Finset ι) (V : ι → F) (bw : ℕ → F)
    (h : List F → F[X]) (g2 : List F → F → B[X]) (hist : List F) (u : Fin π.mu → F) (y : F) : ℚ :=
  if (h hist).degree < π.H ∧ ip π.H (foldW bw u) (h hist) = y then
    (∑ z ∈ π.Fo, if (g2 hist z).degree < π.kTot ∧
        coeffCheck π.mu (π.H + Module.finrank B F) z (g2 hist z) (h hist) then
      qVal π (S.filter fun x => (g2 hist z).eval (π.pt x) =
        piX (π.pb z) π.mu (π.pt x) (V x * (uhat u).eval (algebraMap B F (π.pt x)))) else 0) / #π.Fo
  else 0

open Classical in
/-- the challenge b (uniform in F, b = 0 rejected), then the gadget and the queries -/
noncomputable def valMerge (π : Par B F ι) (P : Prover B F) (S : Finset ι) (Vp Vm : ι → F)
    (hist : List F) (V : ι → F) (a l : ℕ → F) (c : F) : ℚ :=
  (∑ b : F, if b ≠ 0 then
    val π.ν (P.sc hist b) (finQ π S (fun x => V x + b * Vp x + b ^ 2 * Vm x)
      (fun d => a d + l d / b) (P.h hist b) (P.g2 hist b)) π.lg []
      (fun t j => if π.e t = j then 1 else 0)
      (c + b * P.e1 hist + P.e2 hist / b + b ^ 2 * P.e3 hist) else 0) / Fintype.card F

open Classical in
/-- Lagrange weight of node i at ρ -/
noncomputable def lw (ν : ℕ → F) (R : ℕ) (i : Fin R) : F[X] :=
  Lagrange.basis univ (fun i : Fin R => ν i) i

open Classical in
/-- padded row rounds, then the challenge b, the gadget and the queries: acceptance probability -/
noncomputable def valRows (π : Par B F ι) (P : Prover B F) (S : Finset ι) (Vp Vm : ι → F) :
    (lr : List ℕ) → List F → (Idx lr → ι → F) → (Idx lr → ℕ → F) → (ℕ → F) → F → ℚ
  | [], hist, V, a, l, c => valMerge π P S Vp Vm hist (V ()) (a ()) l c
  | R :: lr, hist, V, a, l, c =>
    if (P.row hist).natDegree ≤ 2 * (R - 1) ∧ ∑ i : Fin R, (P.row hist).eval (π.ν i) = c then
      (∑ ρ : F, valRows π P S Vp Vm lr (ρ :: hist)
        (fun t x => ∑ i, (lw π.ν R i).eval ρ * V (i, t) x)
        (fun t d => ∑ i, (lw π.ν R i).eval ρ * a (i, t) d)
        (fun d => (π.pad R hist l d).eval ρ) ((P.row hist).eval ρ)) / Fintype.card F
    else 0

section Const
variable (π : Par B F ι) (P : Prover B F) (S : Finset ι) (b : ℚ) (hb : 0 ≤ b)
  (hq : ∀ A ⊆ S, qVal π A ≤ b)
include hb hq

lemma finQ_const (V bw h g2 hist u y) : finQ π S V bw h g2 hist u y ≤ b := by
  classical
  unfold finQ
  split_ifs
  · refine avg_const _ _ b hb fun z => ?_
    split_ifs
    · exact hq _ (filter_subset _ _)
    · exact hb
  · exact hb

lemma valRows_const (Vp Vm : ι → F) : ∀ lr hist V a l c, valRows π P S Vp Vm lr hist V a l c ≤ b
  | [], hist, V, a, l, c => by
    refine avg_const univ _ b hb fun z => ?_
    split_ifs
    · exact val_const _ _ _ b hb (finQ_const π S b hb hq _ _ _ _) _ _ _ _
    · exact hb
  | R :: lr, hist, V, a, l, c => by
    rw [valRows]
    split_ifs
    · exact avg_const univ _ b hb fun ρ => valRows_const Vp Vm lr _ _ _ _ _
    · exact hb
end Const

lemma qVal_le_one (π : Par B F ι) (A : Finset ι) : qVal π A ≤ 1 := by
  classical
  unfold qVal
  exact div_le_one_of_le₀ (Nat.cast_le.2 (card_le_card fun q hq => by
    simp only [mem_filter] at hq; exact hq.1)) (by positivity)

/-- well-formed parameters; n = t m points are covered by t disjoint strata of size m -/
structure Par.OK (π : Par B F ι) (lr : List ℕ) (n : ℕ) : Prop where
  mu : π.mu ≠ 0
  pt : Function.Injective π.pt
  νg : ∀ R ∈ π.lg, Function.Injective fun i : Fin R => π.ν i
  νr : ∀ R ∈ lr, Function.Injective fun i : Fin R => π.ν i
  pad : ∀ R ∈ lr, ∀ hist l d, (π.pad R hist l d).natDegree ≤ 2 * (R - 1) ∧
    ∑ i : Fin R, (π.pad R hist l d).eval (π.ν i) = l d
  pb : ∀ z ∈ π.Fo, (π.pb z).gen = z
  disj : Pairwise fun i j => Disjoint (π.strata i) (π.strata j)
  size : ∃ m, (∀ i, #(π.strata i) = m) ∧ n = π.t * m

lemma Par.OK.tail {π : Par B F ι} {R lr n} (h : π.OK (R :: lr) n) : π.OK lr n :=
  { h with νr := fun R hR => h.νr R (by simp [hR]), pad := fun R hR => h.pad R (by simp [hR]) }

/-- query round -/
theorem rbr_query {π : Par B F ι} {lr n} (h : π.OK lr n) (A : Finset ι) (a : ℕ) (hA : #A ≤ a) :
    qVal π A ≤ ((a : ℚ) / n) ^ π.t := by
  classical
  obtain ⟨m, hm, hn⟩ := h.size
  have := LayeredSumcheck.StratifiedQueries.equal π.strata h.disj m n hm (by simpa using hn) A a hA
  rw [Fintype.card_fin] at this
  rw [← Rat.cast_le (K := ℝ), qVal]
  push_cast
  convert this

/-- N is the numerator of V over D on S -/
def Num (π : Par B F ι) (r : ℕ) (S : Finset ι) (D : B[X]) (V : ι → F) (N : F[X]) : Prop :=
  N.degree < (π.mu * π.H + r : ℕ) ∧
    ∀ x ∈ S, algebraMap B F (D.eval (π.pt x)) * V x = N.eval (algebraMap B F (π.pt x))

lemma Num.sum {π : Par B F ι} {r S D} {κ : Type*} [Fintype κ] {V : κ → ι → F} {N : κ → F[X]}
    (h : ∀ i, Num π r S D (V i) (N i)) (c : κ → F) :
    Num π r S D (fun x => ∑ i, c i * V i x) (∑ i, C (c i) * N i) := by
  constructor
  · rw [← mem_degreeLT]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [C_mul']
    exact Submodule.smul_mem _ _ (mem_degreeLT.2 (h a).1)
  · intro x hx
    rw [eval_finsetSum, Finset.mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [eval_mul, eval_C, ← (h a).2 x hx]; ring

noncomputable def Par.epsGadget (π : Par B F ι) (r n a : ℕ) : ℚ :=
  ((π.lg.map fun R => 2 * (R - 1)).sum : ℕ) / (Fintype.card F : ℚ)
    + (((r + π.H - 1 : ℕ) : ℚ) / #π.Fo + ((a : ℚ) / n) ^ π.t)

lemma Par.epsGadget_nonneg (π : Par B F ι) (r n a : ℕ) : 0 ≤ π.epsGadget r n a := by
  unfold Par.epsGadget; positivity

/-- the gadget checks and the queries, for a numerator with no polynomial solution of the claim -/
theorem gadget_query_bound {π : Par B F ι} {n r a : ℕ} {lr : List ℕ} (hπ : π.OK lr n) {S : Finset ι} {D : B[X]}
    (hD : D ≠ 0) (hDr : D.natDegree ≤ r) {V N} (hN : Num π r S D V N) (ha : π.kTot + r - 1 ≤ a)
    (bw : ℕ → F) (y : F)
    (hbad : ¬ ∃ G : F[X], G.degree < (π.mu * π.H : ℕ) ∧ N = D.map (algebraMap B F) * G ∧
      ip (π.mu * π.H) bw G = y) (P h : List F → F[X]) (g2 : List F → F → B[X]) :
    val π.ν P (finQ π S V bw h g2) π.lg [] (fun t j => if π.e t = j then 1 else 0) y
      ≤ π.epsGadget r n a := by
  classical
  obtain ⟨Nm, E, hNm, hNd, hE⟩ := exists_norm π.mu hD
  have hNm' : Nm.map (algebraMap B F) ≠ 0 := Polynomial.map_ne_zero hNm
  have hE' : expand F π.mu (Nm.map (algebraMap B F))
      = D.map (algebraMap B F) * E.map (algebraMap B F) := by
    rw [← map_expand, hE, Polynomial.map_mul]
  apply val_le (H := π.H) hNm' (E.map (algebraMap B F) * N) bw π.ν P _ _ _ (by positivity) _ π.lg hπ.νg
  · rwa [step_init hπ.mu hNm' hE']
  · exact finQ_const π S 1 zero_le_one (fun A _ => qVal_le_one π A) _ _ _ _
  · intro hist u y hn
    unfold finQ
    split_ifs with hc
    · obtain ⟨Z, hZ, hZ'⟩ := final_checks_sound hπ.mu hD hDr hNm hNd hE hN.1 (S.image π.pt)
        (Function.extend π.pt V 0) (by
          intro x0 hx0
          obtain ⟨x, hx, rfl⟩ := mem_image.1 hx0
          rw [hπ.pt.extend_apply]; exact hN.2 x hx) u hc.1
        (fun he => hn ⟨fun _ => h hist, fun _ => ⟨hc.1, he⟩, by simpa using hc.2⟩)
      refine avg_le _ Z _ _ _ (by positivity) hZ (fun z => ?_) fun z hz hzZ => ?_
      · split_ifs
        · exact qVal_le_one _ _
        · exact zero_le_one
      · split_ifs with h12
        · obtain ⟨h1, h2⟩ := h12
          refine rbr_query hπ _ a ?_
          rw [Par.kTot, (π.pb z).finrank] at h1 ha
          rw [(π.pb z).finrank] at h2
          have := hZ' (π.pb z) (by rwa [hπ.pb z hz]) _ h1 (by rwa [hπ.pb z hz]) _
            (image_subset_image (filter_subset (fun x => (g2 hist z).eval (π.pt x) =
              piX (π.pb z) π.mu (π.pt x) (V x * (uhat u).eval (algebraMap B F (π.pt x)))) S)) (by
              intro x0 hx0
              obtain ⟨x, hx, rfl⟩ := mem_image.1 hx0
              rw [queryCheck, hπ.pt.extend_apply]; exact (mem_filter.1 hx).2)
          rw [card_image_of_injective _ hπ.pt] at this
          exact le_trans (Nat.le_sub_one_of_lt (by convert this)) ha
        · positivity
    · positivity

/-- state function of the row rounds and the merge at b ("not doomed") -/
def Alive {J : Type*} [Fintype J] (k : ℕ) (D Np Nm : F[X]) (N : J → F[X]) (a : J → ℕ → F)
    (l : ℕ → F) (c : F) : Prop :=
  ∃ p : F[X], p.degree < k ∧ Np = D * p ∧ Nm ∈ SeededPinCounts.PolyK D k ∧ Holds k D N a (c - ip k l p)

noncomputable def ipL (k : ℕ) (a : ℕ → F) : F[X] →ₗ[F] F where
  toFun := ip k a
  map_add' p q := by simp [ip, mul_add, sum_add_distrib]
  map_smul' c p := by simp [ip, Finset.mul_sum, mul_left_comm]

/-- the merge at b: at most 3 nonzero b leave the doomed set -/
theorem rbr_b {k : ℕ} {D : F[X]} (hD : D ≠ 0) (Np Nm N : F[X]) (a l : ℕ → F) (c e1 e2 e3 : F)
    (hn : ¬ Alive k D Np Nm (fun _ : Unit => N) (fun _ => a) l c) :
    ∃ Z : Finset F, #Z ≤ 3 ∧ ∀ b ∉ Z, b ≠ 0 → ¬ ∃ G : F[X], G.degree < k ∧
      N + b • Np + b ^ 2 • Nm = D * G ∧
      ip k (fun d => a d + l d / b) G = c + b * e1 + e2 / b + b ^ 2 * e3 := by
  classical
  by_cases h : N ∉ SeededPinCounts.PolyK D k ∨ Np ∉ SeededPinCounts.PolyK D k ∨ Nm ∉ SeededPinCounts.PolyK D k
  · refine ⟨_, (SeededPinCounts.mask_fold _ N Np Nm h).trans (by omega), ?_⟩
    rintro b hb - ⟨G, h1, h2, -⟩
    exact hb (mem_filter.2 ⟨mem_univ _, G, h1, h2⟩)
  · push Not at h
    obtain ⟨⟨f, hf, rfl⟩, ⟨p, hp, rfl⟩, ⟨m, hm, rfl⟩⟩ := h
    refine ⟨_, SeededPinCounts.merge_b_sound (ipL k a) (ipL k l) f p m c e1 e2 e3 (fun e => hn
      ⟨p, hp, rfl, ⟨m, hm, rfl⟩, fun _ => f, fun _ => ⟨hf, rfl⟩, by
        have e' : ip k a f + ip k l p = c := e
        simpa using eq_sub_of_add_eq e'⟩), ?_⟩
    rintro b hb hb0 ⟨G, -, h2, h3⟩
    have : f + b • p + b ^ 2 • m = G := by
      apply mul_left_cancel₀ hD
      rw [← h2]; simp [mul_add]
    refine hb (mem_filter.2 ⟨mem_univ _, hb0, ?_⟩)
    rw [this, ← h3]
    change ip k a G + b⁻¹ * ip k l G = _
    simp only [ip, Finset.mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun d _ => by ring

/-- at most 2(R-1) challenges of a padded row round leave the doomed set -/
theorem rbr_row {J : Type*} [Fintype J] {k R : ℕ} {D : F[X]} (hD : D ≠ 0) (Np Nm : F[X])
    (ν : ℕ → F) (hν : Function.Injective fun i : Fin R => ν i)
    (N : Fin R × J → F[X]) (a : Fin R × J → ℕ → F) (l : ℕ → F) (c : F)
    (hn : ¬ Alive k D Np Nm N a l c) (pad : ℕ → F[X])
    (hpad : ∀ d, (pad d).natDegree ≤ 2 * (R - 1) ∧ ∑ i : Fin R, (pad d).eval (ν i) = l d)
    (s : F[X]) (hs : s.natDegree ≤ 2 * (R - 1)) (hc : ∑ i : Fin R, s.eval (ν i) = c) :
    ∃ Z : Finset F, #Z ≤ 2 * (R - 1) ∧ ∀ ρ ∉ Z, ¬ Alive k D Np Nm
      (fun t => ∑ i, C ((lw ν R i).eval ρ) * N (i, t))
      (fun t d => ∑ i, (lw ν R i).eval ρ * a (i, t) d) (fun d => (pad d).eval ρ) (s.eval ρ) := by
  classical
  by_cases h : ∃ p : F[X], p.degree < k ∧ Np = D * p ∧ Nm ∈ SeededPinCounts.PolyK D k
  · obtain ⟨p, hp, rfl, hm⟩ := h
    have hev : ∀ ρ, (s - ∑ d ∈ range k, C (p.coeff d) * pad d).eval ρ
        = s.eval ρ - ip k (fun d => (pad d).eval ρ) p := by
      intro ρ; simp [ip, eval_finsetSum, mul_comm]
    obtain ⟨Z, hZ, hZ'⟩ := round_abs hD (fun i : Fin R => ν i) (lw ν R)
      (fun i => by rw [lw, Lagrange.natDegree_basis hν.injOn (mem_univ i)]; simp)
      (fun i i' => by
        split_ifs with e
        · subst e; exact Lagrange.eval_basis_self hν.injOn (mem_univ i)
        · exact Lagrange.eval_basis_of_ne (v := fun i : Fin R => ν i) e (mem_univ i')) N a (c - ip k l p)
      (fun hh => hn ⟨p, hp, rfl, hm, hh⟩) (s - ∑ d ∈ range k, C (p.coeff d) * pad d)
      ((natDegree_sub_le _ _).trans (max_le hs (natDegree_sum_le_of_forall_le _ _ fun d _ =>
        (natDegree_C_mul_le _ _).trans (hpad d).1))) (by
        simp only [hev, sum_sub_distrib, hc, ip]
        rw [sum_comm]
        simp only [← Finset.sum_mul, fun d => (hpad d).2])
    refine ⟨Z, hZ, fun ρ hρ ⟨p', _, e, _, hh⟩ => hZ' ρ hρ ?_⟩
    rw [hev, mul_left_cancel₀ hD e]; exact hh
  · exact ⟨∅, by simp, fun ρ _ ⟨p, h1, h2, h3, _⟩ => h ⟨p, h1, h2, h3⟩⟩

/-- the row rounds, the merge at b and the queries, from a doomed state -/
theorem valRows_le {π : Par B F ι} {n r am : ℕ} (P : Prover B F) {S : Finset ι} {D : B[X]}
    (hD : D ≠ 0) (hDr : D.natDegree ≤ r) (ha : π.kTot + r - 1 ≤ am) {Vp Vm Np Nm}
    (hp : Num π r S D Vp Np) (hm : Num π r S D Vm Nm) :
    ∀ (lr : List ℕ), π.OK lr n → ∀ hist V a l c (N : Idx lr → F[X]), (∀ t, Num π r S D (V t) (N t)) →
      ¬ Alive (π.mu * π.H) (D.map (algebraMap B F)) Np Nm N a l c →
      valRows π P S Vp Vm lr hist V a l c ≤
        (((lr.map fun R => 2 * (R - 1)).sum + 3 : ℕ) : ℚ) / Fintype.card F + π.epsGadget r n am
  | [], hπ, hist, V, a, l, c, N, hN, hn => by
    obtain ⟨Z, hZ, hZ'⟩ := rbr_b (Polynomial.map_ne_zero hD) Np Nm (N ()) (a ()) l c
      (P.e1 hist) (P.e2 hist) (P.e3 hist) hn
    refine avg_le univ Z _ _ _ (π.epsGadget_nonneg _ _ _) hZ (fun b => ?_) fun b _ hb => ?_
    · split_ifs
      · exact val_le_one _ _ _ (finQ_const π S 1 zero_le_one (fun A _ => qVal_le_one π A) _ _ _ _)
          _ _ _ _
      · exact zero_le_one
    · split_ifs with hb0
      · refine gadget_query_bound (lr := []) hπ hD hDr ?_ ha _ _ (hZ' b hb hb0) _ _ _
        have := Num.sum (V := ![V (), Vp, Vm]) (N := ![N (), Np, Nm])
          (fun i => by fin_cases i <;> [exact hN (); exact hp; exact hm]) ![1, b, b ^ 2]
        simpa [Fin.sum_univ_three, smul_eq_C_mul] using this
      · exact π.epsGadget_nonneg _ _ _
  | R :: lr, hπ, hist, V, a, l, c, N, hN, hn => by
    have h8 := π.epsGadget_nonneg r n am
    rw [valRows]
    split_ifs with hc
    · obtain ⟨Z, hZ, hZ'⟩ := rbr_row (J := Idx lr) (Polynomial.map_ne_zero hD) Np Nm π.ν
        (hπ.νr R (by simp)) N a l c hn _ (hπ.pad R (by simp) hist l) _ hc.1 hc.2
      refine (avg_le univ Z _ _ _ (by positivity) hZ
        (fun ρ => valRows_const π P S 1 zero_le_one (fun A _ => qVal_le_one π A) _ _ _ _ _ _ _ _)
        fun ρ _ hρ => valRows_le P hD hDr ha hp hm lr hπ.tail _ _ _ _ _ _
          (fun t => Num.sum (fun i => hN (i, t)) _) (hZ' ρ hρ)).trans (le_of_eq ?_)
      simp only [List.map_cons, List.sum_cons, card_univ, Nat.cast_add]
      ring
    · positivity

variable {w : ℕ} {α : Type} [Fintype α]

/-- extraction succeeds: |S| ≥ A*, every row's fraction P_i/D is a polynomial q_i of degree < k over B
(U_i = q_i on S off the ≤ r roots of D), and the f-rows satisfy the word claim -/
def Extracts {J : Type*} [Fintype J] (pt : ι → B) (k r As : ℕ) (U : Fin w → ι → B) (S : Finset ι)
    (rf : J → Fin w) (a : J → ℕ → F) (c0 : F) (q : Fin w → B[X]) : Prop :=
  As ≤ #S ∧ (∀ i, (q i).degree < k) ∧ (∃ D, ∀ i, SeededPinCounts.Sol pt k r S (U i) D (D * q i)) ∧
    ∑ t, ip k (a t) ((q (rf t)).map (algebraMap B F)) = c0

/-- the extracted rows depend on (U, S) only, not on the claim -/
theorem Extracts.unique {J : Type*} [Fintype J] {pt : ι → B} (hpt : Function.Injective pt) {k r As : ℕ}
    (hA : k + 2 * r + 1 ≤ As) {U : Fin w → ι → B} {S} {rf : J → Fin w} {a a' : J → ℕ → F} {c c' q q'}
    (h : Extracts pt k r As U S rf a c q) (h' : Extracts pt k r As U S rf a' c' q') : q = q' := by
  obtain ⟨h1, -, ⟨D, hD⟩, -⟩ := h
  obtain ⟨-, -, ⟨D', hD'⟩, -⟩ := h'
  funext i
  have := SeededPinCounts.pin_unique hpt (by omega) (hD i) (hD' i)
  apply mul_left_cancel₀ (mul_ne_zero (hD i).1 (hD' i).1)
  linear_combination -this

/-- acceptance probability of the row rounds, the merge at b and the queries on the committed rows -/
noncomputable def acc (π : Par B F ι) (P : Prover B F) (U : Fin w → ι → B) (S : Finset ι)
    (θ : α → F) {lr : List ℕ} (rf : Idx lr → Fin w) (rp rm : α → Fin w)
    (a : Idx lr → ℕ → F) (c0 : F) : ℚ :=
  valRows π P S (fun x => ∑ j, θ j * algebraMap B F (U (rp j) x))
    (fun x => ∑ j, θ j * algebraMap B F (U (rm j) x)) lr []
    (fun t x => algebraMap B F (U (rf t) x)) a 0 c0

/-- after g, for a set S that is small or has a common denominator -/
theorem after_g {π : Par B F ι} {lr : List ℕ} {n r As : ℕ} (hπ : π.OK lr n) (P : Prover B F)
    (hw : 0 < w) (U : Fin w → ι → B) (S : Finset ι) {θ : α → F} (hθ : LinearIndependent B θ)
    (rf : Idx lr → Fin w) (rp rm : α → Fin w)
    (hcov : ∀ i, (∃ t, rf t = i) ∨ (∃ j, rp j = i) ∨ ∃ j, rm j = i)
    (hS : As ≤ #S → ∃ D : B[X], ∀ i, ∃ Q, SeededPinCounts.Sol π.pt (π.mu * π.H) r S (U i) D Q)
    (a : Idx lr → ℕ → F) (c0 : F) (hn : ¬ ∃ q, Extracts π.pt (π.mu * π.H) r As U S rf a c0 q) :
    acc π P U S θ rf rp rm a c0 ≤
      (((lr.map fun R => 2 * (R - 1)).sum + 3 : ℕ) : ℚ) / Fintype.card F
        + π.epsGadget r n (max As (π.kTot + r) - 1) := by
  by_cases hA : As ≤ #S
  · obtain ⟨D, hD⟩ := hS hA
    choose Q hQ using hD
    have hD0 := (hQ ⟨0, hw⟩).1
    have hnum : ∀ i, Num π r S D (fun x => algebraMap B F (U i x)) ((Q i).map (algebraMap B F)) :=
      fun i => ⟨by rw [degree_map]; exact (hQ i).2.2.1, fun x hx => by
        rw [eval_map_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval,
          ← (hQ i).2.2.2 x hx, map_mul]⟩
    refine valRows_le P hD0 (hQ ⟨0, hw⟩).2.1 (by omega) (Num.sum (fun j => hnum (rp j)) θ)
      (Num.sum (fun j => hnum (rm j)) θ) lr hπ _ _ _ _ _ _ (fun t => hnum (rf t)) ?_
    rintro ⟨p, h1, h2, h3, g, hg, hy⟩
    simp only [C_mul'] at h2 h3
    have hall : ∀ i, Q i ∈ SeededPinCounts.PolyK D (π.mu * π.H) := by
      intro i
      rcases hcov i with ⟨t, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact SeededPinCounts.comp_poly (F := F) (θ := fun _ : Unit => 1)
          (by rw [linearIndependent_unique_iff]; exact one_ne_zero) D _
          (fun _ => Q (rf t)) ⟨g t, (hg t).1, by simpa using (hg t).2⟩ ()
      · exact SeededPinCounts.comp_poly hθ D _ (fun j => Q (rp j)) ⟨p, h1, h2⟩ j
      · exact SeededPinCounts.comp_poly hθ D _ (fun j => Q (rm j)) h3 j
    choose q hq1 hq2 using hall
    refine hn ⟨q, hA, hq1, ⟨D, fun i => hq2 i ▸ hQ i⟩, ?_⟩
    have : ∀ t, (q (rf t)).map (algebraMap B F) = g t := fun t => by
      apply mul_left_cancel₀ (Polynomial.map_ne_zero (f := algebraMap B F) hD0)
      rw [← Polynomial.map_mul, ← hq2]; exact (hg t).2
    simp only [this, hy]
    simp [ip]
  · refine (valRows_const π P S _ (by positivity) (fun A hAS => rbr_query hπ A
      (max As (π.kTot + r) - 1) (by have := card_le_card hAS; omega)) _ _ _ _ _ _ _ _).trans ?_
    unfold Par.epsGadget
    rw [← add_assoc, ← add_assoc]
    exact le_add_of_nonneg_left (by positivity)

/-- the pad rule with radix 2, nodes 0 and 1 and characteristic 2 meets Par.OK.pad -/
theorem pad_exp2 [CharP F 2] (l : ℕ → F) (j0 j2 d : ℕ) :
    let q : F[X] := C (l d) * X + C (if d = j0 then 1 else 0) + C (if d = j2 then 1 else 0) * (X + X ^ 2)
    q.natDegree ≤ 2 * (2 - 1) ∧ ∑ i : Fin 2, q.eval ((i : ℕ) : F) = l d := by
  intro q
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  constructor
  · simp only [q]; compute_degree
  · simp only [q, Fin.sum_univ_two, eval_add, eval_mul, eval_C, eval_X, eval_pow]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
    linear_combination ((if d = j0 then (1 : F) else 0) + (if d = j2 then 1 else 0)) * h2
end OneTreeOpening
#print axioms OneTreeOpening.rbr_row
#print axioms OneTreeOpening.rbr_b
#print axioms OneTreeOpening.rbr_query
#print axioms OneTreeOpening.gadget_query_bound
#print axioms OneTreeOpening.after_g
#print axioms OneTreeOpening.Extracts.unique
#print axioms OneTreeOpening.pad_exp2
