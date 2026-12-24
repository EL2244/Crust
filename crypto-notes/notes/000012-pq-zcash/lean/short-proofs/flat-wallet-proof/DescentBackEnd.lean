import LayeredKeccakJoin
import PinRowChecker

/-! The proof with a descent back end: one pin in K0 with uniform φ, field map, descent, block fold over Kp. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts PinRoundKnowledge Fold Pt
open UniformProbability (Pr Pr_mono Pr_false)

section Fixed
variable {F R K : Type} [Field F] [Fintype R] [DecidableEq R] [Field K] [Algebra F K] [Fintype K]
theorem gen_unif (A : Finset K) (hN : 0 < A.card) {D : ℕ} (hA : ∀ ξ ∈ A, D ≤ (minpoly F ξ).natDegree) (δm : ℕ) :
    SGen F (fun (ω : Unit → A × (R → K)) j => (ω j).1.1) (fun ω j => (ω j).2) D δm 0
      fun δ om => Ecal (fun _ : Unit => A.card) (δ + 0) (1 / Fintype.card K + om) := by
  classical
  have : Module.Finite F K := Module.Finite.of_finite
  refine ⟨(Pr_false fun ω h => h (sep_of (fun j => hA _ (ω j).1.2) (Function.injective_of_subsingleton _))).le,
    fun _ _ _ => Ecal_nonneg _ _ (by positivity), fun δ _ b b0 hd om h0 _ => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 b0
  have k : Pr (fun o : A × (R → K) => ∑ i, o.2 i * aeval o.1.1 (b i) = 0) ≤
      (δ : ℚ) / A.card + 1 / Fintype.card K := by
    refine (Pr_step (fun ξ : A => ((b i).map (algebraMap F K)).eval ξ.1 = 0) _ (c := 1 / Fintype.card K)
      (by positivity) fun ξ h => ?_).trans (add_le_add ?_ le_rfl)
    · exact Pr_aff (d := fun i => aeval ξ.1 (b i)) (c := 0) (.inl fun z => h (by
        rw [eval_map_algebraMap]; exact congrFun z i))
    · rw [Pr_sub A fun a => ((b i).map (algebraMap F K)).eval a = 0]
      gcongr
      exact (roots_le A (by simpa using hi)).trans (natDegree_map_le.trans (hd i))
  have := prod_mom' (O := fun _ : Unit => A × (R → K)) (fun _ o => ∑ i, o.2 i * aeval o.1.1 (b i) = 0) h0
    (fun _ => (δ : ℚ) / A.card + (1 / Fintype.card K + om)) fun j => by
      rw [← add_assoc]; exact add_le_add k le_rfl
  exact this.trans (prod_Ecal (fun _ : Unit => A.card) (fun _ => δ) (fun _ => hN) (by simp) (by simp)
    (by positivity))

/-- the pin (ξ of degree t, φ uniform) with its counts -/
def CertT (n k a L t η l0 l1 D' s0 : ℕ) : Prop :=
  ∀ (F ι R K : Type) [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R]
    [Field K] [Algebra F K] [Fintype K] (A : Finset K),
    Fintype.card F = 2 ^ L → finrank F K = t → Fintype.card ι = n →
    (∀ ξ ∈ A, t ≤ (minpoly F ξ).natDegree) → 2 ^ (L * t - 1) ≤ A.card → ∀ (x : ι → F) (v : ι → R → F),
    SampledLists.PinOK (Fin η → F) (fun (ω : Unit → A × (R → K)) j => (ω j).1.1) (fun ω j => (ω j).2)
      x v (k - 1) a D' s0 (1 / 2 ^ l0) (1 / 2 ^ l1)
theorem certT_of (r : Row) (H : r.OK) {n k a L t η l0 l1 D' s0 : ℕ}
    (h : (r.n = n ∧ r.κ = k - 1 ∧ r.a = a ∧ r.L = L ∧ r.D = t ∧ r.η = η ∧ r.l0 = l0 ∧ r.l1 = l1 ∧
      r.D' = D' ∧ r.s0 = s0) ∧ r.p = 1 ∧ r.lp = L * t - 1 ∧
      (1 / 2 ^ (L * t) + 2 ^ r.lτ / 2 ^ (L * η * t) : ℚ) * 2 ^ (L * t) * 2 ^ 20 ≤ r.off) :
    CertT n k a L t η l0 l1 D' s0 := by
  obtain ⟨⟨rfl, hk, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h1, h2, h3⟩ := h
  intro F ι R K _ _ _ _ _ _ _ _ _ A hF hK hι hA hN x v
  have cK : (Fintype.card K : ℚ) = 2 ^ (r.L * r.D) := by
    rw [Module.card_eq_pow_finrank (K := F), hK, hF, pow_mul]; simp
  rw [← hk]
  refine H.pinOK hF hι (by simp [h1]) (by omega) (by simpa [h2] using hN) (by positivity) (le_trans ?_ h3)
    (gen_unif A (lt_of_lt_of_le (by positivity) hN) hA (r.κ + 2 * r.t0)) (by omega) x v
  rw [← cK]
  simp only [Nat.cast_zero, zero_add, univ_unique, sum_singleton]
  gcongr; exact card_le_univ A
end Fixed

section Desc
variable {K I : Type} [Field K] [Fintype K] [Fintype I] (fr : RingAut K)
/-- descent with any steps h: send ep → x; v := v - fr^h ep + x ep; G_o += x fr^-h G_(o+h) -/
def desc : List ℕ → (ℕ → I → K) × K → Pt ((ℕ → I → K) × K)
  | [], s => ret s
  | h :: t, s => round (1 / Fintype.card K) K K inferInstance fun m x => desc t
      (fun o i => if o < h then s.1 o i + x * (fr⁻¹ ^ h) (s.1 (h + o) i) else 0, s.2 - (fr ^ h) m + x * m)
/-- T ≤ 2 h_1, h_1 ≤ 2 h_2, .., last = 1 -/
def Steps : ℕ → List ℕ → Prop
  | T, [] => T = 1
  | T, h :: t => T ≤ h + h ∧ Steps h t
lemma desc_triv : ∀ hs (s : (ℕ → I → K) × K), Holds (fun _ => True) (desc fr hs s)
  | [], _ => .ret trivial
  | _ :: t, _ => .round (fun _ _ => False) (fun _ => by rw [Pr_false (by simp)]; positivity)
      fun _ _ _ => desc_triv t _
theorem desc_sound (Om : I → K) : ∀ hs T (s : (ℕ → I → K) × K), Steps T hs → (∀ o, T ≤ o → s.1 o = 0) →
    s.2 ≠ ∑ o ∈ range T, ∑ i, s.1 o i * (fr ^ o) (Om i) →
    Holds (fun s => s.2 ≠ ∑ i, s.1 0 i * Om i) (desc fr hs s)
  | [], _, _, rfl, _, h => .ret (by simpa using h)
  | h :: t, T, s, ⟨a, b⟩, z, e => by
    rw [sum_subset (range_subset_range.2 a) fun o _ c => by simp [z o (by simpa using c)], sum_range_add] at e
    set m0 := ∑ o ∈ range h, ∑ i, (fr⁻¹ ^ h) (s.1 (h + o) i) * (fr ^ o) (Om i) with hm
    have k : ∑ o ∈ range h, ∑ i, s.1 (h + o) i * (fr ^ (h + o)) (Om i) = (fr ^ h) m0 := by
      simp only [hm, map_sum, map_mul, pow_inv_pow, pow_add, RingAut.mul_apply']
    rw [k] at e
    refine .round (fun m x => s.2 - (fr ^ h) m + x * m = ∑ o ∈ range h, ∑ i, s.1 o i * (fr ^ o) (Om i) + x * m0)
      (fun m => Pr_one fun x y p q => ?_) fun m x n => desc_sound Om t h _ b
        (fun o c => funext fun i => ite_eq_right (by omega)) fun c => n (c.trans ?_)
    · by_contra d
      obtain rfl : m = m0 := mul_left_cancel₀ (sub_ne_zero.2 d) (by linear_combination p - q)
      exact e (by linear_combination p)
    · rw [hm, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun o c => ?_
      simp only [mem_range.1 c, ite_true, add_mul, sum_add_distrib, mul_sum, mul_assoc]
end Desc

variable {F0 F ι R J K K0 Kp Ω X S0 Qs U : Type} [Field F0] [Field F] [Fintype F] [Fintype ι] [DecidableEq ι]
  [Fintype R] [Fintype J] [Field K] [Fintype K] [Algebra F0 K] [Field K0] [Algebra F K0] [Finite K0]
  [Field Kp] [Fintype Kp] [Algebra F Kp] [Algebra F0 Kp] [Fintype Ω] [Fintype Qs] [Fintype U] [DecidableEq U]
  {b : ℕ}
/-- public data of the descent back end; symbols Om(i, c, j) ∈ Kp, bits on the basis e -/
structure TD (F0 F R J K K0 Kp Ω X S0 Qs U : Type) [Field F0] [Field F] [Field Kp] [Algebra F Kp]
    [Algebra F0 Kp] [DecidableEq U] (b : ℕ) where
  front : X → Ω → (Unit → K0) → Pt S0
  ck : X → S0 → Prop
  val : S0 → K
  Wt : S0 → R × Fin b × J → U → K
  e : Basis U F0 Kp
  es : U → Kp
  dual : ∀ c c', Algebra.trace F0 Kp (es c * e c') = if c = c' then 1 else 0
  fr : RingAut Kp
  hfr : ∀ o a, (fr ^ o) a = a ^ Nat.card F0 ^ o
  hs : List ℕ
  steps : Steps (finrank F0 Kp) hs
  T : F[X]
  hT : Blk T b
  Xc : Fin b → F[X]
  hX : ∀ c, (Xc c).degree = (c : ℕ)
  Xs : Fin b → F[X]
  hS : DualB hT Xc Xs
  /-- first-stage nodes ζ_j and the lift with values B_j there -/
  zt : J → Kp
  lift : (J → Kp) → F[X]
  hl : ∀ B, aeval zt (lift B) = B
  dB : ℕ
  hB : ∀ B, (lift B).natDegree ≤ dB
  dh : ℕ
  Zs : Finset Kp
  pos : Qs → Finset F

variable (D : TD F0 F R J K K0 Kp Ω X S0 Qs U b) (η κ : ℕ)
instance (ζ : Kp) : Finite (Rt D.T ζ) := rt_finite D.hT ζ
noncomputable def TD.Bh (B : R × Fin b × J → Kp) (i : R) (c : Fin b) : F[X] := D.lift fun j => B (i, c, j)
noncomputable def TD.back : Back F R Unit K0 (Fin η → F) Unit Ω X (Prop × (R × Fin b × J → Kp) × Kp) F[X]
    D.Zs Qs (fun ζ => Rt D.T ζ.1) (fun ζ => ((Unit → K0) × Rt D.T ζ.1) × Unit →ₗ[F] (Fin η → F)) κ where
  mid st ω y := (D.front st ω y).bind fun s =>
    .round (1 / Fintype.card Kp) Unit (K →ₗ[F0] Kp) inferInstance fun _ Θ =>
    (desc D.fr D.hs (fun o p => if o < finrank F0 Kp then ∑ u, Θ (D.Wt s p u) * (D.fr ^ o) (D.es u) else 0,
      Θ (D.val s))).bind fun o => ret (D.ck st s, o.1 0, o.2)
  θ ζ := th D.T ζ.1
  ψ s _ ζ i := ∑ c, aeval ζ.1 (D.Bh s.2.1 i c) • aeval (th D.T ζ.1) (D.Xs c)
  ck1 _ s h := s.1 ∧ h.natDegree ≤ D.dh ∧ ∑ j, aeval (D.zt j) h = s.2.2
  ck2 _ h ζ y' := Fold.co D.hT ζ.1 (b - 1) y' = aeval ζ.1 h
  mask := 0
  g _ := id
  hg _ := Function.bijective_id
  sh := 0
  pos := D.pos

/-- The error terms εp, 0, the front end's, 1/|Kp| (map, descent), deg Ψ/|Z|, εg, εQ -/
theorem TD.back_end_terminal_sound {a D' D1 σ0 : ℕ} {εp εg εQ : ℚ} (ξ : Ω → Unit → K0) (φ : Ω → Unit → R → K0)
    (Wit : X → (R × Fin b × J → U → F0) → Prop) (hz : ∀ j, Gen F (D.zt j) D1) (hσ : σ0 < D1)
    (hpin : ∀ (x : ι → F) v, SampledLists.PinOK (Fin η → F) ξ φ x v κ a D' σ0 εp εg) (hZ : ∀ ζ ∈ D.Zs, Gen F ζ D')
    (front : ∀ st ω y W, Holds (fun s => ¬ Wit st W → D.ck st s →
      D.val s ≠ ∑ p, ∑ u, W p u • D.Wt s p u) (D.front st ω y))
    (hQ : ∀ A : Finset F, A.card < a → Pr (fun q => D.pos q ⊆ A) ≤ εQ) (hQ0 : 0 ≤ εQ) :
    Holds id ((D.back η κ).tree ι ξ φ a εp (((max D.dh (D.dB + κ / b) + σ0 : ℕ) : ℚ) / D.Zs.card) εg εQ
      fun st acc good => acc → good fun π =>
        Wit st fun p u => D.e.repr (Om D.T D.Xc D.zt π p.1 p.2.1 p.2.2) u) := by
  refine rbr_knowledge_form (D.back η κ) ξ φ _ (fun s h π => h.natDegree ≤ D.dh ∧ Psi D.T D.Xc (h.map (algebraMap F Kp))
    (fun i c => (D.Bh s.2.1 i c).map (algebraMap F Kp)) π ≠ 0) hpin (fun ζ => gen_th _ (hZ _ ζ.2))
    (fun st ω y π r n => (front st ω y fun p u => D.e.repr (Om D.T D.Xc D.zt π p.1 p.2.1 p.2.2) u).bind
      fun s hs => ?_) (by positivity) (fun s h π r n al => ?_) hQ hQ0
  · set w : R × Fin b × J → Kp := fun p => Om D.T D.Xc D.zt π p.1 p.2.1 p.2.2 with hw
    by_cases k : D.val s = ∑ p, ∑ u, D.e.repr (w p) u • D.Wt s p u
    · exact .round (fun _ _ => False) (fun _ => by rw [Pr_false (by simp)]; positivity) fun _ _ _ =>
        (desc_triv _ _ _).bind fun _ _ => .ret fun a _ c => absurd k (hs a c.1)
    refine .round (fun _ Θ => ∀ a ∈ Submodule.span F0 {D.val s - ∑ p, ∑ u, D.e.repr (w p) u • D.Wt s p u},
      Θ a = 0) (fun _ => (Pr_kill _ (finrank_span_singleton (sub_ne_zero.2 k)).ge).trans (by simp))
      fun _ Θ n' => (desc_sound D.fr w _ _ _ D.steps (fun o c => funext fun _ => ite_eq_right (by omega))
        fun e => n' fun a ha => ?_).bind fun o ho => .ret fun _ h c => ⟨c.2.1, fun z => ho ?_⟩
    · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [map_smul, map_sub, show Θ (D.val s) = _ from e, sum_comm, map_sum, ← sum_sub_distrib, sum_eq_zero,
        smul_zero]
      intro p _
      dsimp only
      rw [sum_congr rfl fun o c => by rw [ite_eq_left (mem_range.1 c)], sub_eq_zero]
      simp only [map_sum, map_smul, Algebra.smul_def (A := Kp), bit_eq D.e D.es D.dual, D.hfr, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    · have := claim_of_psi_F (gen_pi hz) r.1.ne_zero (n.trans_lt hσ) z
      refine c.2.2.symm.trans ?_
      simp only [← aeval_pi', this, TD.Bh, D.hl, Finset.sum_apply, Pi.mul_apply, Fintype.sum_prod_type, hw]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
  · have := fold_round D.hT D.hX r.1.ne_zero _ _ D.Zs (fun ζ i => ∑ c, aeval ζ (D.Bh s.2.1 i c) •
      aeval (th D.T ζ) (D.Xs c)) (fun ζ _ i c => by rw [eval_map_algebraMap]; exact D.hS.psi ζ _ c) al.2
      (psi_deg D.hT D.hX r.1.ne_zero n (natDegree_map_le.trans al.1) fun i c => natDegree_map_le.trans (D.hB _))
    simp only [eval_map_algebraMap] at this
    exact this
end SampledLists
#print axioms SampledLists.certT_of
#print axioms SampledLists.TD.back_end_terminal_sound
