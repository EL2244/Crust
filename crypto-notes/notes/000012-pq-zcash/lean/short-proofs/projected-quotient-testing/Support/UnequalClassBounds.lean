import Support.SeededPinGenerators

/-! The generator bounds in general form (unequal classes). -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)
variable {F R J K : Type} [Field F] [Fintype R] [Fintype J] [DecidableEq J] [Field K] [Algebra F K]

/-- ((δ + c Σ N_j)/p)^p / Π N_j -/
def Ecal (N : J → ℕ) (δ : ℕ) (c : ℚ) : ℚ :=
  ((δ + c * ∑ j, (N j : ℚ)) / Fintype.card J) ^ Fintype.card J / ∏ j, (N j : ℚ)

lemma Ecal_nonneg (N : J → ℕ) (δ : ℕ) {c : ℚ} (hc : 0 ≤ c) : 0 ≤ Ecal N δ c := by
  unfold Ecal; positivity

lemma Ecal_mono (N : J → ℕ) {δ δ' : ℕ} (h : δ ≤ δ') {c c' : ℚ} (hc : 0 ≤ c) (h' : c ≤ c') :
    Ecal N δ c ≤ Ecal N δ' c' := by
  unfold Ecal; gcongr

lemma Ecal_const {N : ℕ} (hN : 0 < N) (hp : 0 < Fintype.card J) (δ : ℕ) (c : ℚ) :
    Ecal (fun _ : J => N) δ c = (δ / (Fintype.card J * N : ℚ) + c) ^ Fintype.card J := by
  unfold Ecal
  rw [prod_const, sum_const, card_univ, ← div_pow, nsmul_eq_mul]
  congr 1; field_simp

lemma prod_Ecal (N r : J → ℕ) (hN : ∀ j, 0 < N j) (hp : 0 < Fintype.card J) {δ : ℕ}
    (hr : ∑ j, r j ≤ δ) {c : ℚ} (hc : 0 ≤ c) : ∏ j, ((r j : ℚ) / N j + c) ≤ Ecal N δ c := by
  rw [prod_congr rfl (g := fun j => (r j + c * N j) / N j) fun j _ => by
    have := hN j; field_simp, prod_div_distrib]
  refine div_le_div_of_nonneg_right (amgm _ (fun _ => by positivity) hp ?_) (by positivity)
  rw [mul_div_cancel₀ _ (by positivity), sum_add_distrib, ← mul_sum]
  gcongr; exact_mod_cast hr

open Classical in
lemma prod_mom' {O : J → Type} [∀ j, Fintype (O j)] (col : ∀ j, O j → Prop) {om : ℚ} (h0 : 0 ≤ om)
    (z : J → ℚ) (h : ∀ j, Pr (col j) + om ≤ z j) :
    Ex (fun ω : ∀ j, O j => om ^ (univ.filter fun j => ¬ col j (ω j)).card) ≤ ∏ j, z j := by
  have e : ∀ ω : ∀ j, O j, om ^ (univ.filter fun j => ¬ col j (ω j)).card =
      ∏ j, (fun j o => if col j o then 1 else om) j (ω j) := fun ω => by
    simp [prod_ite]
  simp only [e]
  rw [Ex_pi fun j o => if col j o then (1 : ℚ) else om]
  refine prod_le_prod₀ (fun j _ => div_nonneg (sum_nonneg fun _ _ => by split_ifs <;> positivity)
    (by positivity)) fun j _ => le_trans ?_ (h j)
  rw [Pr_eq_Ex]
  refine le_trans (Ex_mono fun a => ?_) ((Ex_add _ _).le.trans (add_le_add le_rfl (Ex_const_le h0)))
  split_ifs <;> linarith

open Classical in
lemma roots_sum (A : J → Finset K) (hA : Pairwise fun j j' => Disjoint (A j) (A j'))
    {P : K[X]} (hP : P ≠ 0) : ∑ j, ((A j).filter fun a => P.eval a = 0).card ≤ P.natDegree := by
  have := roots_le (univ.biUnion A) hP
  rwa [filter_biUnion, card_biUnion fun a _ b _ e => disjoint_filter_filter (hA e)] at this

variable {w : ℕ} {e : R → ℕ} {be : R → K}
lemma pk_ne' (he : ∀ i, e i < w) (hb : ∀ t, LinearIndependent F fun l : {l // e l = t} => be l.1)
    {b : R → F[X]} (h : b ≠ 0) : ∃ t, pk (fun i => ((⟨e i, he i⟩ : Fin w), i)) be b t ≠ 0 := by
  by_contra! hz
  refine h ?_
  ext i n
  have := congrArg (coeff · n) (hz ⟨e i, he i⟩)
  simp only [pk, finsetSum_coeff, coeff_C_mul, coeff_map, coeff_zero] at this
  refine Fintype.linearIndependent_iff.1 (hb (e i)) (fun l => (b l.1).coeff n) ?_ ⟨i, rfl⟩
  rw [sum_subtype (p := fun l => e l = e i) _ (by simp)] at this
  rw [← this]
  exact sum_congr rfl fun l _ => by rw [Algebra.smul_def, mul_comm]

/-- two coins a node -/
theorem gen_two' [Fintype K] (he : ∀ i, e i < w)
    (hb : ∀ t, LinearIndependent F fun l : {l // e l = t} => be l.1)
    (hp : 0 < Fintype.card J) (A : J → Finset K) (hA : Pairwise fun j j' => Disjoint (A j) (A j'))
    (hN : ∀ j, 0 < (A j).card) {D : ℕ} (hS : ∀ ξ : J → K, (∀ j, ξ j ∈ A j) → Sep F ξ D) (δmax : ℕ) :
    SGen F (fun (ω : ∀ j, A j × K) j => (ω j).1.1) (fun ω j i => (ω j).2 ^ e i * be i) D δmax 0
      (fun δ om => Ecal (fun j => (A j).card) δ (((w - 1 : ℕ) : ℚ) / Fintype.card K + om)) := by
  classical
  refine ⟨(Pr_false fun ω h => h (hS _ fun j => (ω j).1.2)).le,
    fun _ _ _ => Ecal_nonneg _ _ (by positivity), fun δ _ b b0 hd om h0 _ => ?_⟩
  obtain ⟨t, ht⟩ := pk_ne' he hb b0
  refine (prod_mom' (O := fun j => A j × K)
    (fun j o => ∑ i, o.2 ^ e i * be i * aeval o.1.1 (b i) = 0) h0 _ fun j => ?_).trans
    (prod_Ecal _ _ hN hp ((roots_sum A hA ht).trans (pk_deg _ _ hd t)) (by positivity))
  have := node_two (e := fun i => ((⟨e i, he i⟩ : Fin w), i)) (be := be) (b := b) (A j) t
  rw [Pr_sub _ fun a => (pk _ be b t).eval a = 0] at this
  rw [← add_assoc]
  exact add_le_add this le_rfl

theorem gen_one' (he : ∀ i, e i < w)
    (hb : ∀ t, LinearIndependent F fun l : {l // e l = t} => be l.1)
    (hp : 0 < Fintype.card J) (A : J → Finset K) (hA : Pairwise fun j j' => Disjoint (A j) (A j'))
    (hN : ∀ j, 0 < (A j).card) {D : ℕ} (hS : ∀ ξ : J → K, (∀ j, ξ j ∈ A j) → Sep F ξ D)
    {δmax H : ℕ} (hH : δmax < H) :
    SGen F (fun (ω : ∀ j, A j) j => (ω j).1) (fun ω j i => ((ω j).1 ^ H) ^ e i * be i) D δmax 0
      (fun δ om => Ecal (fun j => (A j).card) (δ + H * (w - 1)) om) := by
  classical
  refine ⟨(Pr_false fun ω h => h (hS _ fun j => (ω j).2)).le,
    fun _ _ h => Ecal_nonneg _ _ h, fun δ hδ b b0 hd om h0 _ => ?_⟩
  obtain ⟨t, ht⟩ := pk_ne' he hb b0
  set e' := fun i => ((⟨e i, he i⟩ : Fin w), i) with he'
  refine (prod_mom' (O := fun j => A j)
    (fun j o => ∑ i, (o.1 ^ H) ^ e i * be i * aeval o.1 (b i) = 0) h0 _ fun j => ?_).trans
    (prod_Ecal _ _ hN hp ((roots_sum A hA (P := ∑ t : Fin w, X ^ (H * t) * pk e' be b t)
      fun z => ht (kron (by omega) (pk_deg e' be hd) z t)).trans ?_) h0)
  · rw [← Pr_sub]
    refine add_le_add (Pr_mono fun o h => ?_) le_rfl
    have := pk_eval e' be b o.1 (o.1 ^ H)
    simp only [eval_finsetSum, eval_mul, eval_pow, eval_X, pow_mul, ← this]
    exact h
  · refine natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans ?_
    have := Nat.mul_le_mul_left H (show (i : ℕ) ≤ w - 1 by have := i.2; omega)
    have := pk_deg e' be hd i
    rw [natDegree_X_pow]; omega

variable [Fintype K]
/-- disjoint Galois-stable sets of elements of degree ≥ D -/
theorem sep_of_stable {A : J → Finset K} (hA : Pairwise fun j j' => Disjoint (A j) (A j')) {D : ℕ}
    (hD : ∀ j, ∀ ξ ∈ A j, D ≤ (minpoly F ξ).natDegree)
    (hG : ∀ j, ∀ σ : K ≃ₐ[F] K, ∀ ξ ∈ A j, σ ξ ∈ A j) (ξ : J → K) (h : ∀ j, ξ j ∈ A j) :
    Sep F ξ D := by
  have : Module.Finite F K := Module.Finite.of_finite
  refine sep_of (fun j => hD j _ (h j)) fun a b z => by_contra fun hab => ?_
  obtain ⟨σ, hσ⟩ := IsConjRoot.exists_algEquiv (show IsConjRoot F (ξ a) (ξ b) from z)
  exact disjoint_left.1 (hA hab) (h a) (hσ ▸ hG b σ _ (h b))

open Classical in
/-- A_j = {ξ : Tr ξ ∈ C_j} -/
noncomputable def tcl (K : Type) [Field K] [Algebra F K] [Fintype K] (Cs : Finset F) : Finset K :=
  univ.filter fun ξ => Algebra.trace F K ξ ∈ Cs
lemma mem_tcl {Cs : Finset F} {ξ : K} : ξ ∈ tcl K Cs ↔ Algebra.trace F K ξ ∈ Cs := by simp [tcl]

variable [Fintype F]
lemma tcl_card (Cs : Finset F) :
    (tcl K Cs).card = Cs.card * (Fintype.card K / Fintype.card F) := by
  classical
  rw [card_eq_sum_card_fiberwise (f := Algebra.trace F K) (t := Cs) fun _ h => mem_tcl.1 h,
    ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun y hy => ?_
  rw [← cl_card (K := K) (τ := AddMonoidHom.id F) (lab := fun _ : Unit => y)
    Function.surjective_id ()]
  congr 1; ext ξ
  simp only [mem_filter, mem_tcl, mem_cl, AddMonoidHom.id_apply]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hy, h⟩⟩

lemma tcl_pos {Cs : Finset F} (h : Cs.Nonempty) : 0 < (tcl K Cs).card := by
  have : Module.Finite F K := Module.Finite.of_finite
  obtain ⟨y, hy⟩ := h
  obtain ⟨ξ, rfl⟩ := Algebra.trace_surjective F K y
  exact card_pos.2 ⟨ξ, mem_tcl.2 hy⟩

variable {Cs : J → Finset F} [CharP F 2] {c : ℕ}
lemma tcl_disj (hC : Pairwise fun j j' => Disjoint (Cs j) (Cs j')) :
    Pairwise fun j j' => Disjoint (tcl K (Cs j)) (tcl K (Cs j')) := fun _ _ e =>
  disjoint_left.2 fun _ h h' => disjoint_left.1 (hC e) (mem_tcl.1 h) (mem_tcl.1 h')

lemma tcl_sep (hK : finrank F K = 2 ^ c) (hC : Pairwise fun j j' => Disjoint (Cs j) (Cs j'))
    (h0 : ∀ j, 0 ∉ Cs j) (ξ : J → K) (h : ∀ j, ξ j ∈ tcl K (Cs j)) : Sep F ξ (2 ^ c) := by
  have : Module.Finite F K := Module.Finite.of_finite
  have k := fun j => full_of_trace hK (ξ := ξ j) fun z => h0 j (z ▸ mem_tcl.1 (h j))
  refine sep_of (fun j => (k j).1.ge) fun a b z => by_contra fun hab => ?_
  have z' : minpoly F (ξ a) = minpoly F (ξ b) := z
  refine disjoint_left.1 (hC hab) (mem_tcl.1 (h a)) ?_
  rw [(k a).2, z', ← (k b).2]; exact mem_tcl.1 (h b)

theorem gen_two_tcl (he : ∀ i, e i < w)
    (hb : ∀ t, LinearIndependent F fun l : {l // e l = t} => be l.1)
    (hp : 0 < Fintype.card J) (hK : finrank F K = 2 ^ c)
    (hC : Pairwise fun j j' => Disjoint (Cs j) (Cs j')) (h0 : ∀ j, 0 ∉ Cs j)
    (h1 : ∀ j, (Cs j).Nonempty) (δmax : ℕ) :
    SGen F (fun (ω : ∀ j, tcl K (Cs j) × K) j => (ω j).1.1) (fun ω j i => (ω j).2 ^ e i * be i)
      (2 ^ c) δmax 0
      (fun δ om => Ecal (fun j => (Cs j).card * (Fintype.card K / Fintype.card F)) δ
        (((w - 1 : ℕ) : ℚ) / Fintype.card K + om)) := by
  simpa only [tcl_card] using gen_two' he hb hp (fun j => tcl K (Cs j)) (tcl_disj hC)
    (fun j => tcl_pos (h1 j)) (tcl_sep hK hC h0) δmax

theorem gen_one_tcl (he : ∀ i, e i < w)
    (hb : ∀ t, LinearIndependent F fun l : {l // e l = t} => be l.1)
    (hp : 0 < Fintype.card J) (hK : finrank F K = 2 ^ c)
    (hC : Pairwise fun j j' => Disjoint (Cs j) (Cs j')) (h0 : ∀ j, 0 ∉ Cs j)
    (h1 : ∀ j, (Cs j).Nonempty) {δmax H : ℕ} (hH : δmax < H) :
    SGen F (fun (ω : ∀ j, tcl K (Cs j)) j => (ω j).1) (fun ω j i => ((ω j).1 ^ H) ^ e i * be i)
      (2 ^ c) δmax 0
      (fun δ om => Ecal (fun j => (Cs j).card * (Fintype.card K / Fintype.card F))
        (δ + H * (w - 1)) om) := by
  simpa only [tcl_card] using gen_one' he hb hp (fun j => tcl K (Cs j)) (tcl_disj hC)
    (fun j => tcl_pos (h1 j)) (tcl_sep hK hC h0) hH
end SampledLists
