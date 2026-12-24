import PairwiseLevelRanks

/-! Products of independent events, and sets of rank ≥ 3. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)
variable {F ι R J K : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype J]
  [Field K] [Algebra F K] [Fintype K]

open Classical in
lemma avoid {V : Type} [AddCommGroup V] [Module F V] (U : Submodule F V) [FiniteDimensional F U]
    (H : J → Submodule F V) (h : ∀ j, ∃ u ∈ U, u ∉ H j) :
    (1 - Fintype.card J / Fintype.card F : ℚ) * Fintype.card F ^ finrank F U ≤
      ((fs U).filter fun u => ∀ j, u ∉ H j).card := by
  have c := card_filter_add_card_filter_not (s := fs U) fun u => ∀ j, u ∉ H j
  have d : ((fs U).filter fun u => ¬ ∀ j, u ∉ H j).card * Fintype.card F ≤
      Fintype.card J * Fintype.card F ^ finrank F U := by
    refine (Nat.mul_le_mul_right _ ((card_le_card (t := univ.biUnion fun j => fs (U ⊓ H j)) fun u e => by
      simpa [mem_fs] using e).trans card_biUnion_le)).trans ?_
    rw [sum_mul]
    refine sum_le_card_nsmul _ _ _ fun j _ => ?_
    obtain ⟨u, a, b⟩ := h j
    rw [card_fs, ← pow_succ]
    exact Nat.pow_le_pow_right Fintype.card_pos (Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne inf_le_left fun z => b (z.ge a).2))
  rw [card_fs] at c
  have q : (0 : ℚ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [sub_mul, div_mul_eq_mul_div, sub_le_comm, le_div_iff₀ q]
  qify at c d
  rw [← c] at d ⊢
  linarith

open Classical in
/-- Markov on triples -/
lemma tri {α Ω : Type} [Fintype Ω] (W1 W2 W3 : Finset α) (g : α → α → α → Ω → Prop) {E c1 c2 c3 : ℚ}
    (h1 : 0 < c1) (h2 : 0 < c2) (h3 : 0 < c3) (hE : ∀ a ∈ W1, ∀ b ∈ W2, ∀ c ∈ W3, Pr (g a b c) ≤ E) :
    Pr (fun ω => ∃ c1' c2' c3' : ℚ, 0 ≤ c2' ∧ 0 ≤ c3' ∧ c1 * c2 * c3 ≤ c1' * (c2' * c3') ∧
      ∃ S1 ⊆ W1, c1' ≤ S1.card ∧ ∀ a ∈ S1, ∃ S2 ⊆ W2, c2' ≤ S2.card ∧ ∀ b ∈ S2,
        ∃ S3 ⊆ W3, c3' ≤ S3.card ∧ ∀ c ∈ S3, g a b c ω) ≤
      W1.card * W2.card * W3.card * E / (c1 * c2 * c3) := by
  refine (markov (W1 ×ˢ W2 ×ˢ W3) (fun _ => 1) (by simp) (fun t => g t.1 t.2.1 t.2.2) (by positivity) _ ?_).trans
    (div_le_div_of_nonneg_right ((sum_le_card_nsmul _ _ E fun t e => ?_).trans (by simp [mul_assoc]))
      (by positivity))
  · rintro ω ⟨d1, d2, d3, p2, p3, k, S1, a1, a2, a3⟩
    have s : ∀ (S W : Finset α) (f : α → ℚ) (d c : ℚ), S ⊆ W → d ≤ S.card → 0 ≤ c → (∀ a, 0 ≤ f a) →
        (∀ a ∈ S, c ≤ f a) → d * c ≤ ∑ a ∈ W, f a := fun S W f d c a b e p r =>
      (mul_le_mul_of_nonneg_right b e).trans ((nsmul_eq_mul _ c).ge.trans ((card_nsmul_le_sum _ _ _ r).trans
        (sum_le_sum_of_subset_of_nonneg a fun _ _ _ => p _)))
    rw [sum_product]
    refine k.trans (s _ _ _ _ _ a1 a2 (by positivity) (fun _ => sum_nonneg fun _ _ => by positivity) fun a e => ?_)
    obtain ⟨S2, b1, b2, b3⟩ := a3 a e
    rw [sum_product]
    refine s _ _ _ _ _ b1 b2 p3 (fun _ => sum_nonneg fun _ _ => by positivity) fun b e => ?_
    obtain ⟨S3, c1, c2, c3⟩ := b3 b e
    exact (mul_one _).ge.trans (s _ _ _ _ _ c1 c2 zero_le_one (fun _ => by positivity) fun c e => by
      simp [c3 c e])
  · simp only [mem_product] at e
    simpa using hE _ e.1 _ e.2.1 _ e.2.2

/-- k+1 independent values killed by some y leave k independent vectors killed by φ -/
lemma plane {k : ℕ} {a : Fin (k + 1) → K × (R → K)} (h : LinearIndependent K a) :
    ∃ g : Fin k → R → K, LinearIndependent K g ∧ ∀ (φ : R → K) y,
      (∀ t, ∑ i, φ i * (a t).2 i = y * (a t).1) → ∀ t, ∑ i, φ i * g t i = 0 := by
  have r := rank_null (LinearMap.fst K K (R → K)) (Submodule.span K (Set.range a))
  have r2 := ((Submodule.span K (Set.range a)).map (LinearMap.fst K K (R → K))).finrank_le
  rw [finrank_span_eq_card h] at r
  obtain ⟨w, hw⟩ := exists_linearIndependent_of_le_finrank (R := K) (n := k) (M := (Submodule.span K
    (Set.range a) ⊓ LinearMap.ker (LinearMap.fst K K (R → K)) : Submodule K _)) (by simp at r r2 ⊢; omega)
  refine ⟨fun t => (w t).1.2, hw.map' (LinearMap.snd K K _ ∘ₗ Submodule.subtype _)
    (LinearMap.ker_eq_bot'.2 fun u e => Subtype.ext (Prod.ext u.2.2 e)), fun φ y e t => ?_⟩
  have : ∀ u ∈ Submodule.span K (Set.range a), ∑ i, φ i * u.2 i = y * u.1 := fun u hu => by
    induction hu using Submodule.span_induction with
    | mem _ h => obtain ⟨t, rfl⟩ := h; exact e t
    | zero => simp
    | add _ _ _ _ p q => simp [mul_add, sum_add_distrib, p, q]
    | smul c _ _ p => simp [mul_left_comm _ c, ← mul_sum, p]
  rw [this _ (w t).2.1, show (w t).1.1 = 0 from (w t).2.2, mul_zero]

lemma Pr_pi_le [DecidableEq J] {O : J → Type} [∀ j, Fintype (O j)] (p : ∀ j, O j → Prop) (z : J → ℚ)
    (h : ∀ j, Pr (p j) ≤ z j) : Pr (fun ω : ∀ j, O j => ∀ j, p j (ω j)) ≤ ∏ j, z j := by
  classical
  refine le_trans ?_ (prod_mom' p le_rfl z (by simpa using h))
  rw [Pr_eq_Ex]
  exact Ex_mono fun ω => by split_ifs with c; exacts [by simp [c], by positivity]

variable (x : ι → F) (v : ι → R → F) (κ : ℕ) (T : Finset ι) (n : ℕ)

variable {x v κ T n} (hT : Tr x T) (hc : κ + (n + 1) ≤ T.card)
include hT hc
lemma dl_two_le {N : Submodule F[X] (PG F R)} {i1 i2 : ℕ} (h1 : ∀ j < i1, lr x v κ T N j < 1)
    (h2 : ∀ j < i2, lr x v κ T N j < 2) (h : i1 ≤ i2) : ∀ j, (∀ i < j, lr x v κ T N i ≤ 2) →
    dl x v κ T N j ≤ (j - i1) + (j - i2)
  | 0, _ => (dl_le hT (by omega)).trans (Nat.zero_le _)
  | j + 1, e => by
    have := dl_two_le h1 h2 h j fun i c => e i (by omega)
    have := e j (by omega); have := h1 j; have := h2 j
    rw [dl_lr]; omega

variable {C : Type} [Fintype C] {φ : C → R → K} {c0 : ℚ} (W : TwoWise φ c0) {D : ℕ} (hK : finrank F K = D)
  (hD : 2 ≤ D)
include W hK hD

omit hT hc W in
/-- a vector of level i+1 of N0 that extends k < lr independent values at every pin -/
lemma ext_count {N N0} (cl : Clean x v κ T (n + 1) N N0) (h0 : N0 ≤ N) {ξ : J → K}
    (hξ : ∀ j, D ≤ (minpoly F (ξ j)).natDegree ∧ Sat N (ξ j)) {i k : ℕ} (hi : i ≤ n)
    (hk : k < lr x v κ T N0 i) (a : Fin k → PG F R) (ha : ∀ j, LinearIndependent K fun t => evx F R (ξ j) (a t)) :
    ∃ S ⊆ fs (Lv x v κ T N (i + 1)), (1 - Fintype.card J / Fintype.card F : ℚ) *
      Fintype.card F ^ dl x v κ T N0 (i + 1) ≤ S.card ∧ ∀ b ∈ S, b ∈ Lv x v κ T N0 (i + 1) ∧
      ∀ j, LinearIndependent K fun t => evx F R (ξ j) ((Fin.cons b a : Fin (k + 1) → _) t) := by
  classical
  refine ⟨_, fun b h => mem_fs.2 (Lv_mono le_rfl h0 (mem_fs.1 (mem_filter.1 h).1)),
    avoid (Lv x v κ T N0 (i + 1)) (fun j => ((Submodule.span K (Set.range fun t =>
      evx F R (ξ j) (a t))).restrictScalars F).comap (evx F R (ξ j))) fun j =>
      cl.ev h0 hK hD (hξ j).1 (hξ j).2 (j := i) (by omega) _ (by rw [finrank_span_eq_card (ha j)]; simpa),
    fun b h => ⟨mem_fs.1 (mem_filter.1 h).1, fun j => ?_⟩⟩
  have := linearIndependent_finCons.2 ⟨ha j, (mem_filter.1 h).2 j⟩
  convert this using 2 with t
  refine Fin.cases rfl (fun _ => rfl) t

end SampledLists
