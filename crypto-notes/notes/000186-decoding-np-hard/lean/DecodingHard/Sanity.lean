import DecodingHard.GoodCodes
import DecodingHard.Converses
import Shared.Complexity.Machines.Hierarchy
import Shared.Complexity.Machines.PSPACE

/-! # The definitions, on examples -/

noncomputable section

namespace DecodingHard

open Complexity PromiseProblem Matrix LinearCode

/-! ## Decoding -/

/-- The repetition code `{0⋯0, 1⋯1}`, with the received word `y`. -/
def repetition {n : ℕ} (y : Word (n + 1)) : Instance :=
  ⟨n + 1, 1, .of fun _ _ => 1, linearIndependent_unique_iff.2 fun h => one_ne_zero (α := F2) (congrFun h 0), y⟩

theorem mem_repetition {n : ℕ} {y c : Word (n + 1)} : c ∈ (repetition y).code ↔ c = 0 ∨ c = 1 := by
  have row (x : Fin 1 → F2) : x ᵥ* (Matrix.of fun _ _ => 1 : Matrix (Fin 1) (Fin (n + 1)) F2) = fun _ => x 0 :=
    funext fun _ => by simp [vecMul, dotProduct]
  refine mem_ofGenerator.trans ⟨fun ⟨(x : Fin 1 → F2), eq⟩ => ?_, ?_⟩
  · obtain rfl : (fun _ => x 0) = c := (row x).symm.trans eq
    exact (F2.eq_zero_or_one (x 0)).imp (fun h => funext fun _ => h) fun h => funext fun _ => h
  · rintro (rfl | rfl)
    exacts [⟨0, row 0⟩, ⟨1, row 1⟩]

theorem repetition_distanceAtLeast {n : ℕ} {y : Word (n + 1)} {d : ℝ} :
    (repetition y).code.DistanceAtLeast d ↔ d ≤ n + 1 := by
  have weight : (hammingNorm (1 : Word (n + 1)) : ℝ) = n + 1 := by simp [hammingNorm]
  refine ⟨fun h => weight ▸ h 1 (mem_repetition.2 (.inr rfl)) fun h => one_ne_zero (α := F2) (congrFun h (0 : Fin (n + 1))),
    fun h c hc nonzero => ?_⟩
  obtain rfl := (mem_repetition.1 hc).resolve_left nonzero
  exact h.trans weight.ge

theorem near_repetition {n w : ℕ} {y : Word (n + 1)} :
    (∃ c ∈ (repetition y).code, hammingDist (repetition y).y c ≤ w) ↔ hammingDist y 0 ≤ w ∨ hammingDist y 1 ≤ w :=
  ⟨fun ⟨c, hc, near⟩ => (mem_repetition.1 hc).imp (fun h : c = 0 => h ▸ near) fun h : c = 1 => h ▸ near,
    fun h => h.elim (fun near => ⟨0, mem_repetition.2 (.inl rfl), near⟩) fun near => ⟨1, mem_repetition.2 (.inr rfl), near⟩⟩

/-- With distance 4 and `α = 1/4`: a yes-instance, a no-instance, and an instance that breaks the promise. -/
theorem BDD_examples : (repetition ![1, 0, 0, 0], 1) ∈ (BDD (1 / 4)).yes ∧ (repetition ![1, 1, 0, 0], 1) ∈ (BDD (1 / 4)).no ∧
    (repetition ![1, 1, 0, 0], 2) ∉ (BDD (1 / 4)).yes ∪ (BDD (1 / 4)).no := by
  refine ⟨⟨repetition_distanceAtLeast.2 (by norm_num), near_repetition.2 (by decide)⟩,
    ⟨repetition_distanceAtLeast.2 (by norm_num), mt near_repetition.1 (by decide)⟩, fun h => ?_⟩
  have := repetition_distanceAtLeast.1 (h.elim And.left And.left)
  norm_num at this

/-- In the parity-check form, the promise makes the pattern of errors unique. -/
theorem inUP_syndromeDecoding : InUP SyndromeDecoding := by
  classical
  refine inUP_iff.2 ⟨fun p => p.2.1, fun p x => hammingNorm x ≤ p.2.2.2.2.2 ∧ p.2.2.2.1 *ᵥ x = p.2.2.2.2.1, by polytime, by polytime,
    fun ⟨r, n, d, H, s, w⟩ ⟨⟨columns, few⟩, x, hx⟩ => ⟨x, hx, fun x' hx' => sub_eq_zero.1 (funext fun j => not_not.1 fun ne => ?_)⟩,
    fun _ no x hx => no.2 ⟨x, hx⟩⟩
  let S : Finset (Fin n) := {i | (x' - x) i ≠ 0}
  have light : S.card < d := (hammingNorm_sub_le x' x).trans_lt (by linarith [hx.1, hx'.1])
  refine ne (Fintype.linearIndependent_iff.1 (columns S light) (fun i => (x' - x) i) ?_ ⟨j, by simpa [S] using ne⟩)
  have zero : H *ᵥ (x' - x) = 0 := by rw [mulVec_sub, hx.2, hx'.2, sub_self]
  rw [← zero, mulVec_eq_sum, ← Finset.sum_subset S.subset_univ (fun i _ hi => by simp [show (x' - x) i = 0 by simpa [S] using hi]),
    ← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun i _ => (op_smul_eq_smul ..).symm

/-- One error is corrected in every code of distance 3, by trying each position. -/
theorem correctable_one_error : Correctable fun I errors => errors ≤ 1 ∧ I.code.DistanceAtLeast 3 := by
  classical
  let flip (I : Instance) (i : ℕ) : Word I.N := fun j => if j.val = i then I.y j + 1 else I.y j
  have hflip : PTime (ext enc fun _ : Instance × List Bool => ℕ) fun p => flip p.1.1 p.2 := by polytime
  have hworks : PDec (ext enc fun _ : Instance × List Bool => ℕ) fun p => flip p.1.1 p.2 ∈ p.1.1.code :=
    PDec.memSpan (K := fun _ => F2) (.const F2) (ptime_generator (by polytime)).rows hflip
  have place : PTime enc fun x : Instance × List Bool => Nat.findGreatest (fun i => flip x.1 i ∈ x.1.code) x.1.N :=
    .findGreatest (by polytime) hworks
  refine ⟨fun x => flip x.1 _, 0, (PTime.subst (f := fun x i => flip x.1 i) hflip place).polyTime, fun I c hc ⟨one, far⟩ =>
    le_trans (by norm_num) (coinProb_eq_one fun _ => ?_).ge⟩
  have near (i) : hammingDist I.y (flip I i) ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
    have moved {j} (h : I.y j ≠ flip I i j) : j.val = i := not_not.1 fun ne => h (ite_eq_right ne).symm
    exact Fin.ext ((moved (Finset.mem_filter.1 ha).2).trans (moved (Finset.mem_filter.1 hb).2).symm)
  obtain ⟨i, le, eq⟩ : ∃ i ≤ I.N, flip I i = c := by
    by_cases same : I.y = c
    · exact ⟨I.N, le_rfl, same ▸ funext fun j => ite_eq_right j.2.ne⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 same
    refine ⟨i, i.2.le, funext fun j => ?_⟩
    by_cases h : j = i
    · subst h
      exact (ite_eq_left rfl).trans ((by decide : ∀ a b : F2, a ≠ b → a + 1 = b) _ _ hi)
    · exact (ite_eq_right (Fin.val_injective.ne h)).trans <| not_not.1 fun hj =>
        h (Finset.card_le_one.1 one _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩) _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩))
  exact eq_of_near (w := 1) (by exact_mod_cast far)
    ⟨Nat.findGreatest_spec (P := fun i => flip I i ∈ I.code) le (eq ▸ hc), near _⟩ ⟨hc, one⟩

/-- At half the distance no decoder can be right, since two codewords may be equally near. -/
theorem not_correctable_half : ¬Correctable (WithinFraction (1 / 2)) := fun ⟨decode, t, _, corrects⟩ => by
  have allowed {c : Word 2} (h : hammingDist (![1, 0] : Word 2) c = 1) :
      WithinFraction (1 / 2) (repetition ![1, 0]) (hammingDist (![1, 0] : Word 2) c) :=
    repetition_distanceAtLeast.2 (by rw [h]; norm_num)
  have zero := corrects (repetition ![1, 0]) 0 (mem_repetition.2 (.inl rfl)) (allowed (by decide))
  have one := (corrects (repetition ![1, 0]) 1 (mem_repetition.2 (.inr rfl)) (allowed (by decide))).trans
    (coinProb_mono (G := fun r => ¬decode (repetition ![1, 0], r) = 0) fun _ _ h h' =>
      (by decide : (1 : Word 2) ≠ 0) (h.symm.trans h'))
  rw [coinProb_not] at one
  linarith

/-- For the parameters of Theorem 1.4 there are good codes of every large length, with the full number of errors allowed. -/
theorem exists_inGoodCode {R : ℚ} {δ η : ℝ} (h0 : 0 < δ) (half : δ < 1 / 2) (hR : 0 < R) (below : R < 1 - binaryEntropy δ)
    (hη : 0 ≤ η) : ∃ L : ℕ, ∀ N > L, ∃ I : Instance, I.N = N ∧ InGoodCode R δ η I ⌊η * N⌋₊ := by
  obtain ⟨L, room⟩ := exists_room hR below
  refine ⟨L, fun N long => ?_⟩
  have often := pr_good_extension (C := (⊥ : LinearCode F2 (Fin N))) (m := ⌈R * N⌉₊) h0 half.le (Nat.zero_lt_of_lt long)
    (fun _ hc nonzero => (nonzero hc).elim) (by simpa [dim] using (room 0 N (by simpa using long)).2)
  obtain ⟨G, full, far⟩ : ∃ G : Matrix (Fin ⌈R * N⌉₊) (Fin N) F2,
      dim (⊥ ⊔ ofGenerator G) = dim (⊥ : LinearCode F2 (Fin N)) + ⌈R * N⌉₊ ∧ DistanceAtLeast (⊥ ⊔ ofGenerator G) (δ * N) :=
    Law.exists_of_pr_pos _ (lt_of_lt_of_le (by norm_num) often)
  rw [bot_sup_eq] at full far
  exact ⟨⟨N, _, G, linearIndependent_iff_card_eq_finrank_span.2 (by simpa [dim] using! full.symm), 0⟩, rfl, rfl, far,
    Nat.floor_le (mul_nonneg hη N.cast_nonneg)⟩

/-! ## Reductions and classes -/

/-- Only languages in NP have a one-sided reduction to decoding. -/
theorem mem_NP_of_reduces {L : Lang} {promised : ℕ → ℝ} (h : OneSidedReduces (ofSet L) (DecodingWithDistance promised)) :
    L ∈ NP := by
  obtain ⟨k, f, c, hf, yes, no⟩ := h
  obtain ⟨K, hK, g, hg, near, far⟩ := exists_reducesTo_NP promised
  have query : PTime (ext enc fun _ : List Bool => List Bool) fun p => g (f (p.1, p.2)) := by polytime
  refine mem_iff_pIn.2 <| ((PIn.exists_length_le (C := NP) (q := fun x r => r.length = poly c (codeLength x) ∧ g (f (x, r)) ∈ K)
    (PTime.self.codeLength.poly c) (.guard (by polytime) (.of_mem hK query))).mono
      (withWitness_withWitness (C := P)).subset).congr fun x => ⟨fun hx => ?_, fun ⟨r, _, length, accepts⟩ => not_not.1 fun out => ?_⟩
  · have pos : (0 : ℝ) < 1 / poly k (codeLength x) := one_div_pos.2 (Nat.cast_pos.2 (poly_codeLength_pos k x))
    obtain ⟨r, length, kept⟩ := exists_not_of_coinProb_lt (m := poly c (codeLength x))
      (F := fun r => ¬f (x, r) ∈ (DecodingWithDistance promised).yes)
      (by rw [coinProb_not]; linarith [show (1 : ℝ) / poly k (codeLength x) ≤ _ from yes x hx])
    exact ⟨r, length.le, length, near _ (not_not.1 kept)⟩
  · have rare : 0 < coinProb r.length fun r => ¬f (x, r) ∈ (DecodingWithDistance promised).no := by
      rw [coinProb_eq_pr]
      exact pr_unif_pos ⟨r.get, by rw [List.ofFn_get]; exact fun h => far _ h accepts⟩
    rw [coinProb_not, length] at rare
    linarith [show (1 : ℝ) ≤ _ from no x out]

/-- The languages that reduce to bounded-distance decoding are exactly those in NP. -/
theorem reduces_BDD_iff {α : ℝ} (hα : 0 < α) {L : Lang} : OneSidedReduces (ofSet L) (BDD α) ↔ L ∈ NP :=
  ⟨mem_NP_of_reduces, reduces_BDD_of_mem_NP hα⟩

/-- Some language does not. -/
theorem exists_not_reduces_BDD (α : ℝ) : ∃ L : Lang, ¬OneSidedReduces (ofSet L) (BDD α) := by
  refine ⟨selfRejecting fun n => n * 2 ^ n ^ n + n, fun h => ?_⟩
  obtain ⟨k, h⟩ := PSPACE_subset_EXP (NP_subset_PSPACE (mem_NP_of_reduces h))
  refine selfRejecting_notMem_DTIME (fun c N => ⟨N + c + k + 1, by omega, ?_⟩) h
  gcongr <;> omega

/-- For a language, small circuits mean P/poly. -/
theorem hasSmallCircuits_ofSet {L : Lang} : HasSmallCircuits (ofSet L) ↔ L ∈ PPoly := by
  rw [hasSmallCircuits_iff, separatedIn_ofSet, PPoly_eq_withAdvice, mem_iff_pIn]

theorem P_subset_UP : P ⊆ UP := fun L hL =>
  inUP_iff.2 ⟨fun _ => 0, fun x _ => x ∈ L, .const 0, (pIn_P.1 (mem_iff_pIn.1 hL)).pull Sigma.fst ptree_ext,
    fun _ h => ⟨0, h, fun _ _ => Subsingleton.elim _ _⟩, fun _ h _ => h⟩

/-! ## Light and heavy words -/

/-- One code and word cannot reflect both a system with a solution and a system without, unless a light word can be heavy. -/
theorem Reflects.le_light {ι : Type} [Fintype ι] {Q Q' : QuadraticSystem} {C : LinearCode F2 ι} {y : ι → F2} {light δ δ' : ℝ}
    (h : Reflects Q C y light (Set.Icc δ δ')) (h' : Reflects Q' C y light (Set.Icc δ δ')) (some : Q.solutions.Nonempty)
    (none : Q'.solutions = ∅) : δ ≤ light :=
  let ⟨c, hc, near⟩ := h.close some
  (h'.far none c hc).1.trans near

/-- In Theorem 2.1 a light word is not heavy, once `ε` is small. -/
theorem light_lt_heavy {r : ℕ} (hr : 2 ≤ r) {ε : ℝ} (small : ε ≤ 1 / 100) : 1 / 2 ^ r + ε < γ r - ε := by
  have : (1 : ℝ) / 2 ^ r ≤ 1 / 2 ^ 2 := one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ one_le_two hr)
  linarith [lt_γ r]

end DecodingHard
