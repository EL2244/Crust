import PlainMinRank.Sanity.Easy
import PlainMinRank.Scheme.Correctness
import PlainMinRank.Primitives.Hardness

/-!
# Broken objects fail

Support learning is easy once the noisy codewords outnumber the rank, if there are few matrices. Independent noise would not
show this. The scheme is insecure without its public matrices.
-/

namespace PlainMinRank.Sanity
open Complexity Cryptography Filter Matrix Shared

/-! ## The common column space can be seen -/

/-- The first column of each public matrix and of each of the first `c` noisy codewords. -/
def firstColumns {n K v : ℕ} (c : ℕ) (x : (Fin K → Mat n n) × (Fin v → Mat n n)) : Fin K ⊕ Fin c → Fin n → F2 :=
  let first (A : Mat n n) : Fin n → F2 := A *ᵥ fun j => if j.1 = 0 then 1 else 0
  Sum.elim (fun k => first (x.1 k)) fun i => ∑ i', if i'.1 = i.1 then first (x.2 i') else 0

theorem firstColumns_inr {n K v c : ℕ} (le : c ≤ v) (x : (Fin K → Mat n n) × (Fin v → Mat n n)) (i : Fin c) :
    firstColumns c x (.inr i) = x.2 (i.castLE le) *ᵥ fun j => if j.1 = 0 then 1 else 0 := by
  have pick (i' : Fin v) : i'.1 = i.1 ↔ i' = i.castLE le := by simp [Fin.ext_iff]
  simp [firstColumns, pick]

theorem firstColumns_dependent {n K r v : ℕ} (many : r + 1 ≤ v) (A : Fin K → Mat n n) (s : Fin v → Str K) (L : Mat n r)
    (R : Fin v → Mat r n) : ¬LinearIndependent F2 (firstColumns (r + 1) (A, fun i => codeword A (s i) + L * R i)) := by
  let e (j : Fin n) : F2 := if j.1 = 0 then 1 else 0
  obtain ⟨u, kernel, i, hi⟩ := Fintype.not_linearIndependent_iff.1
    fun h : LinearIndependent F2 fun i : Fin (r + 1) => R (i.castLE many) *ᵥ e => by simpa using h.fintype_card_le_finrank
  refine Fintype.not_linearIndependent_iff.2 ⟨Sum.elim (fun k => ∑ i, u i * s (i.castLE many) k) u, ?_, .inr i, hi⟩
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, firstColumns_inr many]
  change ∑ k, (∑ i, u i * s (i.castLE many) k) • A k *ᵥ e +
    ∑ i, u i • (codeword A (s (i.castLE many)) + L * R (i.castLE many)) *ᵥ e = 0
  simp only [add_mulVec, ← mulVec_mulVec, smul_add, Finset.sum_add_distrib, ← mulVec_smul L, ← mulVec_sum, kernel, mulVec_zero,
    add_zero, codeword, sum_mulVec, smul_mulVec, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]
  exact ZModModule.add_self _

theorem law_firstColumns {n K v c : ℕ} (pos : 0 < n) (le : c ≤ v) : law (firstColumns (n := n) (K := K) (v := v) c) = unif _ := by
  have pick (j : Fin n) : j.1 = 0 ↔ j = ⟨0, pos⟩ := by simp [Fin.ext_iff]
  refine law_of_surjective (.mk' (firstColumns c) fun _ _ => funext fun p => ?_) fun w =>
    ⟨(fun k => of fun i _ => w (.inl k) i, fun i' => of fun i _ => if h : i'.1 < c then w (.inr ⟨i', h⟩) i else 0), ?_⟩
  · rcases p with k | i
    · simp [firstColumns, add_mulVec]
    · simp [firstColumns_inr le, add_mulVec]
  · change firstColumns c _ = w
    ext (k | i') i
    · simp [firstColumns, mulVec, dotProduct, pick]
    · simp [firstColumns_inr le, mulVec, dotProduct, pick]

open Classical in
/-- The test: accept if these columns are linearly dependent. -/
noncomputable def supportTest {n K v : ℕ} (r : ℕ) (I : (Fin K → Mat n n) × (Fin v → Mat n n)) : F2 :=
  if LinearIndependent F2 (firstColumns (r + 1) I) then 0 else 1

theorem supportTest_advantage {n K r v : ℕ} (few : K + (r + 1) + 2 ≤ n) (many : r + 1 ≤ v) :
    3 / 4 ≤ (supportLearning n n K r v).pr (supportTest r · = 1) -
      (unif _).pr (supportTest (n := n) (K := K) (v := v) r · = 1) := by
  have always : (supportLearning n n K r v).pr (fun I => ¬LinearIndependent F2 (firstColumns (r + 1) I)) = 1 :=
    Law.pr_eq_one_iff.2 fun I h => by
      simp [supportLearning] at h
      obtain ⟨A, s, L, R, rfl⟩ := h
      exact firstColumns_dependent many A s L R
  have rare := (pr_not_linearIndependent_le (K := F2) (V := Fin n → F2) (ι := Fin K ⊕ Fin (r + 1))).trans
    (show _ ≤ (1 / 2 ^ 2 : ℝ) by
      rw [div_le_div_iff₀ (by simp) (by positivity)]
      simpa [← pow_add] using pow_le_pow_right₀ (one_le_two (α := ℝ)) few)
  simp only [supportTest, ite_eq_right_iff, zero_ne_one, imp_false]
  rw [always, pr_unif_comp (law_firstColumns (by omega) many) (¬LinearIndependent F2 ·)]
  linarith

theorem polySize_supportTest {K r v : ℕ → ℕ} (hK : PolyBounded K) (hr : PolyBounded r) (hv : PolyBounded v) :
    PolySize fun n => supportTest (n := n) (K := K n) (v := v n) (r n) := by
  refine .of_advice (fun n => (K n, r n, v n)) ((short_advice hK).pair ((short_advice hr).pair (short_advice hv)))
    fun e hn h => ?_
  have : PTime e K := h.fst
  have : PTime e r := h.snd.fst
  have : PTime e v := h.snd.snd
  unfold supportTest firstColumns
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> ptime

/-- **Support learning is easy with fewer than `n` matrices and more noisy codewords than the rank.** So Theorem 1.3 needs a
bound on `z`. -/
theorem easy_with_many_codewords (𝒞 : Circuits) (level : Growth) {x y z : ℝ} (hx : 0 < x) (few : x < 1) (hy : 0 < y) (lt : y < 1)
    (many : y < z) : ¬Hard 𝒞 level (supportLearningAt x y z) := by
  have sizes : ∀ᶠ n : ℕ in atTop, power n x + (power n y + 1) + 2 ≤ n ∧ power n y + 1 ≤ power n z := by
    unfold power
    growth
  exact not_indist_of_test (polySize_supportTest (polyBounded_power x) (polyBounded_power y) (polyBounded_power z))
    (sizes.mono fun _ h => supportTest_advantage h.1 h.2) 𝒞 level

/-! ## The scheme needs its public matrices -/

/-- Decryption without a key. -/
noncomputable def readMessage {n v : ℕ} (r : ℕ) (x : ((Fin 0 → Mat n n) × (Fin v → Mat n n)) × Mat 0 v × Mat v v) : F2 :=
  if x.2.2.rank ≤ r ^ 2 then 1 else 0

theorem readMessage_advantage {n r v : ℕ} (many : r ^ 2 + 2 ≤ v) :
    3 / 4 ≤ ((schemeWith n r 0 v).view fun _ => 0).pr (readMessage r · = 1) -
      ((schemeWith n r 0 v).view fun _ => 1).pr (readMessage r · = 1) := by
  have zero : ((schemeWith n r 0 v).view fun _ => 0).pr (·.2.2.rank ≤ r ^ 2) = 1 := Law.pr_eq_one_iff.2 fun x h => by
    simp only [schemeWith, Encryption.view, Law.bind_eq, Law.pure_eq, Law.mem_support_bind, Law.mem_support_map,
      Law.support_pure, Finset.mem_singleton] at h
    obtain ⟨_, ⟨A, -, S, -, L, -, R, -, rfl⟩, _, ⟨L', -, R', -, U, -, rfl⟩, rfl⟩ := h
    simpa [codeword] using rank_table_le L R L' R'
  have one : ((schemeWith n r 0 v).view fun _ => 1).pr (·.2.2.rank ≤ r ^ 2) = (unif (Mat v v)).pr (·.rank ≤ r ^ 2) := by
    simp only [schemeWith, Encryption.view, Law.bind_eq, Law.pure_eq, Law.bind_pure_comp, Law.pr_bind, Law.pr_map, Law.ex_bind,
      Law.ex_map, one_ne_zero, ite_false, Law.ex_const]
  have rare := (pr_rank_le (m := Fin v) (n := Fin v) (K := F2) (r ^ 2)).trans (show _ ≤ (4 / 2 ^ 4 : ℝ) by
    have : 2 * 2 ≤ (v - r ^ 2) * (v - r ^ 2) := Nat.mul_le_mul (by omega) (by omega)
    simpa using div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 4 by norm_num) (by positivity) (pow_le_pow_right₀ one_le_two this))
  simp only [readMessage, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
  rw [zero, one]
  linarith

theorem polySize_readMessage {r : ℕ → ℕ} (hr : PolyBounded r) :
    PolySize fun n => readMessage (n := n) (v := 8 * r n ^ 2) (r n) := by
  refine .of_advice r (short_advice hr) fun e hn h => ?_
  have : PTime e fun n => 8 * r n ^ 2 := by ptime
  unfold readMessage
  refine ⟨?_, ?_, ?_⟩ <;> ptime

/-- **Without public matrices the scheme is insecure,** although it is still correct (`schemeWith_correct`). -/
theorem insecure_without_public_matrices (𝒞 : Circuits) (level : Growth) {y : ℝ} (pos : 0 < y) :
    ¬level.holds fun n => 𝒞.Secure (schemeWith n (power n y) 0 (8 * power n y ^ 2)) := by
  have sizes : ∀ᶠ n : ℕ in atTop, power n y ^ 2 + 2 ≤ 8 * power n y ^ 2 := by
    unfold power
    growth
  exact not_indist_of_test (polySize_readMessage (polyBounded_power y)) (sizes.mono fun _ => readMessage_advantage) 𝒞 level

end PlainMinRank.Sanity
