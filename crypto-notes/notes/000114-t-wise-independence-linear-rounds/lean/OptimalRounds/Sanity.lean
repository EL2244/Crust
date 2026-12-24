import OptimalRounds.Main

/-!
# Tests of the definitions

A uniform permutation meets the notions of closeness with no error, and ciphers that are too short or linear do not meet
them. The conditions on S-boxes and matrices exclude the identity. The first matrix of a LowMC-like cipher can be left
out, as LowMC does. Each of the three theorems has an instance.
-/

noncomputable section
namespace OptimalRounds.Sanity
open Equiv Function AESIndependence
open Real (logb)

/-! ## The notions of closeness -/

section
variable {V : Type} [Fintype V] {t r : ℕ} {ε : ℝ}

theorem uniform_is_close [Nonempty V] (ht : t ≤ Fintype.card V) :
    PointwiseClose (uniformPermutation V) t 0 ∧ ResistsQueries (uniformPermutation V) t 0 :=
  have close : PointwiseClose (uniformPermutation V) t 0 := fun _ _ _ _ => by simp
  ⟨close, (separation_of_pointwise close).resistsQueries (isRandomPerm_law fun π : Perm V => π.bijective) ht⟩

/-- A public permutation of the inputs does not matter. -/
theorem pointwiseClose_comp {K : Type} [Finite K] [Nonempty K] (e : K → V → V) (σ : Perm V) :
    PointwiseClose (law fun k => e k ∘ σ) t ε ↔ PointwiseClose (law e) t ε := by
  have same (x y : Fin t → V) : sends (law fun k => e k ∘ σ) x y = sends (law e) (σ ∘ x) y := by
    simp only [sends, pr_law, comp_apply]
  simp only [pointwiseClose_iff, same]
  refine ⟨fun close x y hx hy => ?_, fun close x y hx hy => close _ y (σ.injective.comp hx) hy⟩
  simpa [comp_def] using close (σ.symm ∘ x) y (σ.symm.injective.comp hx) hy

variable [AddCommGroup V]

/-- **Remark 11.3.** Against fewer than `t - 1` rounds, some attacker has advantage above 1/2. -/
theorem few_rounds_fail (π : ℕ → Perm V) (birthday : t ^ 2 ≤ Fintype.card V) (few : r + 1 < t) :
    ¬ResistsQueries (withRandomKeys π r) t (1 / 2) :=
  fun resists => not_le.2 few (rounds_ge_queries birthday resists.statisticallyClose)

/-- **Section 3.1.** With linear rounds all keys collapse into one, so no number of rounds is enough for two inputs. -/
theorem linear_rounds_fail (π : ℕ → V ≃+ V) (three : 3 ≤ Fintype.card V) (hε : ε < 1) :
    ¬SeparationAtMost (withRandomKeys (fun i => (π i).toEquiv) r) 2 ε := fun close => by
  classical
  have collapse (r : ℕ) : ∃ L : V → V, ∀ keys, ∃ u,
      (fun x => L x + u) = ⇑(keyAlternating (fun i => (π i).toEquiv) r keys) := by
    induction r with
    | zero => exact ⟨id, fun keys => ⟨keys 0, rfl⟩⟩
    | succ r ih =>
      obtain ⟨L, ih⟩ := ih
      refine ⟨π r ∘ L, fun keys => ?_⟩
      obtain ⟨u, hu⟩ := ih (Fin.init keys)
      refine ⟨π r u + keys (Fin.last _), funext fun x => ?_⟩
      show _ = π r (keyAlternating (fun i => (π i).toEquiv) r (Fin.init keys) x) + keys (Fin.last _)
      rw [← hu, map_add, add_assoc, comp_apply]
  obtain ⟨L, collapse⟩ := collapse r
  have count := (descFactorial_le_card (by omega) hε close (Finset.univ.image fun u x => L x + u) fun keys =>
    Finset.mem_image.2 ((collapse keys).imp fun _ hu => ⟨Finset.mem_univ _, hu⟩)).trans Finset.card_image_le
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_of_le three
  rw [Finset.card_univ, hN, Nat.descFactorial_succ, Nat.descFactorial_one, show 3 + N - 1 = 2 + N by omega] at count
  nlinarith

/-- A linear round keeps the full length of some bias on two inputs, however often it is repeated. -/
theorem linear_rounds_keep_bias {n : ℕ} {c : ℝ} (R : V ≃+ V) (card : Fintype.card V = 2 ^ n)
    (three : 3 ≤ Fintype.card V) (hc : c < 1) : ¬ShrinksBias (withRandomKeys (fun _ => R.toEquiv) r) 2 c := by
  intro shrinks
  have shrinks := shrinksBias_mono shrinks (le_max_left c 0)
  obtain ⟨k, small⟩ := exists_pow_lt_of_lt_one (x := (2 : ℝ) ^ (-(n * ((2 : ℕ) - 1) + 1) : ℝ)) (by positivity)
    (max_lt hc one_pos)
  exact linear_rounds_fail (fun _ => R) three (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos one_pos))
    (separation_of_pointwise (pointwise_of_norm_iterated card two_pos
      (shrinksBias_repeat shrinks (le_max_right c 0) (le_refl (r * k))) (by positivity) small.le))

end

/-- A property that holds for all but a fraction below 1 of the choices holds for one of them. -/
theorem exists_of_forAllBut {Ω : Type} [Finite Ω] [Nonempty Ω] {ε : ℝ} {P : Ω → Prop} (most : ForAllBut ε P)
    (hε : ε < 1) : ∃ ω, P ω :=
  (Law.exists_not_of_pr_lt_one _ (lt_of_le_of_lt most hε)).imp fun _ h => not_not.1 h.2

/-! ## The conditions on the components -/

theorem identity_is_affine : affineComponents id = 7 := by decide +kernel

theorem identity_is_not_mds : ¬IsMDS (.refl (Fin 4 → Word 8)) := fun mds => by
  have zero := mds {0} {1} rfl (Pi.single 1 1) (fun j hj => Pi.single_eq_of_ne (by simpa using hj) _) (by simp)
  simpa using congrFun (congrFun zero 1) 0

theorem identity_does_not_generate : ¬Generation (1 : Perm (Word 3)) := fun generates => by
  have only : alternatingGroup (Word 3) ≤ translations (Word 3) := by
    refine generates.ge.trans ((Subgroup.closure_le _).2 ?_)
    rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩) <;> simpa using addKey_mem u
  obtain ⟨u, hu⟩ := only (x := swap 0 ![1, 0, 0] * swap 0 ![0, 1, 0]) (by
    rw [Perm.mem_alternatingGroup, map_mul, Perm.sign_swap (by decide), Perm.sign_swap (by decide)]
    rfl)
  have moved : 0 + u = _ := DFunLike.congr_fun hu 0
  have fixed : 1 + u = _ := DFunLike.congr_fun hu 1
  revert u
  decide

/-! ## The first step of LowMC -/

section
variable (L : LowMC) {r K t : ℕ} {ε : ℝ} (M : L.Matrices r)

private theorem encrypt_first (u : Fin (r + 1) → L.Block) (v : L.Block) :
    L.encrypt r M (update u 0 (u 0 + v)) = L.encrypt r (update M 0 1) u ∘ LowMC.affineMap (M 0) v := by
  funext x
  induction r with
  | zero => simp [LowMC.encrypt, add_assoc, add_comm v]
  | succ r ih =>
    have first : (0 : Fin (r + 2)) = Fin.castSucc 0 := rfl
    have last : Fin.last (r + 1) ≠ 0 := (Fin.last_pos).ne'
    simp only [LowMC.encrypt, comp_apply, update_of_ne last]
    rw [first, Fin.init_update_castSucc, Fin.init_update_castSucc]
    exact congrArg (fun y => (M (Fin.last _)).val.mulVec (L.sboxLayer y) + u (Fin.last _))
      (ih (Fin.init M) (Fin.init u))

/-- **After Remark 10.4.** LowMC starts with a key alone. The public matrix `M₀` only renames the inputs, so it can be
the identity. -/
theorem first_matrix_is_idle :
    PointwiseClose (L.withMatrices M) t ε ↔ PointwiseClose (L.withMatrices (update M 0 1)) t ε := by
  refine (iff_of_eq (congrArg (fun e => PointwiseClose (law e) t ε) (funext fun u => ?_))).trans
    (pointwiseClose_comp _ (LowMC.affineMap (M 0) 0))
  rw [← encrypt_first, add_zero, update_eq_self]

/-- With a key schedule, the public vector `v₀` can be zero as well. -/
theorem first_constant_is_idle (G : L.Schedule r K) : PointwiseClose (L.withSchedule M G) t ε ↔
    PointwiseClose (L.withSchedule (update M 0 1) (update G 0 ((G 0).1, 0))) t ε := by
  refine (iff_of_eq (congrArg (fun e => PointwiseClose (law e) t ε) (funext fun z => ?_))).trans
    (pointwiseClose_comp _ (LowMC.affineMap (M 0) (G 0).2))
  rw [← encrypt_first]
  refine congrArg _ (funext fun j => ?_)
  obtain rfl | ne := eq_or_ne j 0 <;> simp [*]

end

/-! ## Instances of the theorems -/

/-- The four-word cipher on 128 bits, with 132 rounds and four queries. -/
theorem four_word_instance : ResistsQueries (fourWordCipher (GaloisField 2 32) 132) 4 (2 ^ (-64 : ℝ)) :=
  have word := GaloisField.fintype_card 2 32 (by omega)
  (separation_of_pointwise ((four_word_128_bits _ 132 word).2 le_rfl)).resistsQueries (isRandomPerm_withRandomKeys _ _)
    (by rw [Fintype.card_fun, word]; norm_num)

/-- The S-box of LowMC on 129 bits, with suitable matrices for every number of inputs. -/
theorem lowMC_instance : ∃ L : LowMC, L.sbox = lowMCSBox ∧ L.n = 129 ∧ ∀ t r : ℕ, InRange 129 t 128 →
    7.31 * t ≤ (r : ℝ) → ∃ M : L.Matrices r, PointwiseClose (L.withMatrices M) t (2 ^ (-128 : ℝ)) := by
  obtain ⟨L, sbox, boxes, full⟩ := lowMC_layers_exist (g := 43) (by omega) 0
  exact ⟨L, sbox, by rw [LowMC.n, boxes, full], fun t r range enough =>
    exists_of_forAllBut (lowMC_129_bits L t r sbox boxes full range enough) range.error_lt_one⟩

/-- The S-box of AES on `m` columns of four bytes. For all large `m` there is a good word permutation, and the
range of `t` is not empty. -/
theorem sparse_instance :
    let bits (x : AES.Byte) : Word 8 := fun i => if x[i] then 1 else 0
    ∃ (S : Perm (Word 8)) (M : (Fin 4 → Word 8) ≃+ (Fin 4 → Word 8)) (C : ℝ),
      (∀ x, S (bits x) = bits (AES.sbox x)) ∧ IsMDS M ∧ 0 < C ∧ ∀ m : ℕ, C < m * 4 →
        2 ≤ (2 : ℝ) ^ (m * 4 / C) ∧ ∃ ϖ : Perm (Fin m × Fin 4), ∀ t r : ℕ, 2 ≤ t → t ≤ (2 : ℝ) ^ (m * 4 / C) →
          C * (t + logb 2 (m * 4)) ≤ r → ResistsQueries (sparseCipher S (fun _ => M) ϖ r) t (2 ^ (-(m * 4) / C)) := by
  obtain ⟨mds, -, S, aes, generates⟩ := sparse_ciphers_exist
  obtain ⟨M, mds⟩ := mds 4 8 (by norm_num)
  obtain ⟨C, pos, most⟩ := sparse_rounds 4 8 le_rfl (by omega)
  refine ⟨S, M, C, aes, mds, pos, fun m large => ⟨?_, ?_⟩⟩
  · simpa using Real.rpow_le_rpow_of_exponent_le one_le_two ((one_le_div pos).2 large.le)
  · have m_pos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; linarith [show ((0 : ℕ) : ℝ) = 0 from Nat.cast_zero])
    obtain ⟨ϖ, good⟩ := exists_of_forAllBut (most m m_pos) ((div_lt_one (by positivity)).2 (by exact_mod_cast large))
    exact ⟨ϖ, fun t r two_le ht enough => ((good S _ generates (fun _ => mds) t r two_le ht).2.2 enough).2⟩

/-- The lemmas on the sparse cipher take its components in one structure, which has members of every size. -/
theorem sparse_designs_exist (m : ℕ) : Nonempty (Sparse.Design m 4 8) := by
  obtain ⟨mds, generates, -⟩ := sparse_ciphers_exist
  obtain ⟨M, mds⟩ := mds 4 8 (by norm_num)
  obtain ⟨S, generates⟩ := generates 8 (by omega)
  exact ⟨⟨S, fun _ => M, 1, generates, fun _ => mds⟩⟩

end OptimalRounds.Sanity
