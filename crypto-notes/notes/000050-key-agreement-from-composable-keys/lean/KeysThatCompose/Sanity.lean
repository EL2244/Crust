import KeysThatCompose.Background.EvenKeys
import KeysThatCompose.Background.Matching
import KeysThatCompose.Formulas
import KeysThatCompose.MissingCipher.Substitution
import KeysThatCompose.Pairs.Orbit
import KeysThatCompose.Solvable.Ends
import Shared.Cryptography.Ideal.Simulation

/-!
# Checks on the definitions

The substitution cipher meets each assumption on ciphers up to a point, and fails it beyond that point. So do random
names. Parties who say nothing agree on nothing, and a literal that a test refutes cannot be derived from true ones.
-/

noncomputable section
namespace KeysThatCompose.Sanity
open Complexity Cryptography Filter Substitution

variable {n t S : ℕ} {ε : ℝ}

/-- The plaintexts of the substitution cipher, in the form that the main theorem asks for. -/
abbrev letters (n : ℕ) : Law (substitution n).Block := plaintexts (Key n) (.pure (letter n 0))

theorem letters_eq [NeZero n] : letters n = law fun y : Fin n => letter n y :=
  (law_congr fun g => smul_letter g ⟨0, NeZero.pos n⟩).trans (law_comp (law_perm_apply _) fun y : Fin n => letter n y)

/-! ## Finding a working key -/

/-- From `n / 2` known letters, no circuit of any size finds a working key. -/
theorem substitution_resists (large : 100 ≤ n) (few : 2 * t ≤ n) : ResistsKeyRecovery (Key n) (letters n) t S :=
  fun A _ => by
    have : NeZero n := ⟨by omega⟩
    rw [letters_eq]
    exact recoveryRate_lt large few letter_injective smul_letter A

/-- Match the places of the 1s in the plaintexts with those in the ciphertexts. -/
def readOff (pairs : Fin t → (substitution n).Block × (substitution n).Block) : Key n :=
  matchColors (K := Fin t → F2) (fun i k => (pairs k).1.1 i) fun j k => (pairs k).2.1 j

theorem readOff_seen (g : Key n) (seen : Fin t → Fin n) (k : Fin t) :
    readOff (fun i => (letter n (seen i), g • letter n (seen i))) (seen k) = g (seen k) := by
  have color := congrFun (color_matchColors (K := Fin t → F2) (g := g) (c := fun i k => (letter n (seen k)).1 i)
    (c' := fun j k => (g • letter n (seen k)).1 j)
    (fun x => funext fun k => congrArg (letter n (seen k)).1 (g.symm_apply_apply x)) (seen k)) k
  rw [smul_letter] at color
  have one : (letter n (g (seen k))).1 (readOff (fun i => (letter n (seen i), g • letter n (seen i))) (seen k)) = 1 :=
    color.trans (ite_eq_left rfl)
  exact Fin.ext (by_contra fun ne => zero_ne_one ((ite_eq_right ne).symm.trans one))

theorem half_le_recoveryRate [NeZero n] (many : n ≤ t) : 1 / 2 ≤ recoveryRate (letters n) (readOff (t := t)) := by
  have pos : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have seldom (y : Fin n) : (((unif (Fin n)).iid (Fin t)).pr fun seen => ∀ i, seen i ≠ y) ≤ 1 / 2 := by
    rw [Law.pr_iid_forall _ (· ≠ y), Law.pr_not, pr_unif_eq, Fintype.card_fin, Fintype.card_fin]
    calc (1 - 1 / n : ℝ) ^ t ≤ (1 - 1 / n) ^ n :=
          pow_le_pow_of_le_one (sub_nonneg.2 ((div_le_one (by linarith)).2 pos)) (sub_le_self _ (by positivity)) many
      _ ≤ Real.exp (-1) := Real.one_sub_div_pow_le_exp_neg pos
      _ ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp 1])
  refine Law.const_le_ex _ fun g => ?_
  simp only [letters_eq, knownPairs, law, Law.map_map, Law.iid, Law.pi_map, Law.ex_map, Law.pr_map]
  simp only [Law.pr_eq]
  rw [Law.ex_comm]
  refine Law.const_le_ex _ fun y => ?_
  rw [← Law.pr_eq]
  refine le_trans ?_ (Law.pr_mono _ (E := fun seen => ¬∀ i, seen i ≠ y) fun seen h => ?_)
  · rw [Law.pr_not]
    linarith [seldom y]
  · obtain ⟨k, rfl⟩ : ∃ k, seen k = y := by simpa using h
    rw [smul_letter, smul_letter, readOff_seen]

/-- From `161 n` known letters, a circuit of polynomial size does find one. -/
theorem substitution_is_broken :
    ∃ c, ∀ᶠ n in atTop, ¬ResistsKeyRecovery (Key n) (letters n) (161 * n) (n ^ c) := by
  have space := isEfficient_substitution.pspace PTime.self
  obtain ⟨size, bound, circ⟩ : PCirc enc fun n => readOff (n := n) (t := 161 * n) :=
    .of_ptime (ptime_matchColors (by ptime) (by ptime) (by ptime))
  obtain ⟨c, small⟩ := Shared.polyBounded_iff_eventually.1 (polyBounded_of_pbound bound)
  refine ⟨c, ?_⟩
  filter_upwards [small, eventually_gt_atTop 0] with n small pos resists
  have : NeZero n := ⟨pos.ne'⟩
  exact (resists _ ((circ n).mono small)).not_ge (half_le_recoveryRate (by omega))

/-! ## Looking random -/

theorem collision_letters [NeZero n] : (letters n).collision = 1 / n := by
  rw [letters_eq, Law.collision_eq_pr, law, Law.map_prod_map, Law.pr_map]
  simp only [letter_injective.eq_iff]
  rw [← Law.collision_eq_pr, collision_unif, Fintype.card_fin]

/-- The ciphertexts of `t` random letters look like fresh letters to circuits of any size, up to two birthday bounds.
For two samples the bound is `2 / n`. -/
theorem substitution_is_pseudorandom [NeZero n] : PseudorandomOn (Key n) (letters n) t S (2 * (t.choose 2 / n)) := by
  have close : Close (t.choose 2 / n + t.choose 2 / n)
      ((unif (Fin t → Fin n)).bind fun y => (law fun (g : Key n) i => g (y i)).map (y, ·))
      ((unif (Fin t → Fin n)).prod (unif (Fin t → Fin n))) := by
    refine (Close.bind_of_bad _ (bad := fun y => ¬Function.Injective y) (by positivity) fun y distinct =>
      Close.map ?_ _).mono (add_le_add le_rfl ?_)
    · simpa using close_perm_comp (not_not.1 distinct)
    · simpa using pr_not_injective_le_choose (ι := Fin t) (α := Fin n)
  rw [two_mul, PseudorandomOn, letters_eq]
  convert (close.map fun p i => (letter n (p.1 i), letter n (p.2 i))).indist using 1
  · unfold knownPairs
    simp only [law, Law.map_map, Law.iid, Law.pi_map, smul_letter, unif_fun, Law.bind_map]
    exact Law.bind_comm ..
  · simp only [law, Law.map_prod_map, Law.iid, Law.pi_map, Law.pi_prod, unif_fun, Law.map_map]

/-- Equal plaintexts have equal ciphertexts, and a small circuit tests for that. -/
theorem collision_le_of_pseudorandom {G : Type} [Group G] [Finite G] {C : Cipher G} {μ : Law C.Block}
    (h : PseudorandomOn G μ 2 S ε) (spread : μ.collision ≤ 1 / 2) (large : 4 * C.length < S) : μ.collision ≤ 2 * ε := by
  have rare := Solvable.repeats_are_rare h spread large (i := 0) (j := 1) (by decide)
  simp only [Law.pr_pi_update _ 0 fun Y : Fin 2 → C.Block => Y 0 = Y 1, Function.update_self,
    Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)] at rare
  exact (Law.ex_pi_apply (fun _ : Fin 2 => μ) 1 μ.mass).ge.trans rare

/-- So the bound for two letters cannot fall below `1 / (2 n)`. -/
theorem substitution_is_not_more_pseudorandom (two : 2 ≤ n) (large : 4 * n < S)
    (h : PseudorandomOn (Key n) (letters n) 2 S ε) : 1 / n ≤ 2 * ε :=
  have : NeZero n := ⟨by omega⟩
  collision_letters.ge.trans <| collision_le_of_pseudorandom h
    (collision_letters.trans_le (one_div_le_one_div_of_le two_pos (by exact_mod_cast two))) large

/-! ## Even keys -/

/-- A cipher may be used with its even keys only. -/
def evenKeys (C : Cipher (Key n)) : Cipher (EvenKey n) where
  length := C.length
  blocks := C.blocks
  action := inferInstanceAs (MulAction (EvenKey n) C.Block)

theorem isEfficient_evenKeys {C : ∀ n, Cipher (Key n)} (hC : Cipher.IsEfficient C) :
    Cipher.IsEfficient fun n => evenKeys (C n) where
  length := hC.length
  encrypt := efficient_iff.2 <|
    have _ := hC.paction PTime.self
    show PTime (ext enc fun n => EvenKey n × (C n).Block) fun p => p.2.1.1 • p.2.2 by ptime

/-- The even keys of the substitution cipher can be compared, so `comparing_keys_finds_them` applies to them. -/
theorem even_substitution_keys_are_compared (three : 3 ≤ n) (large : 4 * n < S) :
    ¬ResistsComparison (EvenKey n) (randomEncryption (X := (evenKeys (substitution n)).Block) (EvenKey n) (letter n 2))
      S (1 / S) := fun h => by
  have : NeZero n := ⟨by omega⟩
  have pos : (3 : ℝ) ≤ n := by exact_mod_cast three
  have uniform : randomEncryption (X := (evenKeys (substitution n)).Block) (EvenKey n) (letter n 2) = letters n := by
    have third (g : Key n) : (makeEven g).1 ⟨2, three⟩ = g ⟨2, three⟩ := by
      unfold makeEven
      split_ifs
      exacts [rfl, congrArg g (Equiv.swap_apply_of_ne_of_ne (by simp) (by simp))]
    rw [letters_eq, ← law_comp (law_perm_apply (⟨2, three⟩ : Fin n))]
    exact (law_comp law_makeEven _).symm.trans <|
      law_congr fun g => (smul_letter (makeEven g).1 ⟨2, three⟩).trans (by rw [third])
  have spread :
      (randomEncryption (X := (evenKeys (substitution n)).Block) (EvenKey n) (letter n 2)).collision = 1 / n :=
    uniform ▸ collision_letters
  have rare := collision_le_of_pseudorandom (Pairs.resistsComparison_iff.1 h)
    (spread.trans_le (one_div_le_one_div_of_le two_pos (by linarith))) large
  have : (4 * n : ℝ) < S := by exact_mod_cast large
  rw [spread, mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)] at rare
  linarith

/-! ## Random names -/

/-- Meet in the middle: the encryptions of a plaintext under a subgroup of keys, and the decryptions of its ciphertext
under one key from each coset, have a name in common. -/
theorem names_meet_in_the_middle (H : Subgroup (Key n)) :
    ∃ A : (Fin 1 → Key n × Key n) → QueryAlg (Key n × Key n) (Key n) (Key n),
      (∀ p, (A p).AtMost (Nat.card H + H.index)) ∧ ∀ (name : Equiv.Perm (Key n)) (g : Key n) (y : Fin 1 → Key n),
        (A fun i => (name (y i), name (g * y i))).run (fun (h, x) => name (h * name.symm x)) = g := by
  classical
  have := Fintype.ofFinite (Key n ⧸ H)
  have asks (p : Fin 1 → Key n × Key n) :=
    ((HasQueries.pi fun h : H => .query (R := Key n) (h.1, (p 0).1)).pair
      (HasQueries.pi fun c : Key n ⧸ H => .query (R := Key n) (c.out⁻¹, (p 0).2))).map fun names =>
        if meet : ∃ m : H × (Key n ⧸ H), names.1 m.1 = names.2 m.2 then meet.choose.2.out * meet.choose.1 else 1
  choose A few run using asks
  refine ⟨A, fun p => (few p).mono (by simp [Subgroup.index]), fun name g y => ?_⟩
  have same (m : H × (Key n ⧸ H)) : name (m.1 * y 0) = name (m.2.out⁻¹ * (g * y 0)) ↔ m.2.out * m.1 = g := by
    rw [name.injective.eq_iff, ← mul_assoc, mul_left_inj, eq_inv_mul_iff_mul_eq]
  have meet : ∃ m : H × (Key n ⧸ H), name (m.1 * y 0) = name (m.2.out⁻¹ * (g * y 0)) :=
    ⟨(⟨(g : Key n ⧸ H).out⁻¹ * g, QuotientGroup.eq.1 (Quotient.out_eq _)⟩, g), (same _).2 (mul_inv_cancel_left ..)⟩
  rw [run]
  simp only [Equiv.symm_apply_apply]
  rw [dite_eq_left meet]
  exact (same _).1 meet.choose_spec

/-- So `2 √(n · n!)` queries always find the key, and the bound in the ideal model is tight up to a factor `O(√n)`. -/
theorem random_names_give_way (pos : 0 < n) :
    ∃ (q : ℕ) (A : (Fin 1 → Key n × Key n) → QueryAlg (Key n × Key n) (Key n) (Key n)),
      q ^ 2 ≤ 4 * (n * n.factorial) ∧ (∀ p, (A p).AtMost q) ∧
        ∀ (name : Equiv.Perm (Key n)) (g : Key n) (y : Fin 1 → Key n),
          (A fun i => (name (y i), name (g * y i))).run (fun (h, x) => name (h * name.symm x)) = g := by
  have one : 1 ≤ n * n.factorial := Nat.mul_pos pos n.factorial_pos
  let k := Nat.findGreatest (fun k => k.factorial ^ 2 ≤ n * n.factorial) n
  have le : k ≤ n := Nat.findGreatest_le n
  have small : k.factorial ^ 2 ≤ n * n.factorial :=
    Nat.findGreatest_spec (P := fun k => k.factorial ^ 2 ≤ n * n.factorial) n.zero_le (by simpa using one)
  let H := (Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb le)).range
  have card : Nat.card H = k.factorial := by
    rw [← Nat.card_congr (MonoidHom.ofInjective (Equiv.Perm.viaEmbeddingHom_injective _)).toEquiv]
    simp [Fintype.card_perm]
  have split : k.factorial * H.index = n.factorial := by
    rw [← card, H.card_mul_index]
    simp [Fintype.card_perm]
  have few : H.index ^ 2 ≤ n * n.factorial := by
    rcases le.eq_or_lt with all | lt
    · have : H.index = 1 := Nat.eq_of_mul_eq_mul_left n.factorial_pos <|
        ((congrArg (·.factorial * H.index) all).symm.trans split).trans (mul_one _).symm
      rwa [this, one_pow]
    · have large : n * n.factorial ≤ ((k + 1) * k.factorial) ^ 2 :=
        (not_le.1 (Nat.findGreatest_is_greatest (P := fun k => k.factorial ^ 2 ≤ n * n.factorial) k.lt_succ_self lt)).le
      refine Nat.le_of_mul_le_mul_right ?_ one
      calc H.index ^ 2 * (n * n.factorial) ≤ H.index ^ 2 * (n * k.factorial) ^ 2 := by
            gcongr
            exact large.trans (by gcongr; exact lt)
        _ = (n * (k.factorial * H.index)) ^ 2 := by ring
        _ = _ := by rw [split, sq]
  obtain ⟨A, asks, finds⟩ := names_meet_in_the_middle H
  refine ⟨_, A, ?_, asks, finds⟩
  rw [card]
  zify at small few ⊢
  nlinarith [sq_nonneg ((k.factorial : ℤ) - H.index)]

/-! ## The level `AsLongAs` -/

/-- Without messages there is no key agreement under an assumption that holds. -/
theorem silence_is_not_agreement : ¬KeyAgreementIn (fun _ => 0) (AsLongAs fun _ _ => True) := by
  rintro ⟨a, b, m, P, -, silent, secure⟩
  obtain ⟨n, ⟨error, secret⟩, large⟩ :=
    ((secure.polynomially (by monotonic) (fun _ => .of_forall fun _ => trivial) 1).and (eventually_ge_atTop 5)).exists
  have empty (a b) : (P n).transcript a b = [] := by rw [Protocol.transcript, Nat.le_zero.1 (silent n)]; rfl
  have fair (c : F2) : 1 / 2 - 1 / (n ^ 1 : ℕ) ≤ (P n).secretA.pr fun a => ¬(P n).keyA a [] = c := by
    have test := Indist.accept secret (D := Prod.snd) IsProj.id.snd.hasCirc c
    have real : ((P n).session.pr fun p => p.2 = c) = (P n).secretA.pr fun a => (P n).keyA a [] = c := by
      simp only [Protocol.session, empty, Law.pr_bind, Law.pr_map]
      exact Law.ex_congr _ fun _ => Law.ex_const ..
    have ideal : ((((P n).session.map Prod.fst).prod (unif F2)).pr fun p => p.2 = c) = 1 / 2 :=
      (congrArg (Law.pr · (· = c)) (Law.prod_map_snd ..)).trans ((pr_unif_eq c).trans (by simp))
    rw [real, ideal] at test
    rw [Law.pr_not]
    linarith [(abs_le.1 test).2]
  have often : 1 / 2 - 1 / (n ^ 1 : ℕ) ≤ (P n).error := by
    simp only [Protocol.error, empty, Law.pr_eq]
    rw [Law.ex_comm]
    exact Law.const_le_ex _ fun b => (fair _).trans_eq (Law.pr_eq ..)
  have small : (1 / (n ^ 1 : ℕ) : ℝ) ≤ 1 / 5 :=
    one_div_le_one_div_of_le (by norm_num) (by rw [pow_one]; exact_mod_cast large)
  linarith

/-! ## The logic -/

section
open Logic
variable {G X : Type} [Group G] [Finite G] [MulAction G X] {H : ℕ → Subgroup G} {P : Logic.Literal G}

/-- A literal that is true looks true to every circuit. -/
theorem looksTrue_of_isTrue [Bits X] {ν : Law X} (h : ∀ x : X, IsTrue H x P) : LooksTrue H ν S 0 P := by
  obtain ⟨i, z₀, z₁⟩ := P
  refine Indist.of_eq (ν.bind_congr fun x => ?_)
  obtain ⟨k, mem, eq⟩ := h x
  rw [← eq, ← law_comp (law_mul_right (⟨k, mem⟩ : H i))]
  simp [mul_smul]

/-- No derivation leads from a true formula to a literal that a test refutes. -/
theorem not_derives_of_refutes {x : X} {A : Formula G} {lines} {test : X → Bool} (holds : A.Holds (IsTrue H x))
    (refutes : Refutes H test x P) : ¬Derives H A lines (.lit P) := fun derives => by
  obtain ⟨i, z₀, z₁⟩ := P
  obtain ⟨k, mem, eq⟩ := rules_are_sound G X H x A _ lines derives holds
  simpa [← eq, (refutes k mem).1] using (refutes 1 (one_mem _)).2

omit [Finite G] in
/-- `distribute` splits a disjunction into all its members. Stopping at two of them also takes one round. -/
theorem distribute_in_one_round (A B C : Formula G) :
    ∃ lines, rounds lines = 1 ∧ Derives H (A ⋏ (B ⋎ C)) lines ((A ⋏ B) ⋎ (A ⋏ C)) :=
  let T : Formula G := .lit (0, 1, 1)
  ⟨[(0, A ⋏ ((B ⋏ T) ⋎ (C ⋏ T))), (1, (A ⋏ (B ⋏ T)) ⋎ (A ⋏ (C ⋏ T))), (0, (A ⋏ B) ⋎ (A ⋏ C))], rfl,
    .inAnd (.rule .same le_rfl) (.inOr (.rule .reflexive le_rfl) (.rule .reflexive le_rfl)),
    .rule (.distribute rfl) le_rfl,
    .inOr (.inAnd (.rule .same le_rfl) (.rule .drop le_rfl)) (.inAnd (.rule .same le_rfl) (.rule .drop le_rfl)), rfl⟩

end
end KeysThatCompose.Sanity
