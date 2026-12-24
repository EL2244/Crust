import RandomWiring.Depth
import RandomWiring.FiniteTest.Extendable
import RandomWiring.Sanity.ChosenPlaintexts
import Shared.Probability.Basic

/-!
# The conditions of the theorems can fail, and they can hold

A linear S-box violates (Quartets), (Zero-sum) and (17.1). There is a natural property against depth 0 and none against
depth `2 μ`. A family of functions can hide its key from circuits of exponential size. And the conclusion excludes a
scheme that shows its message or never decrypts.
-/

namespace RandomWiring.Sanity
open Complexity Cryptography

/-! ## A linear S-box -/

section
variable {F : Type} [Words F] {a : ℕ} {M : Matrix (Fin a) (Fin a) F} (L : F ≃+ F)

/-- If four codewords have the sum zero at all ports but one, then also at that one. -/
theorem sum_eq_zero_of_node (mds : IsMDS M) {p : Port a} {σ : Fin 4 → F}
    (node : NodeExtends M p σ fun _ τ => ∑ i, τ i = 0) : ∑ i, σ i = 0 := by
  obtain ⟨z, root, others⟩ := node
  have sum (q) : codeword M (∑ i, z i) q = ∑ i, codeword M (z i) q := by simp only [Fin.sum_univ_four, codeword_add]
  have pos : 0 < a := p.elim Fin.pos Fin.pos
  have zero : ∑ i, z i = 0 := mds.eq_zero_of_vanishes (s := Finset.univ.erase p) (by simp; omega) fun q mem =>
    (sum q).trans (others q (Finset.ne_of_mem_erase mem))
  simpa only [zero, codeword_zero, root] using (sum p).symm

/-- A wire with a linear S-box keeps a nonzero sum of four words nonzero. -/
theorem sum_eq_zero_of_across (κ κ' : F) (q : Port a) {τ : Fin 4 → F}
    (sum : ∑ i, across L.toEquiv κ q (τ i + κ') = 0) : ∑ i, τ i = 0 := by
  have four (x : F) : ∑ i, (τ i + x) = ∑ i, τ i := by
    rw [Finset.sum_add_distrib, Paired.sum_eq_zero (σ := fun _ => x) (.inl ⟨rfl, rfl⟩), add_zero]
  obtain j | i := q
  · have sum : ∑ i, (L.symm (τ i + κ') + κ) = 0 := sum
    rwa [Finset.sum_add_distrib, Paired.sum_eq_zero (σ := fun _ => κ) (.inl ⟨rfl, rfl⟩), add_zero, ← map_sum, four,
      L.symm.map_eq_zero_iff] at sum
  · have sum : ∑ i, L (τ i + κ' + κ) = 0 := sum
    simp only [add_assoc] at sum
    rwa [← map_sum, four, L.map_eq_zero_iff] at sum

theorem sum_eq_zero_of_extends (mds : IsMDS M) {t : ℕ} (T : Tree F a t) {p : Port a} {σ : Fin 4 → F}
    (extend : T.Extends L.toEquiv M Paired p σ) : ∑ i, σ i = 0 := by
  induction T generalizing p σ with
  | node => exact sum_eq_zero_of_node mds (NodeExtends.mono extend fun _ _ _ => Paired.sum_eq_zero)
  | attach key far subtree ih =>
    exact sum_eq_zero_of_node mds (NodeExtends.mono extend fun q τ _ beyond =>
      sum_eq_zero_of_across L (key q) 0 q (by simpa only [add_zero] using ih q beyond))

/-- A linear S-box violates (Quartets): no tree produces the words `0, 0, 0, 1`. -/
theorem not_quartets_of_linear (pos : 0 < a) (mds : IsMDS M) : ¬Quartets L.toEquiv M := by
  rintro ⟨t, quartets⟩
  obtain ⟨T⟩ : Nonempty (Tree F a (t + 1)) := by
    clear quartets
    induction t with
    | zero => exact ⟨.node⟩
    | succ t ih => exact ⟨.attach 0 (fun _ => ⟨0, pos⟩) fun _ => ih.some⟩
  simpa [Fin.sum_univ_four] using sum_eq_zero_of_extends L mds T (quartets T (.inl ⟨0, pos⟩) ![0, 0, 0, 1])

/-- It violates (Zero-sum). -/
theorem not_zeroSum_of_linear (pos : 0 < a) (mds : IsMDS M) : ¬ZeroSum L.toEquiv M := fun zeroSum => by
  simpa [Fin.sum_univ_four] using sum_eq_zero_of_node mds
    ((zeroSum (.inl ⟨0, pos⟩) 1 0 one_ne_zero).mono fun q τ _ => sum_eq_zero_of_across L 0 _ q)

/-- It violates (17.1), since its moves do not depend on the key word. -/
theorem not_movesDiffer_of_linear : ¬MovesDiffer L.toEquiv := fun differ => by
  have same (ζ x : F) : move L.toEquiv ζ 1 x = x + L.symm 1 := by
    show L.symm (L (x + ζ) + 1) + ζ = _
    rw [map_add L.symm, L.symm_apply_apply, add_right_comm, LinearBits.add_add_cancel_right]
  exact differ 0 1 1 zero_ne_one one_ne_zero (funext fun x => (same 0 x).trans (same 1 x).symm)

end

/-! ## Natural properties -/

/-- Three gates notice that half of all functions are not affine on a plane. -/
theorem naturalProperty_depth_zero (μ : ℕ) : NaturalProperty (μ + 2) 0 3 := by
  let u : Str (μ + 2) := Pi.single 0 1
  let v : Str (μ + 2) := Pi.single 1 1
  let test : (Str (μ + 2) → F2) →+ F2 := .mk' (fun f => f 0 + f u + (f v + f (u + v))) fun f g => by
    simp only [Pi.add_apply]
    ring
  have onto : Function.Surjective test := fun b => ⟨Pi.single 0 b, by
    have ne {w : Str (μ + 2)} (i) (one : w i = 1) : w ≠ 0 := fun zero => by simp [zero] at one
    simp [test, ne (w := u) 0 (by simp [u]), ne (w := v) 1 (by simp [v]), ne (w := u + v) 0 (by simp [u, v])]⟩
  refine ⟨test, (((IsProj.apply 0).op (· + ·) (.apply u)).op (· + ·) ((IsProj.apply v).op (· + ·) (.apply (u + v)))),
    ?_, fun f shallow => ?_⟩
  · rw [pr_unif_comp (law_of_surjective test onto) (· = 1), pr_unif_eq, ZMod.card]
    norm_num
  · have cancel : ∀ b c : F2, 0 + b + (c + (b + c)) = 0 ∧ b + b + (b + b) = 0 := by decide
    obtain ⟨i, rfl⟩ | ⟨c, rfl⟩ := shallow.mem_inputs
    · exact (cancel (u i.1) (v i.1)).1
    · exact (cancel c c).2

/-- No test rejects all functions of depth `2 μ` and accepts half of all functions, since these are all functions. -/
theorem not_naturalProperty_of_deep (μ Z : ℕ) : ¬NaturalProperty μ (2 * μ) Z := by
  rintro ⟨test, -, accepts, rejects⟩
  have all (f : Str μ → F2) : HasDepth (2 * μ) f := by
    simpa using HasDepth.of_bits (e := 0) f (f := fun x : Str μ => x) fun i => .bit i
  rw [Law.pr_eq_zero _ fun f one => zero_ne_one ((rejects f (all f)).symm.trans one)] at accepts
  norm_num at accepts

/-! ## Hiding a key -/

/-- A circuit can neither read the whole codebook nor have the key built in: the functions that show the key only at the
plaintext that is equal to it hide it from circuits of size `Z`, as long as `4 Z + 2 n + 2 ≤ 2 ^ n`. -/
theorem hidesKey_point_function {P : Type} [Bits P] (publicData : Law P) {n Z : ℕ} (small : 4 * Z + 2 * n + 2 ≤ 2 ^ n) :
    HidesKey (fun (_ : P) (k x : Str n) => if x = k then 1 else 0) publicData (unif _) Z := by
  intro attack size
  rw [Law.pr_prod]
  refine Law.ex_le_const _ fun A => ?_
  obtain ⟨plaintexts, few, reads⟩ := few_chosen_plaintexts (size.comp_proj ((IsProj.const A).prodMk IsProj.id))
  have found (k : Str n) (finds : attack (A, fun x => if x = k then 1 else 0) = k) :
      k ∈ insert (attack (A, 0)) plaintexts := by
    refine Finset.mem_insert.2 (or_iff_not_imp_right.2 fun unread => finds.symm.trans (funext fun i => ?_))
    exact reads ⟨i, ()⟩ fun x mem => ite_eq_right (ne_of_mem_of_not_mem mem unread)
  refine (Law.pr_mono _ found).trans ?_
  have count : 2 * (insert (attack (A, 0)) plaintexts).card ≤ 2 ^ n := by
    have := Finset.card_insert_le (attack (A, 0)) plaintexts
    simp only [len_fun, Fintype.card_fin, len_F2, mul_one] at few
    omega
  rw [pr_unif_mem, Fintype.card_fun, ZMod.card, Fintype.card_fin, div_le_div_iff₀ (by positivity) two_pos, one_mul,
    mul_comm]
  exact_mod_cast count

/-! ## The conclusion -/

/-- A scheme whose ciphertext shows the message is not secure. -/
theorem not_secure_of_plain (E : BitEncryption) {t Z : ℕ} (one_lt : 1 < Z) (i : Fin (E.ciphertextLength t))
    (plain : ∀ pk m, ∀ c ∈ ((E.scheme t).enc pk m).support, c i = m) : ¬E.Secure t Z := fun secure => by
  have advantage := secure 0 (fun _ _ => (id, 0)) (fun _ p => p.2 i)
    ⟨0, Z.zero_le, _, .start, fun _ => ⟨_, const_mem_inputs _, rfl⟩⟩
    ⟨0, Z.zero_le, _, .start, fun _ => ⟨_, ((IsProj.apply i).comp IsProj.id.snd) (), rfl⟩⟩
  have output (b) : ∀ b' ∈ ((E.scheme t).ccaGame (fun _ _ => (id, (0 : Str 0))) (fun _ p => p.2 i) b).support,
      b' = b := by
    simp only [Encryption.ccaGame, Law.mem_support_bind, Law.mem_support_map]
    rintro _ ⟨k, -, c, mem, rfl⟩
    exact plain _ _ c mem
  rw [Law.pr_eq_zero_iff.2 fun b mem one => zero_ne_one ((output 0 b mem).symm.trans one),
    Law.pr_eq_one_iff.2 (output 1), zero_sub, abs_neg, abs_one, le_div_iff₀ (by positivity), one_mul] at advantage
  exact one_lt.not_ge (by exact_mod_cast advantage)

/-- A scheme that rejects every ciphertext is not correct. -/
theorem not_correct_of_rejecting (E : BitEncryption) {t Z : ℕ} (one_lt : 1 < Z)
    (rejects : ∀ sk c, (E.scheme t).dec sk c = none) : ¬E.Correct t Z := fun correct => by
  have errs (k) : ∃ m, (E.scheme t).error k m ≠ 0 :=
    ⟨0, by rw [Encryption.error, Law.pr_eq_one _ fun c => by simp [rejects]]; exact one_ne_zero⟩
  rw [BitEncryption.Correct, Encryption.CorrectForMostKeys, Law.pr_eq_one _ errs, le_div_iff₀ (by positivity),
    one_mul] at correct
  exact one_lt.not_ge (by exact_mod_cast correct)

end RandomWiring.Sanity
