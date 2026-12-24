import DecodingToLWE.SmallErrors.Collisions
import DecodingToLWE.Tools.Conditioning

/-! # Binary errors of a fixed weight (Step 3 of Proposition 11.1)

A shuffle of the equations destroys the pattern of the errors. With noticeable probability they are 0 or 1 and have their most
likely weight, and then the shuffle has made them uniform among such vectors. Conditioning on that event keeps the problem hard
(Lemma 7.4), because a distinguisher would find the secret, and the equations without errors can check it. -/

noncomputable section
namespace DecodingToLWE.Lines
open Classical
local prefix:max "#" => Fintype.card

section
variable {Q : ℕ} [NeZero Q] {M l I V : Type} [Fintype M] [Fintype l] [Fintype I] [Fintype V] [Nonempty V]

/-- Since the matrix is uniform, shuffling the equations shuffles only the errors. -/
theorem shuffle_equations [Subroutines] {L L' : ℕ} {ξ : Law (M → ℤ)} (h : ProgramHard (regularEquations I V l (modulo Q ξ)).adv L)
    (pos : 0 < L') (size : L' + (#I * #V + 1) * (#M + #l + 1) ≤ L) :
    ProgramHard (regularEquations I V l (ξ >>= arranged Q)).adv L' := by
  have target (π : Equiv.Perm M) : Function.Injective fun v : M ⊕ l → ZMod Q => v ∘ Sum.map π id :=
    (π.surjective.sumMap Function.surjective_id).injective_comp_right
  have columns (π : Equiv.Perm M) : Function.Injective fun (a : I × V → M ⊕ l → ZMod Q) j => a j ∘ Sum.map π id :=
    (target π).comp_left
  refine h.of_advice (c := (#I * #V + 1) * (#M + #l + 1)) (unif (Equiv.Perm M))
    (fun π x => (fun j => x.1 j ∘ Sum.map π id, x.2 ∘ Sum.map π id)) (fun π => by wire; cost) (fun F => ?real) (fun F => ?uniform)
    pos size
  case real =>
    simp only [ex_regularEquations, modulo, arranged, ex_bind, ex_map]
    refine (ex_comm _ _ _).trans (ex_congr fun e => ex_congr fun π => ex_congr fun x => ?_)
    refine (ex_congr fun a => congrArg (fun v => F (_, v)) ?_).trans (ex_unif_bijective
      (Finite.injective_iff_bijective.1 (columns π)) fun a => F (a, ∑ j, x j • a j + Sum.elim (fun i => (e (π i) : ZMod Q)) 0))
    funext i; cases i <;> simp [Finset.sum_apply]
  case uniform =>
    exact (ex_congr fun π => ex_unif_bijective (Finite.injective_iff_bijective.1 ((columns π).prodMap (target π))) F).trans
      (ex_const _ _)

/-- Whenever the shuffled errors consist of `t` ones, they are uniform among such vectors. -/
theorem dense_in_shuffled (ξ : Law (M → ℤ)) (t : ℕ) (x) :
    ξ.pr (HasOnes t) * (regularEquations I V l (modulo Q (ones M t))).real.mass x ≤
      (regularEquations I V l (ξ >>= arranged Q)).real.mass x := by
  simp only [← pr_eq, Law.pr]
  rw [ex_regularEquations, ex_regularEquations, ex_bind, ← ex_mul_const]
  refine ex_mono fun e => ?_
  by_cases binary : HasOnes t e
  · rw [ite_eq_left binary, one_mul, binary.arranged_eq]
  · rw [ite_eq_right binary, zero_mul]
    exact ex_nonneg fun _ => ex_nonneg fun _ => ex_nonneg fun _ => by positivity

/-- If one of a few events usually happens, then the most likely one has a noticeable probability. -/
theorem exists_likely {α : Type} {ξ : Law α} {E : ℕ → α → Prop} {T N : ℕ} (h : 1 / 2 ≤ ξ.pr fun e => ∃ t ≤ T, E t e)
    (few : 2 * (T + 1) ≤ N) : ∃ t ≤ T, (N : ℝ)⁻¹ ≤ ξ.pr (E t) := by
  obtain ⟨t, mem, most⟩ := (Finset.range (T + 1)).exists_max_image (fun t => ξ.pr (E t)) ⟨0, by simp⟩
  have union := ξ.pr_exists_mem_le_card_mul _ most
  simp only [Finset.mem_range, Nat.lt_succ_iff, Finset.card_range] at mem union
  refine ⟨t, mem, (inv_le_inv_nat (by omega) few).trans ?_⟩
  rw [← one_div, div_le_iff₀ (by positivity), Nat.cast_mul, Nat.cast_ofNat]
  linarith

end

theorem Sizes.exists_weight (s : Sizes) : ∃ t ≤ s.maxOnes, (#s.Equation : ℝ)⁻¹ ≤ s.summedErrors.pr (HasOnes t) :=
  exists_likely (usually_binary s) (by linarith [s.maxOnes_le_k, s.k_pos, s.room 0])

/-- The number of errors, the paper's t. -/
def Sizes.weight (s : Sizes) : ℕ := s.exists_weight.choose

theorem Sizes.weight_le (s : Sizes) : s.weight ≤ s.maxOnes := s.exists_weight.choose_spec.1

/-- Equations with a uniform matrix, of which a uniform set of a fixed size is off by 1. -/
abbrev withBinaryErrors (s : Sizes) := s.withErrors (modulo s.Q (ones s.Equation s.weight))

/-- There are far fewer secrets than values of the equations without errors. -/
theorem Sizes.few_secrets (s : Sizes) {K : ℕ} (length : s.listLength ≤ K) (small : K ≤ 2 ^ s.z) :
    s.listLength ^ s.z * K ≤ 2 ^ s.k := by
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left (length.trans small) _) small).trans ?_
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right two_pos (by linarith [s.pow_le_k, s.absorb 2 2 29, s.two_z_le_k])

/-- **Step 3.** Shuffle the equations, and condition on the most likely weight. -/
theorem fix_weight [Subroutines] (h : IsHard withUniformMatrix) : IsHard withBinaryErrors :=
  have shuffled : IsHard fun s => s.withErrors (s.summedErrors >>= arranged s.Q) :=
    Asymptotically.step h 10 fun s K below hard => by cases below; exact shuffle_equations hard (by omega) (by poly)
  (Asymptotically.and shuffled below_exponential).step 50 fun s K below ⟨hard, small⟩ => by
    have likely := (inv_le_inv_nat s.equations_pos below.equations).trans s.exists_weight.choose_spec.2
    refine ProgramHard.of_dense hard (fun x => ?dense) ⟨Sum.inr, Sum.inr_injective⟩ ?regular s.power s.J_pos below.Q ?rows
      (by simpa only [Fintype.card_fin] using below.secret)
      (by simpa only [Fintype.card_fin] using s.few_secrets (below.listLength.trans (Nat.le_self_pow (by decide) K)) small)
    case dense => exact (mul_le_mul_of_nonneg_right likely (Law.mass_nonneg _ _)).trans (dense_in_shuffled _ s.weight x)
    case regular =>
      exact Always.bind (P := fun x => ∃ b, regularVector b = x) (Always.map fun b _ => ⟨b, rfl⟩) fun x regular =>
        (always_true _).bind fun e _ => Always.pure ⟨regular, fun _ => rfl⟩
    case rows => rw [Fintype.card_sum, Fintype.card_fin]; exact below.rows

end DecodingToLWE.Lines
