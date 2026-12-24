import DecodingToLWE.SmallErrors.ErrorTail
import DecodingToLWE.Tools.RandomSums

/-! # Many samples (Step 4 of Proposition 11.1)

A new sample is the sum of a few random old ones. Its row is a sparse subset sum of the old rows. This looks uniform even to
someone who knows the errors, because most summands have none. So the sums pass for independent samples with the old secret. If
the old samples were uniform, the sums look uniform for the same reason. -/

noncomputable section
namespace DecodingToLWE.Lines
open Classical Matrix Sum
local prefix:max "#" => Fintype.card

section
variable {M N l m : Type} [Fintype M] [Fintype N] [Fintype l] [Fintype m] {Q : ℕ} [NeZero Q]
  (σ : Law (N → ZMod Q)) (ζ φ : Law (M → ZMod Q)) (τ : Law (l → ZMod Q)) (β : Law (ZMod Q))

/-- Equations with a secret from `σ`, with errors from `ζ` on the rows `M` and from `τ` on the rows `l`. Both the real and
the uniform case have this form, so we can treat them together. -/
def system : Law ((N → M ⊕ l → ZMod Q) × (M ⊕ l → ZMod Q)) := do
  let h ← unif (N → M ⊕ l → ZMod Q)
  let x ← σ
  let e ← ζ
  let t ← τ
  pure (h, (fun o => ∑ j, x j * h j o) + Sum.elim e t)

theorem system_unif : system σ (unif (M → ZMod Q)) (unif (l → ZMod Q)) = unif _ := ext_ex fun F => by
  simp only [system, ex_bind, ex_pure, ex_unif_pair]
  refine ex_congr fun h => (ex_congr fun x => ?_).trans (ex_const _ _)
  exact (ex_unif_elim fun v => F (h, _ + v)).symm.trans (ex_add_unif _ fun v => F (h, v))

theorem regularEquations_eq (I V : Type) [Fintype I] [Fintype V] [Nonempty V] :
    regularEquations I V l ζ = ⟨system (modulo Q (oneFromEach I V)) ζ (pure 0), unif _⟩ := by
  refine Decision.ext (ext_ex fun F => ?_) rfl
  simp only [regularEquations, noisyKnapsack, vsUniform, planted, system, modulo, ex_bind, ex_map, ex_pure, ← sum_smul_apply]

variable (m) in
/-- **The reduction.** Each new equation combines the old ones with coefficients from `φ`. The rows `l` are kept. -/
def combine (x : (N → M ⊕ l → ZMod Q) × (M ⊕ l → ZMod Q)) : Law ((N → m ⊕ l → ZMod Q) × (m ⊕ l → ZMod Q)) := do
  let f ← iid φ m
  pure (fun j => Sum.elim (fun i => ∑ k, f i k * x.1 j (inl k)) (x.1 j ∘ inr),
    Sum.elim (fun i => ∑ k, f i k * x.2 (inl k)) (x.2 ∘ inr))

/-- Completes a list of rows and their errors to a system, by drawing the secret and the rows `l`. -/
def complete (v : m → (N → ZMod Q) × ZMod Q) : Law ((N → m ⊕ l → ZMod Q) × (m ⊕ l → ZMod Q)) := do
  let u ← unif (N → l → ZMod Q)
  let x ← σ
  let t ← τ
  let h ← pure fun j => Sum.elim (fun i => (v i).1 j) (u j)
  pure (h, (fun o => ∑ j, x j * h j o) + Sum.elim (fun i => (v i).2) t)

theorem ex_unif_rows (F : (N → M ⊕ l → ZMod Q) → ℝ) : (unif _).ex F =
    (unif (M → N → ZMod Q)).ex fun a => (unif (N → l → ZMod Q)).ex fun u => F fun j => Sum.elim (fun i => a i j) (u j) := by
  rw [← ex_unif_pair fun p : (M → N → ZMod Q) × (N → l → ZMod Q) => F fun j => Sum.elim (fun i => p.1 i j) (p.2 j)]
  exact (ex_unif_equiv ⟨fun (p : (M → N → ZMod Q) × (N → l → ZMod Q)) j => Sum.elim (fun i => p.1 i j) (p.2 j),
    fun h => (fun i j => h j (inl i), fun j i => h j (inr i)), fun _ => rfl, fun h => by ext j o; cases o <;> rfl⟩ F).symm

/-- By linearity, we may combine the rows and errors first and choose the secret afterwards. -/
theorem complete_combined : ((manySums N m ζ φ β).real >>= fun p => complete σ τ p.2) = system σ ζ τ >>= combine m φ := by
  refine ext_ex fun F => ?_
  simp only [manySums, joint, oldEquations, complete, system, combine, ex_bind, ex_pure, ex_combinations]
  rw [ex_unif_rows]
  refine ex_congr fun a => ?_
  refine (ex_congr fun e => ex_comm _ _ _).trans ((ex_comm _ _ _).trans (ex_congr fun u => ?_))
  refine (ex_congr fun e => ex_comm _ _ _).trans ((ex_comm _ _ _).trans (ex_congr fun x => ?_))
  refine ex_congr fun e => (ex_comm _ _ _).trans (ex_congr fun t => ex_congr fun f =>
    congrArg F (Prod.ext rfl (funext fun o => ?_)))
  rcases o with i | i
  · simp only [Pi.add_apply, Sum.elim_inl, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]; simp only [mul_left_comm]
  · rfl

/-- Fresh rows and errors give a system with independent errors. -/
theorem complete_fresh : ((manySums N m ζ φ β).random >>= fun p => complete σ τ p.2) = system σ (iid β m) τ := ext_ex fun F => by
  simp only [manySums, joint, oldEquations, complete, system, ex_bind, ex_pure, ex_newEquations, ex_const]
  rw [ex_unif_rows]
  exact ex_congr fun a => (ex_comm _ _ _).trans (ex_congr fun u => ex_comm _ _ _)

/-- So if the combined rows and errors look fresh, then the combined equations look like such a system. -/
theorem complete_tight {B : Prims} [Arith B (ZMod Q)] : Tight B (manySums N m ζ φ β).adv
    (Decision.mk (system σ ζ τ >>= combine m φ) (system σ (iid β m) τ)).adv (12 * (#m + #l + 1) * (#N + 1)) :=
  Reduces.of_maps (f := fun p => complete σ τ p.2) (by unfold complete; wire; cost) (complete_combined ..) (complete_fresh ..)

theorem combine_prog {B : Prims} [Arith B (ZMod Q)] :
    Prog B (combine (N := N) (l := l) m φ) (10 * (#m + 1) * (#M + #l + 1) * (#N + 1)) := by
  unfold combine; wire; cost

variable {ζ φ β} in
/-- **A few equations give many.** Independent samples look like combinations of real equations, which look like combinations of
uniform equations, which look uniform. -/
theorem many_samples [Subroutines] {I V : Type} [Fintype I] [Fintype V] [Nonempty V] {K : ℕ}
    (old : ProgramHard (regularEquations I V l ζ).adv (K ^ 30)) (sparse : ProgramHard (manySums (I × V) m ζ φ β).adv (K ^ 30))
    (uniform : ProgramHard (manySums (I × V) m (unif _) φ (unif _)).adv (K ^ 30))
    (two : 2 ≤ K) (hQ : Q ≤ K) (hM : #M ≤ K) (hm : #m ≤ K) (hl : #l ≤ K) (hI : #I ≤ K) (hV : #V ≤ K) :
    ProgramHard (regularEquations I V l (iid β m)).adv K := by
  have := Gates.arith (L := K ^ 30) Q (by poly) (by poly)
  rw [regularEquations_eq] at old ⊢
  generalize modulo Q (oneFromEach I V) = σ at old ⊢
  have first := sparse.tight (L' := K ^ 3) (complete_tight σ ζ φ (pure (0 : l → ZMod Q)) β) (by positivity) (by poly)
  have second := old.tight (L' := K ^ 3) (Reduces.of_laws (combine m φ) (combine_prog φ) rfl rfl) (by positivity) (by poly)
  have third := uniform.tight (L' := K ^ 2) (complete_tight σ _ φ (unif (l → ZMod Q)) _) (by positivity) (by poly)
  rw [iid, pi_unif, system_unif, system_unif] at third
  exact (first.symm.trans second (by positivity) (by poly)).trans third (by omega) (by poly)

end

/-- LWE with our regular secret, and `m` samples with independent small errors. -/
abbrev withManySamples (s : Sizes) (m : ℕ) := s.withErrors (iid (s.errors.map Nat.cast) (Fin m))

/-- **Step 4.** Sparse subset sum is used a second time, now with more rows than the secret has entries. -/
theorem more_samples [Subroutines] (h : IsHard withBinaryErrors) (sums : SubsetSumIsHard) :
    Asymptotically fun s K => ∀ m ≤ K, ProgramHard (withManySamples s m).adv K := by
  refine ((Asymptotically.and h sums).and below_exponential).step 80 fun s K below ⟨⟨old, sums⟩, small⟩ m hm => ?_
  have fin {n : ℕ} (le : n ≤ K) : #(Fin n) ≤ K := (Fintype.card_fin n).trans_le le
  have large : s.z ≤ s.k * s.z ^ 2 := s.z_le_k.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos s.z_pos))
  have : NeZero (4 * s.k * s.z ^ 3) := ⟨(Nat.mul_pos (Nat.mul_pos (by decide) s.k_pos) (Nat.pow_pos s.z_pos)).ne'⟩
  have lists := sums (Fin (4 * s.k * s.z ^ 2)) (Fin (4 * s.k * s.z ^ 3)) (by rw [Fintype.card_fin]; linarith [s.z_pos])
    (by simp only [Fintype.card_fin]; linarith) (by rw [Fintype.card_fin]; linarith [s.room 3, s.equations_pos])
  have weight : Always (oneFromEach (Fin s.z) (Fin (4 * s.k * s.z ^ 3))) (HasOnes s.z) :=
    Always.map fun b _ => by simpa only [Fintype.card_fin] using hasOnes_regularVector b
  have rows : #(Fin s.z × Fin s.listLength) < #(Fin (4 * s.k * s.z ^ 2)) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; rw [Sizes.listLength]; linarith [s.z_pos]
  have secret : #(Fin s.z × Fin s.listLength) ≤ K := by simpa only [Fintype.card_prod, Fintype.card_fin] using below.secret
  -- The lists fit among the equations that have no error.
  have room : #(Fin s.z × Fin (4 * s.k * s.z ^ 3)) + hammingNorm s.errorVector + s.z ≤ #s.Equation := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, s.hasOnes_errorVector.2]
    linarith [s.room 4, s.room 0, s.weight_le, s.maxOnes_le_k, s.z_le_k, s.equations_pos]
  -- Except with negligible probability, half of the summands have no error.
  have tail : s.errors.pr (s.z + 1 ≤ ·) ≤ ((K ^ 80 : ℕ) : ℝ)⁻¹ := by
    refine (s.errors_tail _).trans ?_
    rw [inv_pow, ← Nat.cast_pow, ← Nat.cast_pow]
    exact inv_le_inv_nat (Nat.pow_pos (two_pos.trans_le below.two)) <| small.trans <|
      (Nat.pow_le_pow_right two_pos s.z.le_succ).trans (Nat.pow_le_pow_left (by linarith [s.absorb 2 0 17]) _)
  rw [withManySamples, s.errors_eq_dotProduct]
  refine many_samples (ζ := arranged s.Q s.errorVector) ?_
    (manySums_sparse (a := 30) lists weight rows below.two below.Q secret below.equations (fin hm) _ room tail)
    (manySums_uniform (a := 30) lists weight rows below.two below.Q secret below.equations (fin hm) (by omega))
    below.two below.Q below.equations (fin hm) (fin below.k) (fin below.z) (fin below.listLength)
  have two := below.two
  rw [s.hasOnes_errorVector.arranged_eq]
  exact ProgramHard.mono old (by positivity) (by poly)

end DecodingToLWE.Lines
