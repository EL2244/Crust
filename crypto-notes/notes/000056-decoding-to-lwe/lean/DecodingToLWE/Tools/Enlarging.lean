import DecodingToLWE.Preliminaries.Reductions.Hardness
import DecodingToLWE.Tools.MakeRegular

/-! # Enlarging an instance (Lemma 7.1 (a))

Sparse subset sum stays hard if rows are deleted, lists are added or lists are made longer. This is a case of Lemma 7.2.
Likewise, noisy equations stay hard with fewer equations, more unknowns or more noise. -/

noncomputable section
namespace DecodingToLWE
open Classical Matrix
local prefix:max "#" => Fintype.card
variable {B : Prims} {L L' c : ℕ}

/-! ## Subset sums -/

section
variable {G H N N' I J I' J' : Type} [AddCommGroup G] [Finite G] [Layout G] [AddCommGroup H] [Finite H] [Layout H]
  [Fintype N] [Fintype N'] [Fintype I] [Fintype J] [Nonempty J] [Fintype I'] [Fintype J'] [Nonempty J']

/-- The columns may be renamed by `e` and passed through a surjective homomorphism `π`. -/
theorem knapsack_relabel (π : G →+ H) (onto : Function.Surjective π) (hπ : Fn B (fun x => π x) c) (e : N' ≃ N)
    (D : Law (N → ℤ)) : Tight B (knapsack G D).adv (knapsack H ((· ∘ e) <$> D)).adv (#N' * (c + 1) + c) := by
  have columns := ex_unif_onto (fun (a : N → G) j => π (a (e j))) (fun _ _ => funext fun _ => map_add π _ _)
    (onto.comp_left.comp e.injective.surjective_comp_right)
  refine .of_maps (f := fun x => pure (fun j => π (x.1 (e j)), π x.2))
    ((Fn.pair (Fn.array fun j => hπ.call (Fn.get (i := e j) Fn.id.fst)) (hπ.call Fn.id.snd)).le (by simp))
    (ext_ex fun F => ?_) (ext_ex fun F => ?_)
  · simp only [knapsack, vsUniform, ex_bind, ex_pure, ex_map]
    rw [← columns]
    refine ex_congr fun a => ex_congr fun v => ?_
    rw [map_sum, ← Equiv.sum_comp e]; simp only [map_zsmul, Function.comp]
  · simp only [knapsack, vsUniform, ex_bind, ex_pure, ex_unif_pair]
    rw [← columns]
    exact ex_congr fun a => ex_unif_onto π (map_add π) onto fun y => F (_, y)

/-- Only the number and the length of the lists matter. -/
theorem subsetSum_relabel (e : I' ≃ I) (f : J' ≃ J) : Tight B (subsetSumIn G I J).adv (subsetSumIn G I' J').adv (#I' * #J') := by
  have solution : (· ∘ e.prodCongr f) <$> oneFromEach I J = oneFromEach I' J' := ext_ex fun F => by
    simp only [oneFromEach, ex_map]
    rw [← ex_unif_equiv (e.arrowCongr f)]
    refine ex_congr fun b => congrArg F (funext fun p => ?_)
    show (if f p.2 = f (b (e.symm (e p.1))) then (1 : ℤ) else 0) = _
    simp [regularVector]
  have relabel := knapsack_relabel (B := B) (AddMonoidHom.id G) Function.surjective_id Fn.id (e.prodCongr f) (oneFromEach I J)
  rw [solution] at relabel
  exact relabel.cost (by simp)

/-- A regular vector has at most one 1 in each list. -/
theorem regularVector_unique {I J : Type} (b : I → J) {j k : I × J} (hj : regularVector b j = 1) (hk : regularVector b k = 1)
    (same : j.1 = k.1) : j = k := by
  have hj : j.2 = b j.1 := by simpa [regularVector] using hj
  have hk : k.2 = b k.1 := by simpa [regularVector] using hk
  exact Prod.ext same (by rw [hj, hk, same])

/-- Sparse subset sum reduces to the same problem in a quotient group, with more and longer lists. -/
theorem subsetSum_enlarge [AddCommGroup J'] (π : G →+ H) (onto : Function.Surjective π) (hπ : Fn B (fun x => π x) c)
    (hH : Adds H B c) (hJ : Adds J' B c) (more : #I ≤ #I') (longer : #J ≤ #J') :
    Tight B (subsetSumIn G I J).adv (subsetSumIn H I' J').adv (20 * (#I' + 1) * (#J' + 1) ^ 2 * (c + 1)) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le more
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le longer
  refine make_regular B G H _ I' J' π (Prod.map f g) _ c onto (f.injective.prodMap g.injective) hπ hH hJ
    (Always.map fun b _ => ⟨fun j => by unfold regularVector; split <;> simp,
      fun j k hj hk same => regularVector_unique b hj hk (f.injective same)⟩) fun i => ?_
  -- The solution uses every old list, and a new list is entirely free.
  by_cases old : ∃ k, f k = i
  · obtain ⟨k, hk⟩ := old
    exact .inr (Always.map fun b _ => ⟨(k, b k), by simp [regularVector], hk⟩)
  · exact .inl ⟨0, fun ⟨j, e⟩ => old ⟨j.1, congrArg Prod.fst e⟩⟩

/-- The homomorphism that keeps only the rows `f`. -/
abbrev keepRows {r r' : Type} (q : ℕ) (f : r' → r) : (r → ZMod q) →+ (r' → ZMod q) := (LinearMap.funLeft ℤ _ f).toAddMonoidHom

/-- **Lemma 7.1 (a).** Sparse subset sum stays hard with fewer rows, more lists and longer lists. -/
theorem ProgramHard.subsetSum_mono [Subroutines] {q : ℕ} [NeZero q] {r r' : Type} [Fintype r] [Fintype r']
    (h : ProgramHard (subsetSumIn (r → ZMod q) I J).adv L) (fewer : #r' ≤ #r) (more : #I ≤ #I') (longer : #J ≤ #J') (pos : 0 < L')
    (big : L' + q ^ 2 + 41 * (#I' + 1) * (#J' + 1) ^ 2 * (#r' + 1) ≤ L) :
    ProgramHard (subsetSumIn (r' → ZMod q) I' J').adv L' := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le fewer
  have : NeZero #J' := ⟨Fintype.card_ne_zero⟩
  have enlarge := subsetSum_enlarge (B := gates L) (J' := ZMod #J') (J := J) (c := 2 * #r' + 1) (keepRows q f)
    f.injective.surjective_comp_right ((Fn.reindex (r := f) Fn.id).le (by omega)) (Gates.addsVec _ q (by omega) (by omega))
    (Gates.adds _ (le_trans (by ring_nf; omega) big) (by omega)) more (by rwa [ZMod.card])
  exact h.tight (enlarge.then (subsetSum_relabel (.refl I') (Fintype.equivOfCardEq (ZMod.card _).symm))) pos
    (le_trans (by rw [ZMod.card]; ring_nf; omega) big)

end

/-! ## Fewer equations and more unknowns -/

section
variable {R m n m' n' : Type} [CommRing R] (f : n ↪ n') (g : m' ↪ m)

/-- The vector with the entry `v j` at the position `f j`, and zeros elsewhere. -/
def zeroExtend (v : n → R) : n' → R := Function.extend f v 0

@[simp] theorem zeroExtend_apply (v : n → R) (j : n) : zeroExtend f v (f j) = v j := f.injective.extend_apply ..

theorem zeroExtend_off (v : n → R) {k : n'} (h : ¬ ∃ j, f j = k) : zeroExtend f v k = 0 := Function.extend_apply' _ _ _ h

/-- The rows `g` of the matrix `A`, with further columns from `A'`. -/
def widened (A : Matrix m n R) (A' : Matrix m' n' R) : Matrix m' n' R := of fun i => Function.extend f (A (g i)) (A' i)

theorem widened_apply (A : Matrix m n R) (A' : Matrix m' n' R) (i j) : widened f g A A' i (f j) = A (g i) j :=
  f.injective.extend_apply ..

variable [Fintype n] [Fintype n']

theorem sum_zeroExtend {V : Type} [AddCommMonoid V] (F : n' → R → V) (zero : ∀ k, F k 0 = 0) (v : n → R) :
    ∑ k, F k (zeroExtend f v k) = ∑ j, F (f j) (v j) :=
  (Fintype.sum_of_injective f f.injective _ _ (fun k h => by rw [zeroExtend_off f v h, zero]) (by simp)).symm

theorem mulVec_zeroExtend (A : Matrix m n' R) (v : n → R) : A *ᵥ zeroExtend f v = A.submatrix id f *ᵥ v :=
  funext fun i => sum_zeroExtend f (fun k x => A i k * x) (by simp) v

variable [Finite R] [Fintype m] [Fintype m']

theorem ex_widened (F : Matrix m' n' R → ℝ) :
    ((unif (Matrix m n R)).ex fun A => (unif (Matrix m' n' R)).ex fun A' => F (widened f g A A')) = (unif _).ex F := by
  refine (ex_unif_pair fun p : Matrix m n R × Matrix m' n' R => F (widened f g p.1 p.2)).symm.trans
    (ex_unif_onto _ (fun _ _ => ?_) (fun A => ⟨(of fun i j => Function.extend g (A · (f j)) 0 i, A), ?_⟩) F)
  all_goals ext i k; simp only [widened, Matrix.add_apply, of_apply, Function.extend_def f]; split
  exacts [rfl, rfl, (g.injective.extend_apply ..).trans (congrArg (A i) (Exists.choose_spec (p := (f · = k)) _)), rfl]

/-- Keep the equations `g`, add unknowns that are zero, and then add a uniform vector to the secret. -/
def widen (x : Samples R m n) : Law (Samples R m' n') := do
  let A' ← unif (Matrix m' n' R)
  let s ← unif (n' → R)
  pure (widened f g x.1 A', x.2 ∘ g + widened f g x.1 A' *ᵥ s)

theorem widen_real (σ : Law (n → R)) (ψ : Law R) :
    (noisyEquations (unif _) σ (iid ψ m)).real >>= widen f g = (uniformEquations R m' n' (iid ψ m')).real := ext_ex fun F => by
  have secret (A : Matrix m n R) (s₀ e) (A' : Matrix m' n' R) :
      ((unif (n' → R)).ex fun s => F (widened f g A A', (A *ᵥ s₀ + e) ∘ g + widened f g A A' *ᵥ s)) =
        (unif (n' → R)).ex fun s => F (widened f g A A', widened f g A A' *ᵥ s + e ∘ g) := by
    have old : (widened f g A A').submatrix id f = A.submatrix g id := Matrix.ext (widened_apply f g A A')
    refine Eq.trans (ex_congr fun s => ?_) (ex_add_unif (zeroExtend f s₀) _)
    rw [mulVec_add, mulVec_zeroExtend, old, add_right_comm]; rfl
  simp only [uniformEquations, noisyEquations, widen, ex_bind, ex_pure, secret, ex_const]
  refine Eq.trans (ex_congr fun A => (ex_comm _ _ _).trans (ex_congr fun A' => ?_)) (ex_widened f g _)
  exact (ex_comm _ _ _).trans (ex_congr fun s => ex_pi_comp g.injective (fun _ => ψ) fun e => F (_, widened f g A A' *ᵥ s + e))

theorem widen_prog [Arith B R] : Prog B (widen (R := R) f g) (10 * (#m' + 1) * (#n' + 1)) := by
  have matrix : Fn B (fun p : Matrix m n R × Matrix m' n' R => widened f g p.1 p.2) _ := Fn.matrix (c := 0) fun i k => by
    by_cases h : ∃ j, f j = k
    · exact Fn.congr (Fn.entry (i := g i) (j := h.choose) Fn.id.fst) fun _ => (Function.extend_def ..).trans (dite_eq_left h)
    · exact Fn.congr (Fn.entry (i := i) (j := k) Fn.id.snd) fun _ => Function.extend_apply' _ _ _ h
  unfold widen; wire [matrix]; cost

end

/-- Noisy equations stay hard with fewer equations, more unknowns and a uniform secret. -/
theorem ProgramHard.equations_mono {m n m' n' : Type} [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] [Subroutines] {q : ℕ}
    [NeZero q] {σ : Law (n → ZMod q)} {ψ : Law (ZMod q)} (h : ProgramHard (noisyEquations (unif _) σ (iid ψ m)).adv L)
    (fewer : #m' ≤ #m) (more : #n ≤ #n') (pos : 0 < L') (big : L' + q ^ 2 + 30 * (#m + 1) * (#n' + 1) ≤ L) :
    ProgramHard (uniformEquations (ZMod q) m' n' (iid ψ m')).adv L' := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le more
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le fewer
  have := Gates.arith (L := L) q (by omega) (le_trans (by ring_nf; omega) big)
  have size : 10 * (#m' + 1) * (#n' + 1) ≤ 30 * (#m + 1) * (#n' + 1) := Nat.mul_le_mul_right _ (by omega)
  refine h.tight (.of_maps (widen_prog f g) (widen_real f g σ ψ) ?_) pos (by omega)
  simpa only [uniformEquations, noisy_random_eq, iid, pi_unif] using widen_real f g σ (unif _)

/-! ## More noise -/

theorem ex_eq_two_masses (β : Law (ZMod 2)) (F : ZMod 2 → ℝ) : β.ex F = β.mass 0 * F 0 + β.mass 1 * F 1 :=
  (ex_eq_sum_mass β F).trans (Fin.sum_univ_two _)

theorem ex_bit {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (F : ZMod 2 → ℝ) : (sparseEntry (ZMod 2) p).ex F = (1 - p) * F 0 + p * F 1 := by
  norm_num [ex_eq_two_masses, sparseEntry_mass p0 p1]

/-- Adding a suitable independent bit raises the noise rate from `p` to any `q` ≤ 1/2. -/
theorem more_noise {p q : ℝ} (p0 : 0 ≤ p) (le : p ≤ q) (half : q ≤ 1 / 2) :
    ∃ ν : Law (ZMod 2), (sparseEntry (ZMod 2) p >>= fun x => ν >>= fun y => pure (x + y)) = sparseEntry (ZMod 2) q := by
  obtain ⟨r, r0, r1, rate⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ r * (1 - 2 * p) = q - p := by
    rcases le.eq_or_lt with same | lt
    · exact ⟨0, le_rfl, zero_le_one, by simp [same]⟩
    have bias : 0 < 1 - 2 * p := by linarith
    exact ⟨_, div_nonneg (by linarith) bias.le, (div_le_one bias).2 (by linarith), div_mul_cancel₀ (q - p) bias.ne'⟩
  refine ⟨sparseEntry _ r, ext_ex fun F => ?_⟩
  simp only [ex_bind, ex_pure, ex_bit p0 (by linarith), ex_bit r0 r1, ex_bit (p0.trans le) (by linarith), add_zero,
    zero_add, CharTwo.add_self_eq_zero]
  linear_combination (F 1 - F 0) * rate

/-- Noisy equations modulo 2 stay hard with more noise. -/
theorem ProgramHard.noisier {m n : Type} [Fintype m] [Fintype n] [Subroutines] {𝒜 : Law (Matrix m n (ZMod 2))}
    {σ : Law (n → ZMod 2)} {p q : ℝ} (h : ProgramHard (noisyEquations 𝒜 σ (iid (sparseEntry _ p) m)).adv L)
    (p0 : 0 ≤ p) (le : p ≤ q) (half : q ≤ 1 / 2) (pos : 0 < L') (big : L' + 4 * (#m + 1) ≤ L) :
    ProgramHard (noisyEquations 𝒜 σ (iid (sparseEntry _ q) m)).adv L' := by
  obtain ⟨ν, sum⟩ := more_noise p0 le half
  have := Gates.bits (L := L) (by omega)
  refine h.tight (c := 3 * #m) (.of_maps (f := fun x => iid ν m >>= fun v => pure (x.1, x.2 + v)) (by wire; cost)
    (ext_ex fun F => ?_) (ext_ex fun F => ?_)) pos (by omega)
  · simp only [← sum, iid, pi_bind, pi_pure, noisyEquations, ex_bind, ex_pure, add_assoc]; rfl
  · simp only [noisyEquations, ex_bind, ex_pure]
    exact ex_congr fun A => by simp only [ex_comm _ (iid ν m), ex_unif_add _ fun b => F (A, b), ex_const]

end DecodingToLWE
