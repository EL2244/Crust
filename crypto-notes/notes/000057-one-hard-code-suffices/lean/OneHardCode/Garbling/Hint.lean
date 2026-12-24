import OneHardCode.Ring.Programs
import OneHardCode.Ring.Exponents
import OneHardCode.Rules.Conditioning
import OneHardCode.Ring.Experiments
import Shared.Algebra.Counting.RandomMatrix
import Shared.Probability.Triangular

/-!
# Encrypting labels that the key itself selects

MinRank stays hard when noise is added until just one vector `(a, 1)` annihilates it. A column of the instance is then nothing
but a uniform quadratic form in `a` and the secret, with its value. The form has a uniform linear part, and that part absorbs any
affine function of the key. This cipher takes the place of the paper's condition (Hint-PRG).
-/

noncomputable section
namespace OneHardCode.Planting
open Complexity Cryptography Fintype Matrix

/-- Each bit of the key selects one of two labels of `k` bits. The selected labels are hidden when they are added to a key stream,
which a program of size `2 ^ c` computes from the key and public coins. -/
def HidesSelectedLabels (K : Type) (k c : ℕ) (ε : ℝ) : Prop :=
  ∃ (H : Type) (_ : AddCommGroup H) (stream : H → (K → F2) → Str k) (keys : Law (K → F2)) (coins : Law (K → H))
    (dummy : Law (K → H × Str k)), (∀ i, Bit (fun x : H × (K → F2) => stream x.1 x.2 i) (2 ^ c) (2 ^ c)) ∧
    ∀ labels : K × F2 → Str k, (keys.bind fun x => coins.map fun h i => (h i, stream (h i) x + labels (i, x i))) ∼[ε] dummy

variable {n r b : Type} [Fintype n] [Fintype r] [Fintype b] {k c N : ℕ} {ε : ℝ}

/-- One column of a MinRank instance: that column of all public matrices, and of the noisy codeword. The pair `ω` is common to all
columns. It holds the left factor of the noise, which has one more row than columns, and the secret. -/
def column (ω : (Option n → n → F2) × (n → F2)) : Law ((Option n → n → F2) × (Option n → F2)) :=
  law fun c : (Option n → n → F2) × (n → F2) => (c.1, fun i => c.1 i ⬝ᵥ ω.2 + ω.1 i ⬝ᵥ c.2)

/-- Double the noise, and cut the instance into its columns. -/
theorem columns_near (h : SupportLearning (Option (r ⊕ r)) b (r ⊕ r) r Unit ε) :
    ((unif _).bind fun ω => (column (n := r ⊕ r) ω).iid b) ∼[ε] unif _ := by
  let cut (e : Matrix (Option (r ⊕ r)) r F2 × Matrix r b F2)
      (x : (r ⊕ r → Matrix (Option (r ⊕ r)) b F2) × (Unit → Matrix (Option (r ⊕ r)) b F2)) (j : b) :=
    (fun i l => x.1 l i j, fun i => x.2 () i j + (e.1 * e.2) i j)
  have near := ((pseudorandom_iff_near_unif (Law.prod_map_fst _ _)).1 h).process (unif _) cut (by unfold cut; affine)
  refine near.congr ?_
    ((Law.bind_congr _ fun e => law_onto (f := cut e) (fun y => ?_) (by unfold cut; affine)).trans (Law.bind_const _ _))
  · -- Both experiments use the same uniform bits, arranged differently.
    have coins := law_additive
      (fun z : ((Option (r ⊕ r) → r ⊕ r → F2) × (r ⊕ r → F2)) × (b → (Option (r ⊕ r) → r ⊕ r → F2) × (r ⊕ r → F2)) =>
        ((of fun i l => z.1.1 i (.inr l), of fun l j => (z.2 j).2 (.inr l)), (fun l => of fun i j => (z.2 j).1 i l),
          (fun _ : Unit => z.1.2), (of fun i l => z.1.1 i (.inl l)), fun _ : Unit => of fun l j => (z.2 j).2 (.inl l)))
      fun ⟨e, A, s, X, Q⟩ =>
        ⟨((fun i => Sum.elim (X i) (e.1 i), s ()), fun j => (fun i l => A l i j, Sum.elim (Q () · j) (e.2 · j))), rfl⟩
    simp only [column, Law.iid, ← law_pi_eq_pi, unif_prod_unif, unif_map, law_map]
    refine (law_prod fun z : _ × _ × (Unit → r ⊕ r → F2) × Matrix (Option (r ⊕ r)) r F2 × (Unit → Matrix r b F2) =>
      cut z.1 (z.2.1, fun j => codeword z.2.1 (z.2.2.1 j) + z.2.2.2.1 * z.2.2.2.2 j)).symm.trans
      ((law_comp coins _).symm.trans ((law_prod _).trans (Law.bind_congr _ fun ω => law_congr fun c => ?_)))
    refine funext fun j => Prod.ext rfl (funext fun i => ?_)
    simp [cut, codeword_def, dotProduct, Matrix.mul_apply, Matrix.sum_apply, mul_comm, add_assoc]
  · exact ⟨(fun l => of fun i j => (y j).1 i l, fun _ => of fun i j => (y j).2 i - (e.1 * e.2) i j), by simp [cut]⟩

/-- A quadratic form: bilinear in the two halves of the key, plus linear. -/
def quadratic (H : Matrix n n F2 × (n ⊕ n → F2)) (x : n ⊕ n → F2) : F2 :=
  (fun i => x (.inr i)) ⬝ᵥ H.1 *ᵥ (fun i => x (.inl i)) + H.2 ⬝ᵥ x

/-- The left factor of the noise, without its extra row. -/
def squarePart (ω : (Option n → n → F2) × (n → F2)) : Matrix n n F2 := of fun i => ω.1 (some i)

/-- A column, read as a quadratic form and a value. The value is the entry of the noisy codeword in the extra row. -/
def asForm (c : (Option n → n → F2) × (Option n → F2)) : (Matrix n n F2 × (n ⊕ n → F2)) × F2 :=
  ((of fun i => c.1 (some i), Sum.elim (c.1 none) fun i => c.2 (some i)), c.2 none)

omit [Fintype n] in
theorem asForm_affine : Affine (asForm (n := n)) := by unfold asForm; affine

theorem law_asForm : law (asForm (n := n)) = unif _ :=
  law_onto (fun y => ⟨(fun i => i.elim (y.1.2 ∘ .inl) y.1.1, fun i => i.elim y.2 (y.1.2 ∘ .inr)),
    Prod.ext (Prod.ext rfl (Sum.elim_comp_inl_inr _)) rfl⟩) asForm_affine

/-- If the square part is invertible, then the form is uniform, and the value is its value at the secret and the annihilator. -/
theorem column_map_asForm [DecidableEq n] (ω : (Option n → n → F2) × (n → F2)) (invertible : IsUnit (squarePart ω)) :
    ∃ x, (column ω).map asForm = law fun H => (H, quadratic H x) := by
  obtain ⟨inverse, right, left⟩ := isUnit_iff_exists.1 invertible
  refine ⟨Sum.elim ω.2 (ω.1 none ᵥ* inverse), ?_⟩
  have uniform := law_onto (f := fun c : (Option n → n → F2) × (n → F2) =>
    (of fun i => c.1 (some i), Sum.elim (c.1 none) ((of fun i => c.1 (some i)) *ᵥ ω.2 + squarePart ω *ᵥ c.2))) fun H =>
    ⟨(fun i => i.elim (H.2 ∘ .inl) H.1, inverse *ᵥ (H.1 *ᵥ ω.2 + H.2 ∘ .inr)), by
      change (H.1, Sum.elim _ (H.1 *ᵥ _ + _)) = H
      simp only [mulVec_mulVec, right, one_mulVec, add_add_cancel_left, Option.elim, Sum.elim_comp_inl_inr]⟩
  rw [column, law_map, ← law_comp uniform]
  refine law_congr fun c => Prod.ext rfl ?_
  have annihilates : (ω.1 none ᵥ* inverse) ⬝ᵥ squarePart ω *ᵥ c.2 = ω.1 none ⬝ᵥ c.2 := by
    rw [← dotProduct_mulVec, mulVec_mulVec, left, one_mulVec]
  simp only [asForm, quadratic, Sum.elim_inl, Sum.elim_inr, sumElim_dotProduct_sumElim, dotProduct_comm (_ + _), dotProduct_add,
    annihilates]
  cancel_pairs

/-- **Uniform quadratic forms have pseudorandom values at a secret point.** The square part is invertible with probability
at least `1 / 4`, and we may condition on that, because two sets of columns with the same secret are pseudorandom together. -/
theorem quadratic_near (h : ((unif _).bind fun ω => (column (n := n) ω).iid (b ⊕ b)) ∼[ε] unif _) :
    ∃ keys : Law (n ⊕ n → F2), (keys.bind fun x => law fun (H : b → _) j => (H j, quadratic (H j) x)) ∼[8 * √ε] unif _ := by
  classical
  have halves {X : Type} (μ : Law X) :
      ((μ.iid (b ⊕ b)).map fun x => (fun j => x (.inl j), fun j => x (.inr j))) = (μ.iid b).prod (μ.iid b) := by
    rw [Law.iid, Law.pi_sumElim]; rfl
  rw [unif_fun (b ⊕ b)] at h
  have twice := h.map fun x => (fun j => x (.inl j), fun j => x (.inr j))
  simp only [Law.bind_map, halves] at twice
  have likely : 1 / 4 ≤ (unif _).pr fun ω => IsUnit (squarePart (n := n) ω) := quarter_lt_pr_isUnit.le.trans_eq
    (pr_unif_comp (law_additive (squarePart (n := n)) fun T => ⟨(fun i => i.elim 0 T, 0), rfl⟩) IsUnit).symm
  choose! point forms using column_map_asForm (n := n)
  have linear := asForm_affine (n := n)
  refine ⟨((unif _).cond fun ω => IsUnit (squarePart ω)).map point,
    (((twice.given (by norm_num) likely).map fun x j => asForm (x j)).congr ?_ ?_).mono (by linarith)⟩
  · rw [Law.bind_map, Law.map_bind]
    refine Law.bind_congr_support _ fun ω drawn => (Law.pi_map _ fun _ => asForm).symm.trans ?_
    rw [forms ω ((Law.mem_support_cond (by linarith)).1 drawn).2]
    exact (law_pi_eq_pi fun (_ : b) H => (H, quadratic H (point ω))).symm
  · rw [← unif_fun]
    exact law_pi_unif fun _ => law_asForm

/-- **The linear parts of the forms absorb the labels,** since a selected label is an affine function of the key. -/
theorem hidesSelectedLabels {keys : Law (n ⊕ n → F2)}
    (near : (keys.bind fun x => law fun (H : (n ⊕ n) × Fin k → _) j => (H j, quadratic (H j) x)) ∼[ε] unif _)
    (small : card n ≤ 2 ^ N) (le : 4 * N + 30 ≤ c) : HidesSelectedLabels (n ⊕ n) k c ε := by
  refine ⟨Fin k → Matrix n n F2 × (n ⊕ n → F2), inferInstance, fun H x l => quadratic (H l) x, keys, unif _, unif _,
    fun l => ?_, fun labels => ?_⟩
  · have bilinear (i j) : Affine fun H : Fin k → Matrix n n F2 × (n ⊕ n → F2) => (H l).1 i j := by affine
    have linear (i) : Affine fun H : Fin k → Matrix n n F2 × (n ⊕ n → F2) => (H l).2 i := by affine
    refine ((Bit.sum fun i => (Bit.read (.key (.inr i))).mul <|
      .sum fun j => (Bit.read (.data (bilinear i j))).mul (.read (.key (.inl j)))).add
      (.sum fun i => (Bit.read (.data (linear i))).mul (.read (.key i)))).mono ?_ ?_ <;> rw [card_sum] <;> count_bits
  let absorb (i l) : Matrix n n F2 × (n ⊕ n → F2) := (0, (labels (i, 0) l + labels (i, 1) l) • unit i)
  refine (near.map fun z i => (fun l => (z (i, l)).1 + absorb i l, fun l => (z (i, l)).2 + labels (i, 0) l)).congr
    ((Law.bind_map _ _ _).trans (keys.bind_congr fun x => ?_))
    (law_onto fun y => ⟨fun j => ((y j.1).1 j.2 - absorb j.1 j.2, (y j.1).2 j.2 - labels (j.1, 0) j.2), by simp⟩)
  rw [law_map, unif_map]
  have uniform := law_onto (f := fun (H : (n ⊕ n) × Fin k → Matrix n n F2 × (n ⊕ n → F2)) i l => H (i, l) + absorb i l)
    fun y => ⟨fun j => y j.1 j.2 - absorb j.1 j.2, by simp⟩
  rw [← law_comp uniform]
  refine law_congr fun H => funext fun i => Prod.ext rfl (funext fun l => ?_)
  have pick : unit i ⬝ᵥ x = x i := codeword_unit x i
  simp only [quadratic, absorb, Prod.fst_add, Prod.snd_add, add_zero, add_dotProduct, smul_dotProduct, pick, Pi.add_apply,
    smul_eq_mul]
  rcases F2.eq_zero_or_one (x i) with e | e <;> simp only [e, mul_zero, mul_one] <;> cancel_pairs

end OneHardCode.Planting
