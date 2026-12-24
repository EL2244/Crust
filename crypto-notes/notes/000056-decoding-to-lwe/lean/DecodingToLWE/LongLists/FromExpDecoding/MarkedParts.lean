import DecodingToLWE.LongLists.BatchEncryption.TwoLayers
import DecodingToLWE.LongLists.FromExpDecoding.LinearSystems
import DecodingToLWE.Preliminaries.Probability.InvertibleMatrices

/-! # A key that only says roughly where the errors are (Section 4.3 and Lemma 9.2, Step 3)

The positions of `t` errors take too many bits. So take a binary subset sum with O(t) lists, cut each list into a constant
number of parts, and let the key mark only the part that holds the solution. The marked parts have fewer columns than there
are rows, so linear algebra finds the solution. The remaining rows then serve as a one-time pad for the message.

The paper does without the subset sum, and its key records which of O(t) intervals hold an error.

Each of the `g` segments marks the lists indexed by `S`. A list has parts indexed by `Q`, with columns indexed by `R`. -/

noncomputable section
namespace DecodingToLWE.MarkedParts
open Classical Matrix
local prefix:max "#" => Fintype.card
local notation "𝔽" => ZMod 2

section
variable (g n : ℕ) (S Q R : Type)

/-- The columns of the marked parts. -/
abbrev Marked := (Fin g × S) × R

/-- One row for each marked column, and one for each bit of the message. -/
abbrev Rows := Marked g S R ⊕ Fin g × Fin n

abbrev Lists := (Fin g × S) × Q × R → Rows g n S R → 𝔽

/-- A ciphertext consists of the lists and a target. -/
abbrev Text := Lists g n S Q R × (Rows g n S R → 𝔽)

end

variable {g n : ℕ} {S Q R : Type} [Fintype S] [Fintype Q] [Nonempty Q] [Fintype R] [Nonempty R]

/-- The message, placed in its rows. -/
def inRows (κ : Fin g → Fin n → 𝔽) : Rows g n S R → 𝔽 := Sum.elim 0 fun c => κ c.1 c.2

/-- The target is the sum of one column from each marked part, plus the message. -/
def enc (x : Fin g → S → Q) (κ : Fin g → Fin n → 𝔽) : Law (Text g n S Q R) := do
  let a ← unif (Lists g n S Q R)
  let ρ ← unif (Fin g × S → R)
  pure (a, ∑ i, a (i, x i.1 i.2, ρ i) + inRows κ)

/-- **An encryption of zero is exactly an instance of binary subset sum.** -/
theorem enc_zero :
    unif (Fin g → S → Q) >>= (enc · 0) = (subsetSumIn (Rows g n S R → 𝔽) (Fin g × S) (Q × R)).real := ext_ex fun f => by
  have nothing : (inRows 0 : Rows g n S R → 𝔽) = 0 := funext fun k => by cases k <;> rfl
  let solution : (Fin g → S → Q) × (Fin g × S → R) ≃ (Fin g × S → Q × R) :=
    ⟨fun p i => (p.1 i.1 i.2, p.2 i), fun b => (fun j s => (b (j, s)).1, fun i => (b i).2), fun _ => rfl, fun _ => rfl⟩
  simp only [enc, nothing, add_zero, subsetSumIn, knapsack, vsUniform, oneFromEach, ex_bind, ex_map, ex_pure, sum_pick_smul]
  refine (ex_comm _ _ _).trans (ex_congr fun a => ?_)
  rw [← ex_unif_equiv solution, ex_unif_pair]
  rfl

/-! ## The linear symmetry -/

/-- The code of a segment is the indicator vector of the parts that it marks. -/
def code (v : S → Q) (z : S × Q) : 𝔽 := if z.2 = v z.1 then 1 else 0

/-- If `h z` is subtracted from all columns of part `z`, then the message gains `h z` exactly if that part is marked. -/
def inParts (h : S × Q → Fin n → 𝔽) : Lists g n S Q R := fun c => inRows fun j m => if c.1.1 = j then h (c.1.2, c.2.1) m else 0

omit [Nonempty Q] in
theorem shift_enc (x : Fin g → S → Q) (h : S × Q → Fin n → 𝔽) (κ : Fin g → Fin n → 𝔽) :
    (· + ((-inParts h, inRows κ) : Text g n S Q R)) <$> enc x 0 =
      enc x (κ + fun j => ∑ z, code (x j) z • h z) := ext_ex fun f => by
  simp only [enc, ex_map, ex_bind, ex_pure]
  rw [← ex_unif_add (inParts h)]
  refine ex_congr fun a => ex_congr fun ρ => congrArg f (Prod.ext (add_neg_cancel_right _ _) (funext fun k => ?_))
  simp only [Prod.snd_add, Pi.add_apply, Finset.sum_apply, Finset.sum_add_distrib, add_assoc]
  congr 1
  rcases k with k | ⟨j, m⟩
  · simp [inParts, inRows]
  simp only [inParts, inRows, Sum.elim_inr, Pi.add_apply, Pi.zero_apply, zero_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type, code]
  rw [add_comm, Finset.sum_eq_single j] <;> simp +contextual

/-! ## Decryption -/

/-- The matrix of the marked columns. -/
def marked (a : Lists g n S Q R) (x : Fin g → S → Q) (k : Rows g n S R) (c : Marked g S R) : 𝔽 := a (c.1, x c.1.1 c.1.2, c.2) k

/-- Its rows that carry no message. -/
def square (a : Lists g n S Q R) (x : Fin g → S → Q) : Matrix (Marked g S R) (Marked g S R) 𝔽 := fun k => marked a x (.inl k)

/-- Solve the square system, and take the solution off the other rows. -/
def dec (ct : Text g n S Q R) (x : Fin g → S → Q) (j : Fin g) (m : Fin n) : 𝔽 :=
  ct.2 (.inr (j, m)) - marked ct.1 x (.inr (j, m)) ⬝ᵥ cramer (square ct.1 x) fun k => ct.2 (.inl k)

omit [Nonempty Q] in
/-- A uniform square matrix is invertible with probability at least 1/4, and then decryption is correct. -/
theorem correct (x : Fin g → S → Q) (κ : Fin g → Fin n → 𝔽) : 1 / 4 ≤ (enc (R := R) x κ).pr (dec · x = κ) := by
  have likely : 1 / 4 ≤ (unif (Lists g n S Q R)).pr fun a => IsUnit (square a x).det :=
    (quarter_le_prInvertible (R := 𝔽) (n := Marked g S R)).trans_eq (ex_unif_onto (fun a : Lists g n S Q R => square a x)
      (fun _ _ => rfl) (fun M => ⟨fun c => Sum.elim (fun k => M k (c.1, c.2.2)) 0, rfl⟩) _).symm
  rw [enc, pr_bind, ← mul_one (1 / 4 : ℝ)]
  refine mul_le_ex likely zero_le_one (fun _ => pr_nonneg _ _) fun a unit => ?_
  rw [pr_bind]
  refine Law.const_le_ex _ fun ρ => ?_
  let z (c : Marked g S R) : 𝔽 := if c.2 = ρ c.1 then 1 else 0
  have target (k) : (∑ i, a (i, x i.1 i.2, ρ i)) k = marked a x k ⬝ᵥ z := by
    rw [dotProduct, Fintype.sum_prod_type (f := fun c : Marked g S R => marked a x k c * z c)]
    simp [z, marked, Finset.sum_apply]
  have solved : cramer (square a x) (fun k => marked a x (.inl k) ⬝ᵥ z) = z := by
    show cramer (square a x) (square a x *ᵥ z) = z
    rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, (by decide : ∀ y : 𝔽, y ≠ 0 → y = 1) _ unit.ne_zero,
      one_smul, one_mulVec]
  rw [pr_pure, ite_eq_left]
  funext j m
  simp only [dec, Pi.add_apply, target, inRows, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero, solved, add_sub_cancel_left]

omit [Nonempty Q] [Nonempty R] in
/-- Its depth is O(log² of the size of the system). -/
theorem shallow {k : ℕ} (side : #(Marked g S R) ≤ 2 ^ k) (j : Fin g) (m : Fin n) :
    Shallow (23 * (k + 1) ^ 2) fun (ct : Text g n S Q R) x => dec ct x j m := by
  have column (d : ℕ) (i : Rows g n S R) (c : Marked g S R) : Shallow d fun (ct : Text g n S Q R) x => marked ct.1 x i c :=
    .leaf c.1.1 (fun (v : S → Q) (ct : Text g n S Q R) => ct.1 (c.1, v c.1.2, c.2) i) fun _ => .of_wire Fn.id.fst.get.get
  have target (d : ℕ) (i : Rows g n S R) : Shallow d fun (ct : Text g n S Q R) (_ : Fin g → S → Q) => ct.2 i :=
    .leaf j (fun _ (ct : Text g n S Q R) => ct.2 i) fun _ => .of_wire Fn.id.snd.get
  have solution := Shallow.cramer (A := fun (ct : Text g n S Q R) x => square ct.1 x) (y := fun ct _ i => ct.2 (.inl i))
    (fun _ _ => column 0 _ _) (fun _ => target 0 _) side
  exact ((target _ (.inr (j, m))).sub
    (Shallow.sum (T := Finset.univ) (fun c _ => (column _ (.inr (j, m)) c).mul (solution c)) side)).le (by ring_nf; omega)

/-- **The first layer under Exp-Decoding.** -/
def firstLayer [Subroutines] {k depth z L : ℕ} (hard : ProgramHard (subsetSumIn (Rows g n S R → 𝔽) (Fin g × S) (Q × R)).adv L)
    (side : #(Marked g S R) ≤ 2 ^ k) (deep : 23 * (k + 1) ^ 2 ≤ depth) (values : #Q ^ #S ≤ z ^ 20)
    (sizes : 2 ≤ z ∧ g ≤ z ∧ n ≤ z ∧ #S ≤ z ∧ #Q ≤ z ∧ #R ≤ z) : FirstLayer g n depth (z ^ 20) L where
  Seg := S → Q
  Z := S × Q
  Ct := Text g n S Q R
  key := unif _
  enc := enc
  dec := dec
  code := code
  shift h κ := (-inParts h, inRows κ)
  code_injective v w same := funext fun s => by_contra fun ne => by simpa [code, ne] using congrFun same (s, v s)
  shift_enc := shift_enc
  short := by obtain ⟨_, _, _, _, _, _⟩ := sizes; exact ⟨by rwa [Fintype.card_fun], by poly⟩
  adds B _ := by obtain ⟨_, _, _, _, _, _⟩ := sizes; exact (((Adds.vec B 𝔽 _).array _).prod (Adds.vec B 𝔽 _)).le (by poly)
  shallow j m := (shallow side j m).le deep
  correct := correct
  pseudorandom := by rw [enc_zero]; exact (Alike.pseudodense hard).less_dense (by norm_num)

end DecodingToLWE.MarkedParts
