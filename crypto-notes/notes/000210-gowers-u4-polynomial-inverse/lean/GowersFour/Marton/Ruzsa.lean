import Shared.Probability.Basic
import Shared.Probability.Independence
import Shared.Probability.Entropy.Sums
import Shared.Probability.Entropy.Mixtures
/-!
# The entropic Ruzsa distance

For distributions on an abelian group, `μ + ν` is the distribution of the sum of independent samples, and `-μ` is that of
the negative of a sample. Entropy is in bits.
-/

noncomputable section

open Law

namespace GowersFour

variable {G G' Ω β ι : Type} [AddCommGroup G] [AddCommGroup G']

/-! ## Sums of independent samples -/

scoped instance : Add (Law G) := ⟨fun μ ν => μ.bind fun x => ν.map fun y => x + y⟩
scoped instance : Zero (Law G) := ⟨Law.pure 0⟩
scoped instance : Neg (Law G) := ⟨fun μ => μ.map fun x => -x⟩

@[simp] theorem add_ex (μ ν : Law G) (φ : G → ℝ) : (μ + ν).ex φ = μ.ex fun x => ν.ex fun y => φ (x + y) := rfl
@[simp] theorem zero_ex (φ : G → ℝ) : (0 : Law G).ex φ = φ 0 := rfl
@[simp] theorem neg_ex (μ : Law G) (φ : G → ℝ) : (-μ).ex φ = μ.ex fun x => φ (-x) := rfl

scoped instance : AddCommMonoid (Law G) where
  add_assoc _ _ _ := ext' fun φ => by simp only [add_ex, add_assoc]
  zero_add _ := ext' fun φ => by simp
  add_zero _ := ext' fun φ => by simp
  add_comm μ ν := ext' fun φ => (ex_comm μ ν _).trans (by simp only [add_ex, ex_pure, add_comm])
  nsmul := nsmulRec

scoped instance : InvolutiveNeg (Law G) where
  neg_neg _ := ext' fun φ => by simp

theorem map_add_law (f : G → G') (add : ∀ x y, f (x + y) = f x + f y) (μ ν : Law G) :
    (μ + ν).map f = μ.map f + ν.map f := ext' fun φ => by simp [add]

theorem map_sum_law (f : G → G') (add : ∀ x y, f (x + y) = f x + f y) (S : Finset ι) (μ : ι → Law G) :
    (∑ i ∈ S, μ i).map f = ∑ i ∈ S, (μ i).map f := by
  classical
  induction S using Finset.induction_on with
  | empty => exact congrArg Law.pure (map_zero (AddMonoidHom.mk' f add))
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, map_add_law f add, ih]

theorem map_add_of_indep {μ : Law Ω} {X Y : Ω → G} (h : μ.Indep X Y) : (μ.map fun w => X w + Y w) = μ.map X + μ.map Y :=
  congrArg (Law.map · fun w : G × G => w.1 + w.2) h

/-- Some of the independent samples are summed, and this one is not. -/
theorem indep_sum_apply [Finite ι] (μ : ι → Law Ω) (f : ι → Ω → G) {S : Finset ι} {j : ι} (hj : j ∉ S) :
    (pi μ).Indep (fun x => ∑ i ∈ S, f i (x i)) fun x => x j :=
  indep_pi_of_disjoint μ (· ∈ S) (fun _ _ h => Finset.sum_congr rfl fun i hi => by rw [h i hi]) fun _ _ h => h j hj

theorem pi_map_sum [Finite ι] (μ : ι → Law Ω) (f : ι → Ω → G) (S : Finset ι) :
    ((pi μ).map fun x => ∑ i ∈ S, f i (x i)) = ∑ i ∈ S, (μ i).map (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact Law.map_const _ 0
  | insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    rw [map_add_of_indep ((indep_sum_apply μ f hj).symm.comp (f j) fun x => x), ih, ← pi_map_apply μ j, Law.map_map]

theorem pi_sum [Finite ι] (μ : β → ι → Law G) (S : Finset β) : (pi fun i => ∑ j ∈ S, μ j i) = ∑ j ∈ S, pi (μ j) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact pi_pure fun _ => 0
  | insert j S hj ih =>
    simp only [Finset.sum_insert hj, ← ih]
    exact (pi_bind _ _).trans (Law.bind_congr _ fun x => pi_map _ _)

/-! ## Their entropy -/

@[simp] theorem entropy_neg_law (μ : Law G) : (-μ).entropy = μ.entropy := μ.entropy_map_of_injective neg_injective

theorem entropy_le_add_right (μ ν : Law G) : μ.entropy ≤ (μ + ν).entropy := by
  have := (indep_fst_snd μ ν).entropy_left_le_add
  rwa [prod_map_fst] at this

theorem entropy_le_add_left (μ ν : Law G) : ν.entropy ≤ (μ + ν).entropy := add_comm μ ν ▸ entropy_le_add_right ν μ

theorem entropy_le_sum (μ : ι → Law G) {S : Finset ι} {i : ι} (h : i ∈ S) : (μ i).entropy ≤ (∑ i ∈ S, μ i).entropy := by
  classical
  exact Finset.add_sum_erase S μ h ▸ entropy_le_add_right _ _

theorem entropy_add_le_sum [Fintype ι] (μ : ι → Law G) {i j : ι} (h : i ≠ j) :
    (μ i + μ j).entropy ≤ (∑ i, μ i).entropy := by
  classical
  rw [← Finset.sum_pair h, ← Finset.sum_add_sum_compl {i, j}]
  exact entropy_le_add_right _ _

/-- The Kaimanovich–Vershik inequality. -/
theorem entropy_add_add_le (ρ μ ν : Law G) : (ρ + μ + ν).entropy + ρ.entropy ≤ (ρ + μ).entropy + (ρ + ν).entropy := by
  have first : ((μ.prod ρ).prod ν).Indep (·.1.1) (·.1.2) := indep_of_map_eq_prod (prod_map_fst (μ.prod ρ) ν)
  have second := indep_fst_snd (μ.prod ρ) ν
  rw [add_comm ρ μ]
  refine le_of_eq_of_le ?_ ((kaimanovich_vershik first second).trans_eq ?_) <;> congr 2 <;>
    exact ext' fun φ => by simp [ex_prod]

/-- Ruzsa's triangle inequality. The variables `X` and `Y` need not be independent. -/
theorem entropy_triangle (μ : Law Ω) (X Y : Ω → G) (ρ : Law G) :
    (μ.map fun w => X w + Y w).entropy + ρ.entropy ≤ (μ.map X + -ρ).entropy + (ρ + μ.map Y).entropy := by
  have h := ruzsa_triangle ((indep_fst_snd μ ρ).comp (fun w => (X w, -Y w)) fun z => z)
  rw [add_comm ρ]
  refine le_of_eq_of_le ?_ (h.trans_eq ?_) <;> refine congrArg₂ (· + ·) ?_ ?_ <;>
    exact congrArg entropy (ext' fun φ => by simp [ex_prod, sub_eq_add_neg, add_comm (Y _)])

/-! ## The distance -/

/-- The entropic Ruzsa distance, `d[X ; Y] = H(X' - Y') - H(X)/2 - H(Y)/2`. -/
def ruzsaDist (μ ν : Law G) : ℝ := (μ + -ν).entropy - μ.entropy / 2 - ν.entropy / 2

@[inherit_doc] scoped notation "d[" μ " ; " ν "]" => ruzsaDist μ ν

theorem ruzsaDist_comm (μ ν : Law G) : d[μ ; ν] = d[ν ; μ] := by
  have : -(μ + -ν) = -μ + ν := ext' fun φ => by simp only [neg_ex, add_ex, neg_add, neg_neg]
  rw [ruzsaDist, ← entropy_neg_law, this, add_comm, ruzsaDist, sub_right_comm]

theorem entropy_sub_le_ruzsaDist (μ ν : Law G) : μ.entropy - ν.entropy ≤ 2 * d[μ ; ν] := by
  unfold ruzsaDist
  linarith [entropy_le_add_right μ (-ν)]

theorem ruzsaDist_nonneg (μ ν : Law G) : 0 ≤ d[μ ; ν] := by
  linarith [entropy_sub_le_ruzsaDist μ ν, entropy_sub_le_ruzsaDist ν μ, ruzsaDist_comm μ ν]

theorem ruzsaDist_triangle (μ ρ ν : Law G) : d[μ ; ν] ≤ d[μ ; ρ] + d[ρ ; ν] := by
  have := entropy_triangle (μ.prod (-ν)) Prod.fst Prod.snd ρ
  rw [map_add_of_indep (indep_fst_snd μ (-ν)), prod_map_fst, prod_map_snd] at this
  unfold ruzsaDist
  linarith

/-- The distribution of `(X | Y = y)`. -/
def fibre {α : Type} (μ : Law Ω) (X : Ω → α) (Y : Ω → β) (y : β) : Law α := (μ.cond (Y · = y)).map X

theorem ex_entropy_fibre {α : Type} (μ : Law Ω) (X : Ω → α) (Y : Ω → β) :
    ((μ.map Y).ex fun y => (fibre μ X Y y).entropy) = μ.condEntropy X Y := (condEntropy_eq_ex μ X Y).symm

/-- Conditioning moves a variable by at most half of the information that it reveals. -/
theorem ex_ruzsaDist_fibre_le (μ : Law Ω) (X : Ω → G) (Y : Ω → β) (ρ : Law G) :
    ((μ.map Y).ex fun y => d[fibre μ X Y y ; ρ]) ≤ d[μ.map X ; ρ] + μ.mutualInfo X Y / 2 := by
  have concave := (μ.map Y).ex_entropy_le_entropy_bind fun y => fibre μ X Y y + -ρ
  rw [show ((μ.map Y).bind fun y => fibre μ X Y y + -ρ) = μ.map X + -ρ from
    congrArg (Law.map · X + -ρ) (map_bind_cond μ Y)] at concave
  simp only [ruzsaDist, ex_sub, ex_div_const, ex_const, ex_entropy_fibre, mutualInfo]
  linarith

/-- **Theorem 5.1, the entropic Balog–Szemerédi–Gowers lemma.** The proof compares two samples with the same sum. -/
theorem balog_szemeredi_gowers (μ : Law Ω) (X Y : Ω → G) :
    let Z (w : Ω) := X w + Y w
    ((μ.map Z).ex fun z => d[fibre μ X Z z ; fibre μ Y Z z]) ≤
      3 * μ.mutualInfo X Y + 2 * (μ.map Z).entropy - (μ.map X).entropy - (μ.map Y).entropy := by
  intro Z
  let ν : Law (G × Ω × Ω) := (μ.map Z).bind fun z => ((μ.cond (Z · = z)).prod (μ.cond (Z · = z))).map (z, ·)
  have sums (t) (ht : t ∈ ν.support) : X t.2.1 + Y t.2.1 = t.1 ∧ X t.2.2 + Y t.2.2 = t.1 := by
    obtain ⟨z, hz, ht⟩ := mem_support_bind.1 ht
    obtain ⟨w, hw, rfl⟩ := mem_support_map.1 ht
    simp only [mem_support_prod, mem_support_cond (show 0 < μ.pr (Z · = z) from mass_pos hz)] at hw
    exact ⟨hw.1.2, hw.2.2⟩
  have first : ν.map (·.2.1) = μ := Eq.trans (ext' fun φ => by simp [ν, ex_prod]) (map_bind_cond μ Z)
  have second : ν.map (·.2.2) = μ := Eq.trans (ext' fun φ => by simp [ν, ex_prod]) (map_bind_cond μ Z)
  have marginals (U V : Ω → G) : (ν.map fun t => (U t.2.1, V t.2.2)).entropy ≤ (μ.map U).entropy + (μ.map V).entropy :=
    (entropy_pair_le ν _ _).trans_eq (congrArg₂ (fun a b => (Law.map a U).entropy + (Law.map b V).entropy) first second)
  let all (t : G × Ω × Ω) := ((X t.2.1, Y t.2.1), X t.2.2, Y t.2.2)
  have joint : ν.condEntropy all Prod.fst = 2 * μ.condEntropy (fun w => (X w, Y w)) Z := by
    rw [condEntropy_bind_fst, condEntropy_eq_ex, ← ex_const_mul]
    exact ex_congr _ fun z => by rw [two_mul, ← entropy_prod]; rfl
  have difference : ((μ.map Z).ex fun z => (fibre μ X Z z + -fibre μ Y Z z).entropy) ≤
      (ν.map fun t => X t.2.1 + -Y t.2.2).entropy :=
    (condEntropy_bind_fst _ _ _).ge.trans (condEntropy_le_entropy ν (fun t => X t.2.1 + -Y t.2.2) Prod.fst)
  have submodular := ν.entropy_add_entropy_le (fun t => (X t.2.1, Y t.2.2)) (fun t => (Y t.2.1, X t.2.2))
    (fun t => X t.2.1 + -Y t.2.2) (fun t => (all t, t.1))
    (fun s _ t _ e => congrArg (fun w => w.1 + -w.2) e)
    (fun s hs t ht => by have hs := sums s hs; have ht := sums t ht; clear * - hs ht; grind)
    (fun s hs t ht => by have hs := sums s hs; have ht := sums t ht; simp only [all]; clear * - hs ht; grind)
  have label : ν.map Prod.fst = μ.map Z := by simp [ν]; rfl
  simp only [ruzsaDist, ex_sub, ex_div_const, ex_entropy_fibre, mutualInfo_eq, condEntropy, label] at joint ⊢
  linarith [marginals X Y, marginals Y X, μ.entropy_map_congr (fun w => (X w, Z w)) fun w => (X w, Y w),
    μ.entropy_map_congr (fun w => (Y w, Z w)) fun w => (X w, Y w),
    μ.entropy_map_congr (fun w => ((X w, Y w), Z w)) fun w => (X w, Y w)]

/-! ## Growth -/

/-- How much entropy is added to `ρ` by an independent sample of `ν`. -/
def growth (ρ ν : Law G) : ℝ := (ρ + ν).entropy - ρ.entropy

theorem ruzsaDist_neg (ν ρ : Law G) : d[ν ; -ρ] = growth ρ ν + (ρ.entropy - ν.entropy) / 2 := by
  rw [ruzsaDist, neg_neg, add_comm ν, entropy_neg_law, growth]
  ring

theorem entropy_le_growth (ρ ν : Law G) : ν.entropy ≤ ρ.entropy + growth ρ ν := by
  rw [growth, add_sub_cancel]
  exact entropy_le_add_left ρ ν

/-- The entropic Plünnecke inequality. -/
theorem growth_sum_le (ρ : Law G) (S : Finset ι) {μ : ι → Law G} {K : ℝ} (h : ∀ i, growth ρ (μ i) ≤ K) :
    growth ρ (∑ i ∈ S, μ i) ≤ S.card * K := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [growth]
  | insert i S hi ih =>
    have := h i
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_succ]
    simp only [growth, ← add_assoc] at *
    linarith [entropy_add_add_le ρ (μ i) (∑ i ∈ S, μ i)]

theorem growth_dilate_le (ρ ν : Law G) (n : ℕ) : growth ρ (ν.map (n • ·)) ≤ n * (growth ρ ν + d[ρ ; ρ]) := by
  induction n with
  | zero => simp [growth, show Law.pure (0 : G) = 0 from rfl]
  | succ n ih =>
    have triangle := entropy_triangle (ρ.prod ν) (fun w => w.1 + n • w.2) Prod.snd ρ
    rw [prod_map_snd, show ((ρ.prod ν).map fun w => w.1 + n • w.2) = ρ + ν.map (n • ·) from rfl,
      show ((ρ.prod ν).map fun w => w.1 + n • w.2 + w.2) = ρ + ν.map ((n + 1) • ·) from
        ext' fun φ => by simp only [ex_map, ex_prod, add_ex, succ_nsmul, add_assoc]] at triangle
    simp only [growth, ruzsaDist, Nat.cast_succ] at ih ⊢
    linarith [entropy_add_add_le ρ (ν.map (n • ·)) (-ρ)]

end GowersFour
