import RigidMatrices.Claims.Setting
import RigidMatrices.Claims.Terms

/-!
# What a program can compute

From here on a program is never written down. We describe a quantity by its value in every run, and call it *computed*
if one term has that value in all runs. Computed matrices of series are closed under all that the reductions do.
-/

noncomputable section

namespace RigidMatrices.Claims

open Finset PowerSeries

variable {K α : Type} [Field K] [Fintype K] {κ : Constants K}

/-- A run on inputs indexed by `α`. Each product may be wrong by a matrix of rank `error`. The honest prover's error is
zero. -/
structure Run (κ : Constants K) (α : Type) where
  (N n : ℕ)
  tables : Tables K κ.format N n
  error : ℕ
  val : Term κ.format α → Square N (Fin n → K)
  obeys : ∀ t : Term κ.format α, t.Obeys tables error val
  L : Type
  [field : Field L]
  [finite : Fintype L]
  setting : Setting κ tables L

instance (r : Run κ α) : Field r.L := r.field
instance (r : Run κ α) : Fintype r.L := r.finite

/-- The list of functions of the run. -/
abbrev Run.jets (r : Run κ α) : Jets K κ.σ κ.length r.n r.L := r.setting.jets

/-- The rank-metric code of the run. -/
abbrev Run.code (r : Run κ α) : RankCode.Code κ.grid r.N r.L := r.setting.code

/-- The input with the index `a`. -/
def Run.input (r : Run κ α) (a : α) : Square r.N (Fin r.n → K) := r.val (.input a)

/-- One term has the value `H r` in every run `r`. -/
def ComputedMatrix (H : ∀ r : Run κ α, Square r.N (Fin r.n → K)) : Prop := ∃ t, ∀ r, H r = r.val t

/-- A matrix of series in every run. -/
abbrev Quantity (κ : Constants K) (α : Type) : Type 1 := ∀ r : Run κ α, Square r.N (Series K r.n)

/-- Every coefficient matrix is computed. -/
def Computed (F : Quantity κ α) : Prop := ∀ k, ComputedMatrix fun r => coefficient k (F r)

namespace ComputedMatrix

variable {H H' : ∀ r : Run κ α, Square r.N (Fin r.n → K)}

theorem congr (h : ComputedMatrix H) (same : ∀ r, H' r = H r) : ComputedMatrix H' := funext same ▸ h

theorem input (a : α) : ComputedMatrix fun r : Run κ α => r.input a := ⟨.input a, fun _ => rfl⟩

theorem zero : ComputedMatrix fun r : Run κ α => (0 : Square r.N _) := ⟨.zero, fun r => Eq.symm (r.obeys .zero)⟩

theorem add (h : ComputedMatrix H) (h' : ComputedMatrix H') : ComputedMatrix fun r => H r + H' r :=
  let ⟨s, hs⟩ := h
  let ⟨t, ht⟩ := h'
  ⟨.add s t, fun r => (congrArg₂ _ (hs r) (ht r)).trans (Eq.symm (r.obeys (.add s t)))⟩

theorem neg (h : ComputedMatrix H) : ComputedMatrix fun r => -H r :=
  let ⟨t, ht⟩ := h
  ⟨.neg t, fun r => (congrArg _ (ht r)).trans (Eq.symm (r.obeys (.neg t)))⟩

theorem left (h : ComputedMatrix H) (c) : ComputedMatrix fun r => r.tables.const c * H r :=
  let ⟨t, ht⟩ := h
  ⟨.left c t, fun r => (congrArg _ (ht r)).trans (Eq.symm (r.obeys (.left c t)))⟩

theorem right (h : ComputedMatrix H) (c) : ComputedMatrix fun r => H r * r.tables.const c :=
  let ⟨t, ht⟩ := h
  ⟨.right t c, fun r => (congrArg (· * _) (ht r)).trans (Eq.symm (r.obeys (.right t c)))⟩

theorem sum {ι : Type} {H : ι → ∀ r : Run κ α, Square r.N (Fin r.n → K)} (I : Finset ι)
    (h : ∀ i, ComputedMatrix (H i)) : ComputedMatrix fun r => ∑ i ∈ I, H i r :=
  (sum_induction H ComputedMatrix (fun _ _ => add) zero (s := I) fun i _ => h i).congr
    fun r => (Finset.sum_apply r I H).symm

end ComputedMatrix

/-- A coefficient matrix of a stored series is in the tables, or is zero. -/
theorem coefficient_stored (name : κ.Name) (k : ℕ) :
    (∃ c, ∀ r : Run κ α, coefficient k (stored r.tables name) = r.tables.const c) ∨
      ∀ r : Run κ α, coefficient k (stored r.tables name) = 0 :=
  (Nat.lt_or_ge k κ.length).imp (fun lt => ⟨_, fun _ => coefficient_ofJets _ ⟨k, lt⟩⟩)
    fun ge _ => Matrix.ext fun _ _ => coeff_ofJet_of_le _ ge

namespace Computed

variable {F F' : Quantity κ α}

theorem congr (h : Computed F) (same : ∀ r, F' r = F r) : Computed F' := funext same ▸ h

theorem zero : Computed fun r : Run κ α => (0 : Square r.N _) := fun _ => ComputedMatrix.zero

theorem add (h : Computed F) (h' : Computed F') : Computed fun r => F r + F' r := fun k => (h k).add (h' k)

theorem sub (h : Computed F) (h' : Computed F') : Computed fun r => F r - F' r := fun k =>
  ((h k).add (h' k).neg).congr fun _ => Matrix.ext fun _ _ => by simp [sub_eq_add_neg]

theorem sum {ι : Type} {F : ι → Quantity κ α} (I : Finset ι) (h : ∀ i, Computed (F i)) :
    Computed fun r => ∑ i ∈ I, F i r :=
  (sum_induction F Computed (fun _ _ => add) zero (s := I) fun i _ => h i).congr fun r => (Finset.sum_apply r I F).symm

theorem ofJets {M : ℕ} {H : Fin M → ∀ r : Run κ α, Square r.N (Fin r.n → K)} (h : ∀ k, ComputedMatrix (H k)) :
    Computed fun r => ofJets (H · r) := fun k =>
  (Nat.lt_or_ge k M).elim (fun lt => (h ⟨k, lt⟩).congr fun r => coefficient_ofJets (H · r) ⟨k, lt⟩)
    fun ge => ComputedMatrix.zero.congr fun _ => Matrix.ext fun _ _ => coeff_ofJet_of_le _ ge

/-- Coefficients may be moved around. This covers division by `X`, and the Frobenius map. -/
theorem rearrange (h : Computed F) (op : ∀ {n}, Series K n → Series K n) (kept : ℕ → Prop) [DecidablePred kept]
    (source : ℕ → ℕ) (moves : ∀ {n} (f : Series K n) k, coeff k (op f) = if kept k then coeff (source k) f else 0) :
    Computed fun r => (F r).map op := fun k => by
  by_cases hk : kept k
  · exact (h (source k)).congr fun _ => Matrix.ext fun _ _ => (moves _ k).trans (ite_eq_left hk)
  · exact ComputedMatrix.zero.congr fun _ => Matrix.ext fun _ _ => (moves _ k).trans (ite_eq_right hk)

/-- Multiplication by a power of `X`. -/
theorem pad (h : Computed F) (e : ℕ) : Computed fun r => (F r).map fun f : Series K r.n => X ^ e * f := fun k => by
  by_cases le : e ≤ k
  · exact (h (k - e)).congr fun _ => Matrix.ext fun _ _ => by
      simp only [coefficient_apply, Matrix.map_apply, coeff_X_pow_mul', ite_eq_left le]
  · exact ComputedMatrix.zero.congr fun _ => Matrix.ext fun _ _ => by
      simp only [coefficient_apply, Matrix.map_apply, coeff_X_pow_mul', ite_eq_right le, Matrix.zero_apply]

/-- Multiplication by a matrix from the tables, on the left. -/
theorem stored_mul (h : Computed F) (name : κ.Name) : Computed fun r => stored r.tables name * F r := fun k => by
  simp only [coefficient_mul]
  refine .sum _ fun i => ?_
  obtain ⟨c, e⟩ | e := coefficient_stored (α := α) name i
  · simpa only [e] using (h _).left c
  · simpa only [e, Matrix.zero_mul] using ComputedMatrix.zero

/-- The same on the right. -/
theorem mul_stored (h : Computed F) (name : κ.Name) : Computed fun r => F r * stored r.tables name := fun k => by
  simp only [coefficient_mul]
  refine .sum _ fun i => ?_
  obtain ⟨c, e⟩ | e := coefficient_stored (α := α) name (k - i)
  · simpa only [e] using (h _).right c
  · simpa only [e, Matrix.mul_zero] using ComputedMatrix.zero

/-- Multiplication by one of the series in the tables. -/
theorem scale (h : Computed F) (s : κ.Scalar) : Computed fun r => (F r).map (ofJet (r.jets.scalar s) * ·) :=
  (h.stored_mul (.inl s)).congr fun r => Matrix.ext fun u v => by
    rw [r.setting.stored_scalar, Matrix.diagonal_mul, Matrix.map_apply]

/-- A product is computed up to low rank. -/
theorem exists_product (h : Computed F) (h' : Computed F') :
    ∃ G, Computed G ∧ ∀ r μ, LowRank μ (μ * r.error) (G r - F r * F' r) := by
  choose s hs using h
  choose t ht using h'
  let product (r : Run κ α) (k) := ∑ i ∈ range (k + 1), r.val (.mul (s i) (t (k - i)))
  refine ⟨fun r => .of fun u v => mk fun k => product r k u v, fun k => ?_, fun r μ k hk P => ?_⟩
  · exact (ComputedMatrix.sum (range (k + 1)) fun i => ⟨.mul (s i) (t (k - i)), fun _ => rfl⟩).congr fun r =>
      Matrix.ext fun u v => coeff_mk k fun k => product r k u v
  · refine Eq.trans_le (congrArg _ (Matrix.ext fun u v => ?_))
      (rank_sum_range_le hk fun i _ => r.obeys (.mul (s i) (t (k - i))) P)
    have := congrFun₂ (coefficient_mul k (F r) (F' r)) u v
    simp only [hs, ht] at this
    rw [coefficient_apply] at this
    simp [coefficientAt, this, product, Matrix.sum_apply]

/-- A computed matrix is the leading coefficient of a computed matrix of functions. -/
theorem exists_lift {H : ∀ r : Run κ α, Square r.N (Fin r.n → K)} (h : ComputedMatrix H) : ∃ G, Computed G ∧
    ∀ r, coefficient 0 (G r) = H r ∧ ∃ y, Represents r.jets (2 * κ.σ.slack) κ.length (G r) y := by
  obtain ⟨t, ht⟩ := h
  refine ⟨_, .ofJets (H := fun k r => r.val (.lift t k)) fun k => ⟨_, fun _ => rfl⟩, fun r => ?_⟩
  obtain ⟨member, leading⟩ := r.obeys (.lift t 0)
  obtain ⟨y, jets, -⟩ := (r.setting.member_iff _ _).1 member
  exact ⟨(coefficient_ofJets (fun k => r.val (.lift t k)) 0).trans (leading.trans (ht r).symm), y, jets⟩

end Computed

end RigidMatrices.Claims
