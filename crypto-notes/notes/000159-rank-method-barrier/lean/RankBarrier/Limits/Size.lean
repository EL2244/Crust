import RankBarrier.Limits.Sharp
import RankBarrier.Limits.Width

/-!
# The size of a circuit must grow as well

One circuit, each of whose gates multiplies two linear combinations of everything before it, computes whatever `s` gates
can compute. Its output has exponential degree in the coefficients of these combinations. This is enough for
Proposition 8.1, in which only the logarithm of the degree matters. Over a finite field, its few parameters leave
a target of which no multiple is easy.
-/

noncomputable section

namespace RankBarrier

open MvPolynomial Complexity

variable {F A σ : Type} [Field F] [Ring A] [Algebra F A] [Fintype σ] {s : ℕ} (x : σ → A)

/-- What the gate `j` can read: the inputs, the constant 1 and the values `v` of the earlier gates. -/
def available (v : Fin (s + 1) → A) (j : Fin (s + 1)) : σ ⊕ Unit ⊕ Fin s → A :=
  Sum.elim x (Sum.elim (fun _ => 1) fun l => if l.1 < j.1 then v l.castSucc else 0)

/-- The value of the gate `j` of the universal circuit. -/
def universal (ξ : Fin (s + 1) × Bool × (σ ⊕ Unit ⊕ Fin s) → F) (j : Fin (s + 1)) : A :=
  let read : σ ⊕ Unit ⊕ Fin s → A :=
    Sum.elim x (Sum.elim (fun _ => 1) fun l => if _ : l.1 < j.1 then universal ξ l.castSucc else 0)
  (∑ o, ξ (j, true, o) • read o) * ∑ o, ξ (j, false, o) • read o
termination_by j.val

theorem universal_eq (ξ : Fin (s + 1) × Bool × (σ ⊕ Unit ⊕ Fin s) → F) (j : Fin (s + 1)) : universal x ξ j =
    Fintype.linearCombination F (available x (universal x ξ) j) (fun o => ξ (j, true, o)) *
      Fintype.linearCombination F (available x (universal x ξ) j) fun o => ξ (j, false, o) := by
  rw [universal]
  rfl

theorem isPolyMap_universal (j : Fin (s + 1)) : IsPolyMap (4 ^ (j.1 + 1)) fun ξ : _ → F => universal x ξ j := by
  induction j using WellFoundedLT.induction with | _ j ih
  have read (o) : IsPolyMap (4 ^ j.1) fun ξ : _ → F => available x (universal x ξ) j o := by
    rcases o with i | _ | l
    · exact .const _
    · exact .const _
    · by_cases h : l.1 < j.1
      · exact ((ih l.castSucc h).mono (Nat.pow_le_pow_right (by omega) h)).congr fun _ => (ite_eq_left h).symm
      · exact (IsPolyMap.const 0).congr fun _ => (ite_eq_right h).symm
  have factor (b : Bool) : IsPolyMap (1 + 4 ^ j.1) fun ξ : _ → F =>
      Fintype.linearCombination F (available x (universal x ξ) j) fun o => ξ (j, b, o) :=
    (IsPolyMap.sum (s := .univ) fun o _ =>
      (IsPolyMap.term (hasDegreeLE_apply (j, b, o)) (1 : F)).map₂ (read o) (LinearMap.lsmul F A)).congr
      fun ξ => by simp [Fintype.linearCombination_apply]
  have := Nat.one_le_pow j.1 4 (by omega)
  exact (((factor true).map₂ (factor false) (LinearMap.mul F A)).mono (by omega)).congr fun ξ => (universal_eq x ξ j).symm

/-- **The universal circuit computes whatever `s` gates compute.** A sum is a product with 1, and so is the output. -/
theorem exists_universal_eq (C : ArithCircuit F σ Unit) (size : C.size ≤ s) :
    ∃ ξ : _ → F, universal x ξ (Fin.last s) = C.eval x () := by
  classical
  let one : σ ⊕ Unit ⊕ Fin s → F := Pi.single (.inr (.inl ())) 1
  let code {t : ℕ} (ht : t ≤ s) : σ ⊕ F ⊕ Fin t → σ ⊕ Unit ⊕ Fin s → F := Sum.elim (fun i => Pi.single (.inl i) 1)
    (Sum.elim (fun c => Pi.single (.inr (.inl ())) c) fun l => Pi.single (.inr (.inr (l.castLE ht))) 1)
  let gate (j : Fin C.size) : Bool → σ ⊕ Unit ⊕ Fin s → F :=
    let l := code (j.2.le.trans size) (C.left j)
    let r := code (j.2.le.trans size) (C.right j)
    match C.op j with
    | .add => fun b => cond b (l + r) one
    | .sub => fun b => cond b (l - r) one
    | .mul => fun b => cond b l r
  let ξ (p : Fin (s + 1) × Bool × (σ ⊕ Unit ⊕ Fin s)) : F :=
    if h : p.1.1 < C.size then gate ⟨p.1, h⟩ p.2.1 p.2.2 else cond p.2.1 (code size (C.out ())) one p.2.2
  have unit (j) : Fintype.linearCombination F (available x (universal x ξ) j) one = 1 := by
    simp [one, Fintype.linearCombination_apply_single, available]
  have read (j : Fin (s + 1)) {t : ℕ} (ht : t ≤ s) (below : t ≤ j.1) (v : Fin t → A)
      (same : ∀ l : Fin t, universal x ξ (l.castLE ht).castSucc = v l) (o) :
      Fintype.linearCombination F (available x (universal x ξ) j) (code ht o) =
        Sum.elim x (Sum.elim (algebraMap F A) v) o := by
    rcases o with i | c | l
    · simp [code, Fintype.linearCombination_apply_single, available]
    · simp [code, Fintype.linearCombination_apply_single, available, Algebra.algebraMap_eq_smul_one]
    · simpa [code, Fintype.linearCombination_apply_single, available, l.2.trans_le below] using same l
  have gates (j : Fin C.size) : universal x ξ (j.castLE size).castSucc = C.value x j := by
    induction j using WellFoundedLT.induction with | _ j ih
    have e := read (j.castLE size).castSucc (j.2.le.trans size) le_rfl (fun i => C.value x ⟨i, i.2.trans j.2⟩)
      fun i => ih ⟨i, i.2.trans j.2⟩ i.2
    have row (b) : (fun o => ξ ((j.castLE size).castSucc, b, o)) = gate j b := _root_.funext fun _ => dite_eq_left j.2
    rw [universal_eq, row, row, ArithCircuit.value]
    simp only [gate]
    cases C.op j <;> simp only [Bool.cond_true, Bool.cond_false, map_add, map_sub, unit, e, mul_one, ArithOp.eval]
  have row (b) : (fun o => ξ (Fin.last s, b, o)) = cond b (code size (C.out ())) one :=
    _root_.funext fun _ => dite_eq_right size.not_gt
  exact ⟨ξ, by rw [universal_eq, row, row, Bool.cond_true, Bool.cond_false, unit, mul_one, read _ size size _ gates]; rfl⟩

/-- The counting condition of Proposition 8.1 holds for `D` of order `(n + s)³`. -/
private theorem few_monomials {n D : ℕ} (le : D ≤ 16 * (n + s + 2) ^ 3) (ge : 16 * (n + s + 2) ^ 3 ≤ D + 1) :
    (4 ^ (s + 1) * D + 1) ^ ((s + 1) * (2 * (n + (1 + s)))) < 2 ^ D := by
  have gates : s + 2 ≤ n + s + 2 := by omega
  have wires : n + (1 + s) ≤ n + s + 2 := by omega
  generalize n + s + 2 = t at *
  have base : 4 ^ (s + 1) * D < 2 ^ (7 * t) :=
    calc 4 ^ (s + 1) * D ≤ (2 ^ 2) ^ (s + 1) * (2 ^ 4 * (2 ^ t) ^ 3) :=
          Nat.mul_le_mul_left _ (le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3)))
      _ < _ := by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; exact Nat.pow_lt_pow_right (by omega) (by omega)
  have count : 7 * t * ((s + 1) * (2 * (n + (1 + s)))) ≤ 14 * t ^ 3 :=
    calc _ ≤ 7 * t * (t * (2 * t)) := by gcongr; omega
      _ = _ := by ring
  have := Nat.one_le_pow 3 t (by omega)
  exact (Nat.pow_le_pow_left base _).trans_lt (pow_mul 2 _ _ ▸ Nat.pow_lt_pow_right (by omega) (by omega))

/-- **Circuits of size `s` with any inputs `x` are excluded,** in any space with enough monomials. -/
theorem excludes_circuits [Infinite F] {ι κ : Type} [AddMonoid ι] [Fintype κ] (x : σ → AddMonoidAlgebra F ι)
    {W : Set (AddMonoidAlgebra F ι)} {index : κ → ι} (injective : index.Injective)
    (spans : ∀ c : κ → F, ∑ i, .single (index i) (c i) ∈ W) (room : 16 * (Fintype.card σ + s + 2) ^ 3 < Fintype.card κ)
    {a : ℕ} {δ : ℝ} (ha : 1 ≤ a) (hδ : 0 < δ) (hδ' : δ < 1)
    (beyond : 16 * (Fintype.card σ + s + 2) ^ 3 < a ∨ (16 * (Fintype.card σ + s + 2) ^ 3 : ℕ) < 1 / δ) :
    Excludes a δ W fun f => ∃ C : ArithCircuit F σ Unit, (C.size : ℝ) ≤ s ∧ C.eval x () = f :=
  excludes_of_few_parameters injective spans (isPolyMap_universal x (Fin.last s))
    (fun _ ⟨C, size, output⟩ => output ▸ exists_universal_eq x C (Nat.cast_le.1 size)) (by positivity) room
    (fun _ le ge => by simpa using few_monomials le ge) ha hδ hδ' beyond

theorem size_must_grow : Statements.SizeMustGrow := by
  intro F _ _ n d s a δ ⟨_, _, ha, hδ, hδ'⟩ _ room beyond
  exact excludes_circuits (s := s) (X (R := F)) Subtype.val_injective sum_single_mem_forms
    (by rwa [Fintype.card_coe, card_monomialsOfDegree, Fintype.card_fin]) ha hδ hδ' (by rwa [Fintype.card_fin])

/-- There are fewer multiples of outputs of the universal circuit than forms. So the matrix of `finite_fields_sharp`, applied
to the coefficients of degree `d`, separates some form from all polynomials with small circuits. -/
theorem exists_sharp_matrix [Fintype F] {n d a : ℕ} (ha : 1 ≤ a) (hq : a < Fintype.card F)
    (room : 2 * (n + s + 2) ^ 2 < (n + d - 1).choose d) :
    ∃ (h : ℕ) (index : Fin h → Fin n →₀ ℕ) (N : PolyMatrix F (Fin h) a), N.rank (0 : Fin h → F) = 0 ∧ ∃ target ∈ forms n d F,
      0 < N.rank (fun i => target.coeff (index i)) ∧ ∀ f : MvPolynomial (Fin n) F, HasCircuit s f →
        N.rank (fun i => f.coeff (index i)) ≤ (1 - a / Fintype.card F : ℝ) * N.rank fun i => target.coeff (index i) := by
  classical
  let monomials : Fin ((n + d - 1).choose d) ≃ monomialsOfDegree (Fin n) d :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, card_monomialsOfDegree]; simp)
  let coordinates (f : MvPolynomial (Fin n) F) (i) : F := f.coeff (monomials i).1
  obtain ⟨c, hard⟩ : ∃ c, ∀ p : F × (_ → F), p.1 • coordinates (universal X p.2 (Fin.last s)) ≠ c := by
    by_contra! all
    have := Fintype.card_le_of_surjective _ all
    have count : (s + 1) * (2 * (n + (1 + s))) + 1 < (n + d - 1).choose d := lt_of_le_of_lt (by nlinarith) room
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_unit, ← pow_succ'] at this
    exact this.not_gt (Nat.pow_lt_pow_right Fintype.one_lt_card count)
  obtain ⟨N, pos, full, zero, drop⟩ := finite_fields_sharp F _ a c ha hq fun e => hard (0, 0) (by simp [e])
  have target : coordinates (ofCoefficients _ (c ∘ monomials.symm)) = c :=
    _root_.funext fun i => (coeff_ofCoefficients _ _).trans (by simp)
  have full' := (congrArg N.rank target).trans full
  refine ⟨_, fun i => (monomials i).1, N, zero, ofCoefficients _ (c ∘ monomials.symm), ?_, full' ▸ pos,
    fun f ⟨C, size, output⟩ => ?_⟩
  · rw [ofCoefficients, LinearMap.sum_apply]
    exact sum_single_mem_forms _
  obtain ⟨ξ, hξ⟩ := exists_universal_eq (X (R := F)) C (Nat.cast_le.1 size)
  change N.rank (coordinates f) ≤ _ * (N.rank (coordinates _) : ℝ)
  rw [full']
  by_cases vanishes : coordinates f = 0
  · rw [vanishes, zero, Nat.cast_zero]
    exact mul_nonneg (sub_nonneg.2 (div_le_one_of_le₀ (Nat.cast_le.2 hq.le) (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
  refine drop _ fun t e => ?_
  have ne : t ≠ 0 := by rintro rfl; exact vanishes (by simpa using e)
  exact hard (t⁻¹, ξ) (by simp [hξ, output, e, ne])

theorem finite_fields_sharp_for_circuits : Statements.FiniteFieldsSharpForCircuits := by
  intro F _ _ n d s a δ ha hq hδ room
  obtain ⟨_, index, N, -, target, form, pos, drop⟩ := exists_sharp_matrix ha hq room
  let N' : PolyMatrix F (Fin n →₀ ℕ) a :=
    ⟨_, _, N.entries.map (rename index), fun i j => (totalDegree_rename_le _ _).trans (N.degree_le i j)⟩
  have rank (f : MvPolynomial (Fin n) F) : N'.rank (AddMonoidAlgebra.coeff f) = N.rank fun i => f.coeff (index i) :=
    congrArg Matrix.rank (Matrix.ext fun i j => aeval_rename _ _ _)
  refine ⟨N', target, form, fun f _ easy => ?_⟩
  rw [rank, rank]
  exact (drop f easy).trans_lt (mul_lt_mul_of_pos_right (by linarith) (Nat.cast_pos.2 pos))

end RankBarrier
