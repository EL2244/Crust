import RigidMatrices.Claims.Setting
import RigidMatrices.RankCode.Factorization
import Shared.Algebra.Codes.GilbertVarshamov

/-!
# A curve gives tables

We list one function for each level, jet and value that occur, take parity checks of the four codes, and lift the sparse
factors of the fixed matrices entry by entry.
-/

noncomputable section

namespace RigidMatrices

open Claims Finset PowerSeries RankCode

variable {K L : Type} [Field K] [Field L] {σ : CurveShape} {M n : ℕ}

/-- The field of values may be replaced by an isomorphic one. -/
theorem CurveLaws.transport {L' : Type} [Field L'] (X : CurveLaws K σ n L) (e : L' ≃+* L) :
    Nonempty (CurveLaws K σ n L') := by
  have back {p : L → Prop} : (∃ y, p (e y)) ↔ ∃ y, p y := e.surjective.exists.symm
  exact ⟨{
    IsFunction := fun j f y => X.IsFunction j f (e y)
    zero := fun j => (map_zero e).symm ▸ X.zero j
    const := fun a => back.2 (X.const a)
    sub := fun h h' => by simpa only [map_sub] using X.sub h h'
    mul := fun h h' => by simpa only [map_mul] using X.mul h h'
    shift := X.shift
    one := back.2 X.one
    unique := fun h zero => e.injective ((X.unique h zero).trans (map_zero e).symm)
    injective := fun h => X.injective (map_zero e ▸ h)
    interpolate := fun α => let ⟨f, y, h⟩ := X.interpolate α; ⟨f, e.symm y, by rwa [e.apply_symm_apply]⟩
    interpolate_value := fun α y => X.interpolate_value α (e y)
    mix := X.mix
    merge := fun x => by simpa only [exists_and_right, back] using X.merge x }⟩

/-! ## The list of functions -/

namespace CurveLaws

/-- Some function has the leading coefficient 1 and the value 0. Times powers of `1 / X`, it has every higher level. -/
theorem exists_unit (curve : CurveLaws K σ n L) :
    ∃ unit, coeff 0 unit = 1 ∧ ∀ j, σ.full ≤ j → curve.IsFunction j unit 0 := by
  obtain ⟨unit, vanishes, leading⟩ := curve.interpolate_value 1 0
  refine ⟨unit, leading, fun j high => ?_⟩
  induction j, high using Nat.le_induction with
  | base => exact vanishes
  | succ j _ ih => simpa using curve.mul ih curve.one.choose_spec

/-- The list holds only functions of the curve, and one for each level, jet and value that occur. -/
structure Lists (curve : CurveLaws K σ n L) (list : FunctionList K M n L) : Prop where
  real : ∀ i, curve.IsFunction (list.level i) (list.series i) (list.value i)
  listed : ∀ {j f y}, curve.IsFunction j f y → j ≤ M → list.IsJet j M f y

theorem exists_lists [Fintype K] [Fintype L] (curve : CurveLaws K σ n L) (M : ℕ) : ∃ list : FunctionList K M n L,
    curve.Lists list ∧ list.count ≤ (M + 1) * ((Fintype.card K ^ n) ^ M * Fintype.card L) := by
  classical
  let Entry := {e : Fin (M + 1) × (Fin M → Fin n → K) × L //
    ∃ f, curve.IsFunction e.1 f e.2.2 ∧ ∀ k : Fin M, coeff k f = e.2.1 k}
  let entry := (Fintype.equivFin Entry).symm
  refine ⟨⟨_, fun i => (entry i).1.1, fun i => (entry i).2.choose, fun i => (entry i).1.2.2⟩,
    ⟨fun i => (entry i).2.choose_spec.1, fun {j f y} h le => ?_⟩, (Fintype.card_subtype_le _).trans (by simp)⟩
  obtain ⟨i, hi⟩ := entry.surjective ⟨(⟨j, by omega⟩, fun k => coeff k f, y), f, h, fun _ => rfl⟩
  exact ⟨le_rfl, i, congrArg (·.1.1.1) hi, congrArg (·.1.2.2) hi,
    fun k hk => ((entry i).2.choose_spec.2 ⟨k, hk⟩).trans (congrArg (·.1.2.1 ⟨k, hk⟩) hi)⟩

variable {curve : CurveLaws K σ n L} {list : FunctionList K M n L} (h : curve.Lists list)
include h

/-- The jets of the list are the jets of the curve. -/
theorem Lists.isJet_iff {j μ : ℕ} {f : Series K n} {y : L} (hj : j ≤ M) (hμ : μ ≤ M) :
    list.IsJet j μ f y ↔ ∃ g, curve.IsFunction j g y ∧ Agree μ g f :=
  ⟨fun ⟨_, i, level, value, same⟩ => ⟨_, level ▸ value ▸ h.real i, same⟩, fun ⟨_, real, same⟩ =>
    ⟨hμ, (h.listed real hj).2.imp fun _ h => ⟨h.1, h.2.1, fun k hk => (h.2.2 k (by omega)).trans (same k hk)⟩⟩⟩

variable (short : σ.level + σ.slack ≤ M) (long : σ.mergedLevel + σ.steps * σ.full + σ.slack ≤ M)
include short long

/-- So batches are merged in the list as on the curve. -/
theorem Lists.merge (x : Fin σ.batch → Fin (σ.level + σ.slack) → Fin n → K) :
    (∀ l, ∃ y, list.IsJet σ.level (σ.level + σ.slack) (ofJet (x l)) y) ↔
      ∀ i : Fin σ.merged, ∃ y, list.IsJet σ.mergedLevel (σ.mergedLevel + σ.steps * σ.full + σ.slack)
        (∑ l, ∑ k, C (x l k) * ofJet fun a : Fin M => coeff a (curve.mix i l k)) y := by
  have merge := curve.merge fun l => if h : l < σ.batch then ofJet (x ⟨l, h⟩) else 0
  simp only [Nat.forall_lt_iff_fin, sum_range, Fin.is_lt, dite_true, coeff_ofJet_val,
    exists_comm (α := Series K n) (β := L)] at merge
  simp only [h.isJet_iff (show σ.level ≤ M by omega) short, h.isJet_iff (show σ.mergedLevel ≤ M by omega) long]
  refine merge.trans (forall_congr' fun i => exists₂_congr fun g y => and_congr_right' (forall₂_congr fun a ha => ?_))
  exact Eq.congr_right
    (agree_sum (fun l _ => agree_sum fun k _ => agree_mul (fun _ _ => rfl) (agree_ofJet _ long)) a ha).symm

/-- The list inherits all the laws of the curve. -/
theorem Lists.lawful : ∃ unit mix, list.Lawful σ unit mix := by
  have := σ.slack_pos
  have : σ.level = σ.full + 2 * σ.slack := rfl
  obtain ⟨unit, leading, vanishes⟩ := curve.exists_unit
  exact ⟨fun k => coeff k unit, _, {
    zero j := h.listed (curve.zero j)
    sub i i' same := h.listed (curve.sub (h.real i) (same ▸ h.real i')) (by omega)
    mul i i' := h.listed (curve.mul (h.real i) (h.real i'))
    raise i := h.listed (by rw [pow_one]; exact curve.shift.2 (h.real i))
    lower i pos zero := by
      refine h.listed (curve.shift.1 ?_) (by omega)
      rw [Nat.sub_add_cancel pos, ← pow_one X, X_pow_mul_drop fun k hk => Nat.lt_one_iff.1 hk ▸ zero]
      exact h.real i
    unique i level := curve.unique (level ▸ h.real i)
    injective i level value k _ := by
      rw [curve.injective (f := list.series i) (by simpa only [level, value] using h.real i), map_zero]
    interpolate α :=
      have ⟨_, _, real, leading⟩ := curve.interpolate α
      (h.listed real (by omega)).2.imp fun _ h => ⟨h.1, (h.2.2 0 (by omega)).trans leading⟩
    onto y :=
      have ⟨_, real, _⟩ := curve.interpolate_value 0 y
      (h.listed real (by omega)).2.imp fun _ h => ⟨h.1, h.2.1⟩
    unit_leading := (agree_ofJet unit le_rfl 0 (by omega)).trans leading
    unit_value j le high :=
      (h.isJet_iff le le_rfl).2 ⟨unit, vanishes j high, fun k hk => (agree_ofJet unit le_rfl k hk).symm⟩
    merge := h.merge short long }⟩

end CurveLaws

/-- The large field has at least `|K| ^ n` elements. -/
theorem CurveLaws.card_le [Fintype K] [Fintype L] (curve : CurveLaws K σ n L) :
    Fintype.card K ^ n ≤ Fintype.card L := by
  obtain ⟨list, lists, -⟩ := curve.exists_lists (σ.level + σ.slack + (σ.mergedLevel + σ.steps * σ.full + σ.slack))
  obtain ⟨unit, mix, laws⟩ := lists.lawful (by omega) (by omega)
  exact Jets.card_le ⟨list, unit, mix, laws⟩ (by have := σ.slack_pos; omega)

/-! ## The tables -/

namespace Claims

/-- Every value has a jet, and we take the jet zero for the value zero, so that lifting keeps a matrix sparse. -/
theorem Jets.exists_lift (J : Jets K σ M n L) (y : L) :
    ∃ x : Fin M → Fin n → K, IsJet J σ.full M (ofJet x) y ∧ (y = 0 → x = 0) := by
  obtain ⟨f, h⟩ := IsJet.exists_series J y
  obtain rfl | ne := eq_or_ne y 0
  · exact ⟨0, (IsJet.zero h.level_le le_rfl).congr fun k _ => by simp [coeff_ofJet], fun _ => rfl⟩
  · exact ⟨_, (IsJet.congr_iff (agree_ofJet f le_rfl)).2 h, (absurd · ne)⟩

/-- Every linear code has a square matrix of parity checks. -/
theorem exists_parity_check {ι : Type} [Fintype ι] (V : Submodule K (ι → K)) :
    ∃ check : ι → ι → K, ∀ x, (∀ r, ∑ i, check r i * x i = 0) ↔ x ∈ V := by
  classical
  obtain ⟨H, rfl⟩ := LinearCode.exists_parityCheck_of_le V (Nat.le_add_left _ _)
  let e := Fintype.equivFin ι
  exact ⟨fun r => H (e r), fun x => (e.forall_congr_right (q := fun r => H.mulVec x r = 0)).trans funext_iff.symm⟩

/-- If the constants are functions, then the jets of a given level form a linear code. So do those with value zero. -/
theorem Jets.exists_check (J : Jets K σ M n L) (scalars : ∀ a : K, ∃ y, IsJet J 0 M (C fun _ => a) y) {j μ : ℕ}
    (hj : j ≤ M) (hμ : μ ≤ M) (vanishing : Prop) : ∃ check : Fin M × Fin n → Fin M × Fin n → K, ∀ x : Fin M × Fin n → K,
      (∀ r, ∑ i, check r i * x i = 0) ↔ ∃ y, IsJet J j μ (ofJet fun k P => x (k, P)) y ∧ (vanishing → y = 0) :=
  exists_parity_check {
    carrier := {x | ∃ y, IsJet J j μ (ofJet fun k P => x (k, P)) y ∧ (vanishing → y = 0)}
    zero_mem' := ⟨0, (IsJet.zero hj hμ).congr fun k _ => by simp [coeff_ofJet, ← Pi.zero_def], fun _ => rfl⟩
    add_mem' := fun ⟨y, h, zero⟩ ⟨y', h', zero'⟩ => by
      refine ⟨y + y', (h.add h').congr fun k hk => ?_, fun e => by rw [zero e, zero' e, add_zero]⟩
      simp only [map_add, coeff_ofJet_val _ ⟨k, hk.trans_le hμ⟩]
      rfl
    smul_mem' := fun a x ⟨y, h, zero⟩ => by
      obtain ⟨z, const⟩ := scalars a
      refine ⟨y * z, (h.mul (const.mono hμ) hj).congr fun k hk => ?_, fun e => by rw [zero e, zero_mul]⟩
      simp only [coeff_mul_C, coeff_ofJet_val _ ⟨k, hk.trans_le hμ⟩]
      exact mul_comm _ _ }

variable [Fintype K] [Fintype L]

/-- Each block of a fixed matrix is again a scaled Vandermonde matrix, so it has sparse factors. -/
theorem exists_factors {G : Grid} {s J : ℕ} (c : Code G (s ^ J) L) (pos : 1 ≤ s) (large : 2 * s ≤ Fintype.card L)
    (which : Fin 4) (a b : ℕ) : ∃ factor : (Fin J → Bool) → Fin (2 * J + 3) → Square (s ^ J) L,
      (∀ ε i, Sparse s (factor ε i)) ∧ block (s ^ J) (c.fixed which) a b = ∑ ε, (List.ofFn (factor ε)).prod := by
  obtain ⟨η, ne, p, q, fixed⟩ : ∃ η ≠ 0, ∃ p q, c.fixed which = scaledVandermonde η p q := match which with
    | 0 => ⟨_, c.laws.ne_zero, _, _, rfl⟩
    | 1 => ⟨_, inv_ne_zero c.laws.ne_zero, _, _, rfl⟩
    | 2 | 3 => ⟨_, pow_ne_zero _ c.laws.ne_zero, _, _, rfl⟩
  obtain ⟨term, products, sum⟩ := exists_sparse_factorization (J := J) pos large ne
    (fun u => p (a * s ^ J + u) * η ^ ((a * s ^ J + u) * (b * s ^ J))) fun v => η ^ (a * s ^ J * v) * q (b * s ^ J + v)
  choose factor product using fun ε => Set.mem_pow.1 (products ε)
  refine ⟨fun ε i => factor ε i, fun ε i => (factor ε i).2, Matrix.ext fun u v => ?_⟩
  simp only [product, sum, fixed, block_apply, scaledVandermonde_apply]
  ring

/-- **A curve whose field of values is large enough gives a setting, with sparse matrices in the tables.** -/
theorem exists_setting {κ : Constants K} (curve : CurveLaws K κ.σ n L) {s : ℕ} (pos : 0 < s)
    (large : 2 * s + κ.grid.rows * s ^ κ.digits ≤ Fintype.card L) :
    ∃ (T : Tables K κ.format (s ^ κ.digits) n) (S : Setting κ T L), (∀ c, Sparse s (T.const c)) ∧
      S.jets.count ≤ (κ.length + 1) * ((Fintype.card K ^ n) ^ κ.length * Fintype.card L) := by
  have sizes := κ.sizes
  obtain ⟨list, lists, count⟩ := curve.exists_lists κ.length
  obtain ⟨unit, mix, laws⟩ := lists.lawful (by omega) κ.merged_le
  let J : Jets K κ.σ κ.length n L := ⟨list, unit, mix, laws⟩
  obtain ⟨code⟩ := exists_code (G := κ.grid) (L := L) (Nat.pow_pos (n := κ.digits) pos) (by omega)
  choose factor sparse blocks using fun b : κ.Block => exists_factors code pos (by omega) b.1 b.2.1 b.2.2
  choose lift value zero using J.exists_lift
  have scalars (a : K) := (curve.const a).imp fun _ h => lists.listed h (Nat.zero_le _)
  choose check words using fun c => J.exists_check scalars (κ.codeLevel_le c) (κ.codePrecision_le c) (c = .vanishing)
  let const : κ.Name × Fin κ.length → Square (s ^ κ.digits) (Fin n → K)
    | (.inl name, k) => .diagonal fun _ => J.scalar name k
    | (.inr none, k) => (Matrix.diagonal fun _ => code.γ).map (lift · k)
    | (.inr (some f), k) => (factor f.1 f.2.1 f.2.2).map (lift · k)
  refine ⟨⟨check, fun c => const (κ.index.symm c)⟩, ⟨J, code, fun f => factor f.1 f.2.1 f.2.2,
    fun c x => words c fun i => x i.1 i.2, ?_, ?_, fun f => ?_, blocks⟩, fun c => ?_, count⟩
  · simp only [Equiv.symm_apply_apply, const, implies_true]
  · simp only [stored, Equiv.symm_apply_apply]
    exact fun u v => value _
  · simp only [stored, Equiv.symm_apply_apply]
    exact fun u v => value _
  · exact show Sparse s (const _) from match κ.index.symm c with
      | (.inl _, _) => (Sparse.diagonal _).mono pos
      | (.inr none, k) => ((Sparse.diagonal _).mono pos).of_support fun _ _ h => congrFun (zero _ h) k
      | (.inr (some _), k) => (sparse ..).of_support fun _ _ h => congrFun (zero _ h) k

end Claims

end RigidMatrices
