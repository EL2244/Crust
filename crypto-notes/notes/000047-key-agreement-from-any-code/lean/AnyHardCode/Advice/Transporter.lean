import AnyHardCode.Advice.QuasiPolynomial
import AnyHardCode.Advice.Wreath
import AnyHardCode.Codes.Time
import Shared.Cryptography.Efficient
import Shared.Cryptography.Spaces

/-! # Codes meet the hypotheses of Theorem 11.2

To find an element of a solvable group `H` that takes `x` to `y`, apply Luks's algorithm to `H ≀ Z₂` and the subspace `x ⊕ y`,
and read a mask off the generators that it returns. `Wreath.lean` shows that this is correct. Here we count the gates. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Cryptography Filter LinearCode Shared
open scoped RightActions

variable {F : Type} [Field F] [Bits F] {n g : ℕ}

/-- An object is one string, so a code is written as its reduced echelon form. -/
scoped instance : Bits (Code F n) := .comap Submodule.rows

scoped instance [Faithful F] : Faithful (Code F n) := ⟨(Faithful.inj (α := Fin n → Fin n → F)).comp Submodule.rows_injective⟩

omit [Bits F] in
theorem ofGenerator_rows (x : Code F n) : ofGenerator (.of x.rows) = x := x.span_rows

/-! ## What takes no gates -/

@[fun_prop] theorem isProj_rows : IsProj fun x : Code F n => x.rows := IsProj.id (α := Code F n)

theorem isProj_toMatrix : IsProj fun h : Mon F n => Mon.toMatrix h := IsProj.id (α := Mon F n)

@[fun_prop] theorem isProj_diagonal {X : Type} [Bits X] {a d : X → Mat F n} (ha : IsProj a) (hd : IsProj d) :
    IsProj fun x => ofBlocks (a x) 0 0 (d x) :=
  .submatrix (f := fun x => .fromBlocks (a x) 0 0 (d x)) _ _ <| IsProj.sumElim
    (.pi fun i => .sumElim ((IsProj.apply i).comp ha) (.const 0)) (.pi fun i => .sumElim (.const 0) ((IsProj.apply i).comp hd))

@[fun_prop] theorem isProj_wreathGenerators : IsProj fun γ : Fin g → Mon F n => wreathGenerators γ :=
  .pi <| Fin.cases (IsProj.const (ofBlocks 0 1 1 0 : Mat F (n + n))) fun i =>
    isProj_diagonal (isProj_toMatrix.comp (.apply i)) (.const 1)

theorem isProj_corners : IsProj fun (κ : Fin g → GL (Fin (n + n)) F) j => corner (κ j) :=
  .pi fun j => .submatrix _ _ (.submatrix _ _ (IsProj.apply (δ := fun _ => GL (Fin (n + n)) F) j))

/-! ## What takes polynomially many -/

variable (F) [Finite F] [Faithful F]

/-- Multiplying two matrices, and bringing the product to echelon form. -/
theorem polySize_ofGenerator_mul : PolySize fun n (p : Mat F n × Mat F n) => (ofGenerator (p.1 * p.2) : Code F n) := by
  let _ : Coded F := .ofFinite F
  let _ : Coded (Idx F) := .ofFinite _
  have field : PRing enc fun _ : ℕ => F := .const F
  have entries : PSpace enc fun _ : ℕ => F := .const F
  exact Efficient.polySize (f := fun n (p : Mat F n × Mat F n) => (ofGenerator (p.1 * p.2)).rows) (efficient_iff.2 (by ptime))

theorem polySize_ofGenerator : PolySize fun n (x : Mat F n) => (ofGenerator x : Code F n) := by
  simpa using (polySize_ofGenerator_mul F).comp (.of_isProj fun _ => IsProj.id.prodMk (.const 1))

theorem polySize_smul : PolySize fun n (p : Code F n × Mon F n) => p.1 <• p.2 := by
  simpa [Mon.ofGenerator_mul, ofGenerator_rows] using (polySize_ofGenerator_mul F).comp
    (.of_isProj fun _ => (isProj_rows.comp IsProj.id.fst).matrixOf.prodMk (isProj_toMatrix.comp IsProj.id.snd))

theorem polySize_firstMask {g : ℕ → ℕ} (few : PolyBounded g) : PolySize fun n (M : Fin (g n) → Mat F n) => firstMask M := by
  classical
  let _ : Coded F := .ofFinite F
  let _ : Coded (Idx F) := .ofFinite _
  obtain ⟨s, polynomial, size⟩ : PolySize fun n (M : Fin (g n) → Mat F n) => (List.ofFn M).find? (IsMask ·) :=
    .of_advice g (pbound_of_polyBounded (by simp only [size_enc_nat]; fun_prop)) fun e _ _ =>
      have field : PRing e fun _ => F := .const F
      have entries : PSpace e fun _ => F := .const F
      ⟨by ptime, by ptime, by ptime⟩
  refine ⟨s, polynomial, fun n => hasCirc_bits.1 ((hasCirc_bits.2 (size n)).congr fun M => ?_)⟩
  simp only [← map_firstMask]
  cases firstMask M <;> rfl

/-- **The transporter for codes.** -/
theorem exists_transporter (luks : Luks) {g : ℕ → ℕ} (few : PolyBounded g) :
    ∃ f : ∀ n, (Fin (g n) → Mon F n) × Code F n × Code F n → Option (Mon F n), PolySize f ∧
      ∀ n ≠ 0, ∀ γ x y, Group.IsSolvable (generated γ) → Answers (generated γ) x y (f n (γ, x, y)) := by
  obtain ⟨c, luks⟩ := luks F
  choose stabilizer size generates using fun n => luks (n + n) (g n + 1)
  refine ⟨fun n (γ, x, y) => firstMask fun j =>
    corner (stabilizer n (wreathGenerators γ, ofBlocks (.of x.rows) 0 0 (.of y.rows)) j), ?size, ?correct⟩
  case size =>
    have polynomial : PolySize stabilizer := ⟨_, by fun_prop, size⟩
    exact (polySize_firstMask F (by fun_prop)).comp <| (PolySize.of_isProj fun _ => isProj_corners).comp <|
      polynomial.comp (.of_isProj fun _ => by fun_prop)
  case correct =>
    intro n pos γ x y solvable
    have : NeZero n := ⟨pos⟩
    have generates := generates n (wreathGenerators γ) (ofBlocks (.of x.rows) 0 0 (.of y.rows))
    rw [generated_wreathGenerators] at generates
    simpa only [ofGenerator_rows] using answers_firstMask
      (generates (range_wreath_le _) (Group.isSolvable_of_surjective (wreath _).rangeRestrict_surjective))

/-- By Luks's algorithm, the action of the masks on codes is efficient. -/
theorem codes_efficient (luks : Luks) : ∃ b, ∀ᶠ n in atTop, EfficientAction (Mon F n) (Code F n) (n ^ b) (quasiPoly b n) := by
  obtain ⟨f, ⟨s, _, transporter⟩, answers⟩ := exists_transporter F luks (polyBounded_log_card_mon F)
  obtain ⟨t, _, action⟩ := polySize_smul F
  obtain ⟨b, three, s_le, t_le⟩ :=
    ((eventually_ge_atTop 3).and ((eventually_le_quasiPoly s).and (eventually_le_quasiPoly t))).exists
  use b
  filter_upwards [eventually_ge_atTop 4, eventually_ge_atTop (len F)] with n four long
  refine ⟨?_, (action n).mono (t_le n four), f n, (transporter n).mono (s_le n four), answers n (by omega)⟩
  calc len (Code F n) = n * (n * len F) := by simp [len_comap]
    _ ≤ n ^ 3 := by grw [long, pow_three]
    _ ≤ n ^ b := Nat.pow_le_pow_right (by omega) three

end AnyHardCode.Advice
