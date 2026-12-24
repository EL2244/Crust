import ShiftConjugacy.Statements
import ShiftConjugacy.Williams
import ShiftConjugacy.Completeness
import ShiftConjugacy.Algorithm.ComputingClasses
/-!
# The criterion (Theorem 3.1)

For matrices, `Obstruction` shows that a conjugacy has class 0, and `Completeness` shows the converse. Here the two are
put together for isomorphisms of dimension modules.
-/
namespace ShiftConjugacy
open Matrix Finset
variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
variable {A : Matrix ι ι ℕ} {B : Matrix κ κ ℕ} {C : Matrix μ μ ℕ} {R : Matrix ι κ ℤ} {a : ℕ} {φ : ModuleIso A B}

/-- The dimension module determines the orbit counts. -/
theorem orbitCount_eq_of_iso (φ : ModuleIso A B) : orbitCount A = orbitCount B :=
  let ⟨_, _, _, e⟩ := exists_matrix_of_iso φ; e.orbits_eq (nonneg_toInt A) (nonneg_toInt B)

/-- The class of an isomorphism is that of the residues of one of its matrices. -/
noncomputable def ob (o : ℕ → ℕ) (φ : ModuleIso A B) : Ob o :=
  Ob.mk o (residue (toInt A) (toInt B) (exists_matrix_of_iso φ).choose)

/-- Any other matrix gives the same class, because they differ by powers of A, which come from the shift map. -/
theorem HasMatrix.ob_eq (h : HasMatrix φ R a) (hA : InfiniteMixing A) (e : IsEquivalence (toInt A) (toInt B) R) :
    ob (orbitCount A) φ = Ob.mk _ (residue (toInt A) (toInt B) R) := by
  obtain ⟨b, h', e'⟩ := (exists_matrix_of_iso φ).choose_spec
  obtain ⟨i, j, same⟩ := h'.eq_up_to_powers h e'.AR e.AR
  have mixing := (mixing_toInt A).2 hA
  rw [ob, ← orbits_toInt, ← ob_pow_mul mixing e' i, same, ob_pow_mul mixing e j]

/-- **Classes add under composition.** -/
theorem ob_trans (hA : InfiniteMixing A) (φ : ModuleIso A B) (ψ : ModuleIso B C) :
    ob (orbitCount A) (φ.trans ψ) = ob (orbitCount A) φ + ob (orbitCount A) ψ := by
  obtain ⟨a, h, e⟩ := (exists_matrix_of_iso φ).choose_spec
  obtain ⟨b, h', e'⟩ := (exists_matrix_of_iso ψ).choose_spec
  rw [(h.trans h').ob_eq hA (e.trans e'), residue_mul e e', Ob.mk_add, ob, ob]

/-- **An order isomorphism is realizable if and only if its class is 0.** -/
theorem realizable_iff_ob_eq_zero (hA : InfiniteMixing A) (hB : InfiniteMixing B) (order : IsOrderIso φ) :
    Realizable φ ↔ ob (orbitCount A) φ = 0 := by
  obtain ⟨R, a, h, e⟩ := order.exists_matrix
  rw [h.realizable_iff e.isEquivalence.AR, h.ob_eq hA e.isEquivalence, ← orbits_toInt]
  rw [← mixing_toInt] at hA hB
  exact ⟨ob_eq_zero_of_realizable hA e.isEquivalence, realizable_of_ob_eq_zero hA hB e⟩

/-- The inputs on which the algorithm has to halt: a mixing A, a matrix B, and tables that represent an isomorphism. -/
abbrev IsoData := {x : (Σ n, Mat n) × (Σ m, Mat m) × List (List (List ℤ)) //
  InfiniteMixing x.1.2 ∧ ∃ φ : ModuleIso x.1.2 x.2.1.2, Represents (x.2.2.map (tableMatrix _ _)) φ}

open Complexity Algorithm in
/-- **The class is computable.** -/
theorem exists_residue_algorithm : ∃ program : _ →. List ℕ, Partrec program ∧
    ∀ {n m : ℕ} {A : Mat n} {B : Mat m} (φ : ModuleIso A B) (R), InfiniteMixing A → Represents R φ →
      ∃ residues ∈ program (isoInput A B R), (∀ k : Missing (orbitCount A), k.1 < residues.length) ∧
        ob (orbitCount A) φ = Ob.mk _ fun k => residues.getD k 0 := by
  have hn : CTime enc fun x : IsoData => x.1.1.1 := by computable
  have hm : CTime enc fun x : IsoData => x.1.2.1.1 := by computable
  have hA : CTime enc fun x : IsoData => x.1.1.2 := by computable
  have hB : CTime enc fun x : IsoData => x.1.2.1.2 := by computable
  have hR : CTime enc fun x : IsoData => x.1.2.2.map fun T => tableMatrix x.1.1.1 x.1.2.1.1 T := by computable
  obtain ⟨residues, computable, spec⟩ := exists_residue_program
    (mixing := fun x : IsoData => (mixing_toInt _).2 x.2.1)
    (iso := fun x => x.2.2.elim fun _ represents => represents.hasMatrix.exists_equivalence)
    hn hm (computable_toInt hn hA) (computable_toInt hm hB) (computable_integerForm hn hm (computable_toInt hm hB) hR)
  obtain ⟨program, partrec, prints⟩ : ComputableFrom (fun x : IsoData => x.1) residues :=
    computableFrom_iff_ctime.2 computable.ctime
  have correct (x : IsoData) (φ : ModuleIso x.1.1.2 x.1.2.1.2) (hR : Represents (x.1.2.2.map (tableMatrix _ _)) φ) :
      ob (orbitCount x.1.1.2) φ = Ob.mk _ fun k => (residues x).getD k 0 := by
    obtain ⟨-, k, e, same⟩ := spec x
    rw [(hR.hasMatrix.delay k).ob_eq x.2.1 e, ← orbits_toInt]
    exact same
  refine ⟨program, partrec, fun {n m A B} φ R hA hR => ?_⟩
  replace hR : Represents ((isoInput A B R).2.2.map (tableMatrix n m)) φ := by
    simpa [isoInput, Function.comp_def, tableMatrix_ofFn] using hR
  let x : IsoData := ⟨isoInput A B R, hA, φ, hR⟩
  exact ⟨_, prints x, fun k => (spec x).1 ⟨k.1, by rw [orbits_toInt]; exact k.2⟩, correct x φ hR⟩

end ShiftConjugacy
