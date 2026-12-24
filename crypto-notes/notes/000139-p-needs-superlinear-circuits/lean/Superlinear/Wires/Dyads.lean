import Superlinear.Definitions.Channels
import Shared.Quantum.Mixed.Channels
import Shared.Quantum.Circuits.Wires
import Shared.Quantum.Entropy.Subsystems

/-! # Computing with the matrices `|y⟩⟨z|`

Every state is a combination of the dyads `|y⟩⟨z|`, and channels are linear. So it is enough to know what a channel does
to one dyad. -/

noncomputable section
namespace Superlinear.Wires
open Shared.Quantum Matrix Function Finset

section
variable {A B D : Type}

/-- The matrix `|a⟩⟨b|`. -/
def dyad [DecidableEq A] (a b : A) : Op A := ketbra (ket a) (ket b)

theorem dyad_apply [DecidableEq A] (a b y z : A) : dyad a b y z = if y = a ∧ z = b then 1 else 0 := by
  by_cases hy : y = a <;> by_cases hz : z = b <;> simp [dyad, ketbra_def, ket_def, hy, hz]

variable [Fintype A]

/-- Write `ρ` as a combination of dyads, and replace each `|y⟩⟨z|` by `M y z`. -/
def expand (ρ : Op A) (M : A → A → Op B) : Op B := ∑ y, ∑ z, ρ y z • M y z

theorem expand_apply (ρ : Op A) (M : A → A → Op B) (u v : B) : expand ρ M u v = ∑ y, ∑ z, ρ y z * M y z u v := by
  simp only [expand, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

theorem expand_congr {ρ : Op A} {M N : A → A → Op B} (h : ∀ y z, ρ y z ≠ 0 → M y z = N y z) :
    expand ρ M = expand ρ N :=
  sum_congr rfl fun y _ => sum_congr rfl fun z _ => by
    by_cases zero : ρ y z = 0
    · rw [zero, zero_smul, zero_smul]
    · rw [h y z zero]

theorem dyad_expand [DecidableEq A] (a b : A) (M : A → A → Op B) : expand (dyad a b) M = M a b := by
  ext u v
  simp [expand_apply, dyad_apply, ite_and]

theorem expand_dyad [DecidableEq A] (ρ : Op A) : expand ρ dyad = ρ := by
  ext u v
  simp [expand_apply, dyad_apply, ite_and]

theorem map_expand [Fintype B] {Φ : Op B → Op D} (linear : HasKraus Φ) (ρ : Op A) (M : A → A → Op B) :
    Φ (expand ρ M) = expand ρ fun y z => Φ (M y z) := by
  simp only [expand, linear.map_sum, linear.map_smul]

theorem expand_expand [Fintype B] (ρ : Op A) (M : A → A → Op B) (N : B → B → Op D) :
    expand (expand ρ M) N = expand ρ fun y z => expand (M y z) N := by
  ext c d
  simp only [expand_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  simpa only [Fintype.sum_prod_type] using sum_comm (s := univ) (t := univ)
    (f := fun (b : B × B) (a : A × A) => ρ a.1 a.2 * (M a.1 a.2 b.1 b.2 * N b.1 b.2 c d))

/-- Replace each basis state `y` by `f y`. -/
def relabel [DecidableEq B] (f : A → B) (ρ : Op A) : Op B := expand ρ fun y z => dyad (f y) (f z)

variable [Fintype B] [DecidableEq B]

theorem relabel_relabel [DecidableEq D] (g : B → D) (f : A → B) (ρ : Op A) :
    relabel g (relabel f ρ) = relabel (g ∘ f) ρ := by
  simp only [relabel, expand_expand, dyad_expand, Function.comp_apply]

variable [DecidableEq A]

theorem isDensity_relabel {f : A → B} (injective : Injective f) {ρ : Op A} (density : IsDensity ρ) :
    IsDensity (relabel f ρ) := by
  have conj := map_expand (hasKraus_conj (basisMap f)) ρ dyad
  simp only [expand_dyad] at conj
  simp only [dyad, conj_ketbra, basisMap_mulVec_ket] at conj
  exact (conj ▸ density.conj (isIsometry_basisMap injective) :)

/-- A channel can turn the basis state `a` into `f a` and discard `g a`, provided that the two together determine
`a`. -/
theorem exists_classical_channel [Fintype D] (f : A → B) (g : A → D)
    (determine : ∀ a b, f a = f b → g a = g b → a = b) :
    ∃ Φ : Op A → Op B, IsChannel Φ ∧ ∀ a b, g a = g b → Φ (dyad a b) = dyad (f a) (f b) := by
  classical
  refine ⟨reduce f g, (isChannel_kraus (sum_reduceKraus determine)).congr fun ρ => (reduce_eq_sum f g ρ).symm,
    fun a b same => ?_⟩
  ext u v
  rw [reduce_apply, Fintype.sum_eq_single a fun y other => by simp [dyad_apply, other],
    Fintype.sum_eq_single b fun z other => by simp [dyad_apply, other]]
  simp [dyad_apply, same, eq_comm]

end

/-! ## Registers of qubits -/

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

theorem inputDensity_eq_relabel (x : ι → Bool) (advice : Op (κ → Bool)) :
    inputDensity x advice = relabel (Sum.elim x) advice := by
  have split (y : ι ⊕ κ → Bool) (u) : y = Sum.elim x u ↔ y ∘ .inl = x ∧ y ∘ .inr = u := by simp [funext_iff]
  ext y z
  by_cases hy : y ∘ .inl = x <;> by_cases hz : z ∘ .inl = x <;>
    simp [relabel, expand_apply, dyad_apply, inputDensity, ket_def, split, hy, hz, ite_and]

/-- Two strings agree outside the places `w`. -/
def AgreeOutside (w : κ ↪ ι) (y a : ι → Bool) : Prop := ∀ i, i ∉ Set.range w → y i = a i

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem overwrite_eq_iff (w : κ ↪ ι) (u : κ → Bool) (y a : ι → Bool) :
    overwrite w u y = a ↔ AgreeOutside w y a ∧ u = a ∘ w := by
  rw [eq_comm, eq_overwrite_iff]
  simp only [AgreeOutside, eq_comm]

/-- The dyad `|a⟩⟨b|`, with the matrix `σ` written over its qubits `w`. -/
def written (w : κ ↪ ι) (σ : Op (κ → Bool)) (a b : ι → Bool) : Op (ι → Bool) :=
  expand σ fun p q => dyad (overwrite w p a) (overwrite w q b)

open Classical in
theorem written_apply (w : κ ↪ ι) (σ : Op (κ → Bool)) (a b y z : ι → Bool) :
    written w σ a b y z = if AgreeOutside w y a ∧ AgreeOutside w z b then σ (y ∘ w) (z ∘ w) else 0 := by
  have split (y a : ι → Bool) (p) : y = overwrite w p a ↔ AgreeOutside w y a ∧ y ∘ w = p := eq_overwrite_iff ..
  by_cases hy : AgreeOutside w y a <;> by_cases hz : AgreeOutside w z b <;>
    simp [written, expand_apply, dyad_apply, split, hy, hz, ite_and]

theorem onQubits_dyad (w : κ ↪ ι) {Φ : Op (κ → Bool) → Op (κ → Bool)} (channel : IsChannel Φ) (a b : ι → Bool) :
    onQubits w Φ (dyad a b) = written w (Φ (dyad (a ∘ w) (b ∘ w))) a b := by
  classical
  ext y z
  have block : (of fun u v => dyad a b (extend w u y) (extend w v z)) =
      if AgreeOutside w y a ∧ AgreeOutside w z b then dyad (a ∘ w) (b ∘ w) else 0 := by
    ext u v
    change dyad a b (overwrite w u y) (overwrite w v z) = _
    by_cases hy : AgreeOutside w y a <;> by_cases hz : AgreeOutside w z b <;>
      simp [dyad_apply, overwrite_eq_iff, hy, hz]
  rw [written_apply, onQubits, of_apply, block]
  split_ifs
  · rfl
  · rw [channel.hasKraus.map_zero, Matrix.zero_apply]

end Superlinear.Wires
