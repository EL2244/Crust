import CircuitBounds.Seeded.Wires
/-!
# Circuits over a fixed alphabet

A wire carries a symbol from a finite alphabet `K`, and a gate is any function of at most `d` wires. For fixed `K` and
`d` such a gate costs a constant number of Boolean gates.
-/
noncomputable section
namespace CircuitBounds.Generators
variable {Ω K Key : Type} {n d d' : ℕ} {A : Set (Ω → K)}

/-- The wire `w` is a function of the premises, of which there are at most `d`. -/
def Gate (d : ℕ) (premises : List (Ω → K)) (w : Ω → K) : Prop :=
  premises.length ≤ d ∧ ∀ ω ω', (∀ p ∈ premises, p ω = p ω') → w ω = w ω'

/-- The wire `w` is a function of at most `d` of the wires `A`. -/
def Reads (A : Set (Ω → K)) (d : ℕ) (w : Ω → K) : Prop := ∃ premises, Gate d premises w ∧ ∀ p ∈ premises, p ∈ A

namespace Reads
variable {u v w : Ω → K}

theorem of_mem (h : w ∈ A) : Reads A 1 w := ⟨[w], ⟨le_rfl, by simp⟩, by simpa⟩

theorem const (k : K) : Reads A d fun _ => k := ⟨[], ⟨Nat.zero_le _, fun _ _ _ => rfl⟩, by simp⟩

theorem le (h : Reads A d w) (le : d ≤ d') : Reads A d' w := h.imp fun _ h => ⟨⟨h.1.1.trans le, h.1.2⟩, h.2⟩

theorem build (h : Reads A d w) (le : d ≤ d') : Builds (Gate d') A 1 {w} :=
  let ⟨_, gate, known⟩ := h.le le
  .step gate known

theorem map (h : Reads A d u) (φ : K → K) (e : ∀ ω, w ω = φ (u ω)) : Reads A d w :=
  h.imp fun _ h => ⟨⟨h.1.1, fun ω ω' same => by rw [e, e, h.1.2 ω ω' same]⟩, h.2⟩

theorem map₂ (hu : Reads A d u) (hv : Reads A d' v) (φ : K → K → K) : Reads A (d + d') fun ω => φ (u ω) (v ω) := by
  obtain ⟨ps, ⟨length, first⟩, known⟩ := hu
  obtain ⟨ps', ⟨length', second⟩, known'⟩ := hv
  refine ⟨ps ++ ps', ⟨by rw [List.length_append]; omega, fun ω ω' same => ?_⟩, List.forall_mem_append.2 ⟨known, known'⟩⟩
  rw [List.forall_mem_append] at same
  exact congrArg₂ φ (first ω ω' same.1) (second ω ω' same.2)

theorem sum [AddCommMonoid K] {term : ℕ → Ω → K} (m : ℕ) (h : ∀ i < m, Reads A d (term i)) :
    Reads A (d * m) fun ω => ∑ i ∈ Finset.range m, term i ω := by
  induction m with
  | zero => simpa using const 0
  | succ m ih =>
    simp only [Finset.sum_range_succ]
    exact (ih fun i lt => h i (by omega)).map₂ (h m (by omega)) (· + ·)

end Reads

/-- The first `m` entries of a sequence, as wires. -/
def entries (m : ℕ) (a : Ω → ℕ → K) : Set (Ω → K) := Set.range fun (i : Fin m) ω => a ω i

theorem Reads.entry {m i : ℕ} {a : Ω → ℕ → K} (known : entries m a ⊆ A) (lt : i < m) : Reads A 1 (a · i) :=
  .of_mem (known ⟨⟨i, lt⟩, rfl⟩)

/-- One layer of gates. -/
theorem layer {m : ℕ} {a : Ω → ℕ → K} (le : d' ≤ d) (h : ∀ i < m, Reads A d' (a · i)) :
    Builds (Gate d) A m (entries m a) :=
  (Builds.range fun i : Fin m => (h i i.isLt).build le).le (by simp)

/-! ## Boolean circuits for symbols -/

variable [Fintype K] [DecidableEq K]

/-- A symbol is held on one Boolean wire for each of its values. -/
def indicators (w : Key × Input n → K) : Set (Wire Key n) := Set.range fun k key α => decide (w (key, α) = k)

/-- The symbol is a function of the key, or of one input bit. -/
def IsSource (w : Key × Input n → K) : Prop :=
  (∃ φ : Key → K, ∀ ω, w ω = φ ω.1) ∨ ∃ (j : Fin n) (φ : Bool → K), ∀ ω, w ω = φ (ω.2 j)

theorem IsSource.build {w : Key × Input n → K} (h : IsSource w) :
    HasSeededCircuit (indicators w) (Fintype.card K * 21) := by
  refine Builds.range fun k => ?_
  obtain ⟨φ, e⟩ | ⟨j, φ, e⟩ := h
  · exact (Builds.seed trivial (by simp [e])).le (by omega)
  · refine (Builds.input j trivial).bind (b := 20) fun _ _ bit => ?_
    exact (Builds.binary (bit rfl) (bit rfl) (Design.free_allows _) fun b _ => decide (φ b = k)).congr (by simp [e])

theorem Gate.build {premises : List (Key × Input n → K)} {w : Key × Input n → K} {S : Set (Wire Key n)}
    (gate : Gate d premises w) (known : ∀ p ∈ premises, indicators p ⊆ S) :
    Builds (Design.free Key n).Step S (Fintype.card K * (5 * 2 ^ (d * Fintype.card K))) (indicators w) := by
  classical
  let bits (ω : Key × Input n) (i : Fin premises.length × K) : Bool := premises.get i.1 ω = i.2
  have determined {ω ω'} (same : bits ω = bits ω') : w ω = w ω' := gate.2 ω ω' fun p hp => by
    obtain ⟨i, rfl⟩ := List.get_of_mem hp
    simpa [bits] using congrFun same (i, premises.get i ω')
  refine Builds.range fun k => ((Builds.function (fun i key α => bits (key, α) i)
    (fun i => known _ (premises.get_mem i.1) ⟨i.2, rfl⟩) (Design.free_allows _)
    fun b => decide (∃ ω, bits ω = b ∧ w ω = k)).le ?_).congr fun key α => ?_
  · rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ gate.1))
  · exact decide_eq_decide.2 ⟨fun e => ⟨_, rfl, e⟩, fun ⟨_, same, e⟩ => (determined same).symm.trans e⟩

variable (K d) in
/-- A circuit over `K` that starts from the key and the input bits is a seeded circuit, larger by a constant factor. -/
theorem exists_boolean_overhead : ∃ C : ℕ, ∀ {Key I : Type} [Fintype I] {n c : ℕ} {source : I → Key × Input n → K}
    {B : Set (Key × Input n → K)}, (∀ i, IsSource (source i)) → Builds (Gate d) (Set.range source) c B →
    HasSeededCircuit {v | ∃ w ∈ B, v ∈ indicators w} (C * (Fintype.card I + c)) := by
  refine ⟨Fintype.card K * 21 + Fintype.card K * (5 * 2 ^ (d * Fintype.card K)), ?_⟩
  intro Key I _ n c source B sources circuit
  refine ((Builds.iUnion fun i => (sources i).build).bind fun S _ known =>
    circuit.simulate indicators ?_ fun _ _ gate _ _ => gate.build).le ?_
  · rintro _ ⟨i, rfl⟩
    exact Set.iUnion_subset_iff.1 known i
  · rw [Nat.mul_comm (_ + _), Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

end CircuitBounds.Generators
