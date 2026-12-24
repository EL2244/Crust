import CircuitBounds.Algebraic.GoodKey
import CircuitBounds.Algebraic.InnerProduct
import CircuitBounds.Algebraic.LinearBluff
/-!
# Choosing the vectors after the refutation

This is Step 2 in the proof of Proposition 13.5. A monomial of low degree in the inner product circuit sees few stages, and
which stages these are does not depend on the key. So the key can be chosen to suit the monomials of the refutation.
-/
noncomputable section
namespace CircuitBounds.Algebraic
open Finset ProofSystems
variable {Key V α : Type} {n N p w : ℕ} [Fact p.Prime] {G : Key → Input n → Fin N → ZMod p} {U : SeededCircuit n}
  {B : Finset (Fin U.size)} {run : Key → (Fin N → ZMod p) → U.Var → Bool} {f : Input n → Bool} {Φ : CNF V}
  {ρ : Projection V U.Var}

/-- The set Z_m of the paper. It has the stages that `m` depends on and, if `m` contradicts a clause, one stage on an
input whose equation implies that clause. -/
theorem exists_stages (circuit : IsInnerProduct G U B run) (pos : 0 < N) (reduces : ρ.Reduces (.ofCNF Φ) (U.tau f))
    {m : Monomial V} (low : DegreeBelow U B w fun y => m.Holds (ρ.values y)) :
    ∃ Z : Finset (Input n × Fin N), Z.card ≤ w ∧
      (∀ key x x', (∀ u ∈ formsOf (G key) Z, u ⬝ᵥ x = u ⬝ᵥ x') →
        (m.Holds (ρ.values (run key x)) ↔ m.Holds (ρ.values (run key x')))) ∧
      (m.Contradicts Φ → ∃ α ∈ inputsOf Z, ∀ key x, G key α ⬝ᵥ x = (if f α then 1 else 0) →
        ¬m.Holds (ρ.values (run key x))) := by
  obtain ⟨S, few, depends⟩ := low
  choose stage determines using circuit.stage
  obtain ⟨α, equation⟩ : ∃ α, m.Contradicts Φ → ∀ key x, G key α ⬝ᵥ x = (if f α then 1 else 0) →
      ¬m.Holds (ρ.values (run key x)) := by
    by_cases contradicts : m.Contradicts Φ
    case neg => exact ⟨fun _ => false, fun h => (contradicts h).elim⟩
    obtain ⟨A, mem, excludes⟩ := contradicts
    obtain always | ⟨_, ⟨α, g, rfl⟩, implies⟩ := reduces _ ⟨A, mem, rfl⟩
    · exact ⟨fun _ => false, fun _ _ _ _ => excludes _ (always _)⟩
    · exact ⟨α, fun _ key x e => excludes _ (implies _ (circuit.constraint f α g key x e))⟩
  refine ⟨insert (α, ⟨0, pos⟩) (S.image stage), (card_insert_le _ _).trans (card_image_le.trans_lt few),
    fun key x x' same => (depends ?_).to_iff, fun h => ⟨α, mem_image.2 ⟨_, mem_insert_self _ _, rfl⟩, equation h⟩⟩
  rintro v (mem | outside)
  · exact determines v key x x' fun i => same _ (stageForm_mem (mem_insert_of_mem (mem_image_of_mem _ mem)) i)
  · exact circuit.generator v outside key x x'

/-- The unions of two members of a small family of small sets form such a family again. -/
theorem exists_unions [DecidableEq α] {𝒵 : Finset (Finset α)} (few : 𝒵.card ≤ 2 ^ w) (small : ∀ Z ∈ 𝒵, Z.card ≤ w) :
    ∃ 𝒴 : Finset (Finset α), 𝒴.card ≤ 2 ^ (w + w) ∧ (∀ Z ∈ 𝒴, Z.card ≤ w + w) ∧ 𝒵 ⊆ 𝒴 ∧ ∀ Z ∈ 𝒵, ∀ Z' ∈ 𝒵, Z ∪ Z' ∈ 𝒴 := by
  refine ⟨image₂ (· ∪ ·) 𝒵 𝒵, (card_image₂_le _ _ _).trans (pow_add 2 w w ▸ Nat.mul_le_mul few few), fun _ union => ?_,
    fun Z mem => mem_image₂.2 ⟨Z, mem, Z, mem, union_self Z⟩, fun Z mem Z' mem' => mem_image₂.2 ⟨Z, mem, Z', mem', rfl⟩⟩
  obtain ⟨Z, mem, Z', mem', rfl⟩ := mem_image₂.1 union
  exact (card_union_le _ _).trans (Nat.add_le_add (small Z mem) (small Z' mem'))

/-- **Step 2.** Against fewer than `2 ^ w` monomials of degree below `w`, the inner product circuit can bluff. -/
theorem exists_linearBluff [Fintype Key] [Nonempty Key] {K : Type} [Field K] {ψ : AddChar (ZMod p) K}
    (separates : Separates ψ) (bias : HasSmallBias G) (circuit : IsInnerProduct G U B run) (long : 32 * w + 2 ≤ N)
    (reduces : ρ.Reduces (.ofCNF Φ) (U.tau f)) {𝓜 : Finset (Monomial V)} (few : 𝓜.card < 2 ^ w)
    (low : ∀ m ∈ 𝓜, DegreeBelow U B w fun y => m.Holds (ρ.values y)) : Nonempty (LinearBluff ψ (Fin N) Φ 𝓜) := by
  choose! Z small depends clause using fun m mem => exists_stages circuit (by omega) reduces (low m mem)
  -- The sets of stages that one, two and four monomials see.
  let 𝒵₁ := insert ∅ (𝓜.image Z)
  have mem₁ {m} (mem : m ∈ 𝓜) : Z m ∈ 𝒵₁ := mem_insert_of_mem (mem_image_of_mem Z mem)
  obtain ⟨𝒵₂, few₂, small₂, sub₂, union₂⟩ := exists_unions (𝒵 := 𝒵₁)
    ((card_insert_le _ _).trans (card_image_le.trans_lt few)) (by simpa [𝒵₁] using small)
  obtain ⟨𝒵₄, few₄, small₄, sub₄, union₄⟩ := exists_unions few₂ small₂
  -- The key is chosen for these sets, and then the functional.
  obtain ⟨key, good⟩ := exists_good_key bias few₄ small₄ (by omega)
  obtain ⟨E, one, believes, mul⟩ :=
    exists_believer separates good (sub₄ (sub₂ (mem_insert_self _ _))) fun α => if f α then 1 else 0
  let forms := {u | ∃ Z ∈ 𝒵₂, u ∈ formsOf (G key) Z}
  have difference {u v} : u ∈ forms → v ∈ forms → ∃ Z ∈ 𝒵₄, u - v ∈ formsOf (G key) Z := fun ⟨Z, mem, hu⟩ ⟨Z', mem', hv⟩ =>
    ⟨_, union₄ Z mem Z' mem', sub_mem (formsOf_mono subset_union_left hu) (formsOf_mono subset_union_right hv)⟩
  exact ⟨{
    separates, forms, E, one
    assignment := fun x => ρ.values (run key x)
    reads := fun m => formsOf (G key) (Z m)
    depends := fun m mem => depends m mem key
    zero_mem := ⟨∅, sub₂ (mem_insert_self _ _), Submodule.zero_mem _⟩
    add_mem := fun m mem m' mem' u hu u' hu' =>
      ⟨_, union₂ _ (mem₁ mem) _ (mem₁ mem'),
        add_mem (formsOf_mono subset_union_left hu) (formsOf_mono subset_union_right hu')⟩
    mul := fun u hu v hv v' hv' nonzero => by
      have sum : u - v + (v - v') = u - v' := sub_add_sub_cancel u v v'
      rw [← mul _ _ (difference hu hv) (sum ▸ difference hu hv') nonzero, sum]
    clause := fun m mem contradicts =>
      let ⟨α, input, excludes⟩ := clause m mem contradicts
      ⟨G key α, vector_mem_formsOf input, _, believes _ (sub₄ (sub₂ (mem₁ mem))) α input, excludes key⟩ }⟩

end CircuitBounds.Algebraic
