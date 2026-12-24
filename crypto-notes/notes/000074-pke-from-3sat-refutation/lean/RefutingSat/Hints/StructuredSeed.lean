import RefutingSat.Forger.Generators
import RefutingSat.Circuits.Reading
import ShallowCiphers.Definitions.Generators
import ShallowCiphers.Imported.Programs
import Shared.Complexity.Bits.Renaming

/-!
# The generators, in the form in which the paper on shallow ciphers (note 000023) uses them

There each output may depend on only a few bits of the public string, and the first outputs must have branching programs.
A small circuit reads few bits, and a formula is a branching program.
-/

noncomputable section
namespace RefutingSat
open Complexity Cryptography Filter Finset
open ShallowCiphers (Generator GeneratorsExist HasProgram)

theorem reads_few_public_bits {l p s : ℕ} {f : Str l × Str p → F2} (circ : HasCirc f s) :
    ∃ read : Finset (Fin p), #read ≤ 2 * s + 1 ∧ ∀ key, DependsOn (fun χ => f (key, χ)) read := by
  obtain ⟨read : Finset (Idx (Str l) ⊕ Idx (Str p)), few, enough⟩ := reads_few_bits circ
  refine ⟨read.toRight.image (·.1), card_image_le.trans (card_toRight_le.trans few), fun key χ χ' same => enough _ _ ?_⟩
  rintro (_ | j) mem
  exacts [rfl, same j.1 (mem_image_of_mem _ (mem_toRight.2 mem))]

theorem HasFormula.exists_program {X : Type} [Bits X] {f : X → F2} {s d : ℕ} (h : HasFormula f s d) :
    ∃ B < 2 * s, HasProgram f B := by
  induction h with
  | input mem => exact ⟨1, one_lt_two, .of_proj fun _ => mem⟩
  | add _ _ first second =>
    obtain ⟨⟨a, _, ha⟩, b, _, hb⟩ := And.intro first second
    exact ⟨a + b + 1, by omega, ha.add hb⟩
  | mul _ _ first second =>
    obtain ⟨⟨a, _, ha⟩, b, _, hb⟩ := And.intro first second
    exact ⟨a + b, by omega, ha.mul hb⟩
  | mono _ larger _ ih => exact ih.imp fun _ hB => ⟨by omega, hB.2⟩

/-- Our generators are structured-seed generators in the sense of that paper. -/
theorem HasGenerator.structuredSeed {w h L t : ℕ} (generator : HasGenerator (2 ^ w) (2 ^ h) w L)
    (circuits : 2 * ((h + 1) * 4 ^ w) + 1 ≤ t) (programs : 2 * 2 ^ ((w * 4 + 1) * w) ≤ t) :
    Nonempty (Generator (2 ^ w) (2 ^ h) t t L) := by
  obtain ⟨ι, _, _, G, simple, looks⟩ := generator
  obtain ⟨seed, looks⟩ := looks _ le_rfl
  obtain ⟨write, free⟩ := exists_isRenaming (ι → F2)
  have unpack : IsProj fun x : Str (2 ^ w) × _ => (x.1, write.symm x.2) := IsProj.id.prodMap free.proj_symm
  have circ (j : Fin (2 ^ h)) := (simple h j j.2).2.comp_proj unpack
  exact ⟨{
    publicLength := _
    seed := seed.map fun x => (x.1, write x.2)
    output j x := G j (x.1, write.symm x.2)
    size j := (circ j).mono (by omega)
    reads_few j := (reads_few_public_bits (circ j)).imp fun _ => .imp_left (·.trans circuits)
    program j early :=
      have ⟨_, small, program⟩ := (simple (w * 4) j (by rwa [pow_mul])).1.exists_program
      (program.comp_proj unpack).mono (by omega)
    pseudorandom := by
      have uniform : (unif _).map (Prod.map write id) = unif (_ × Str (2 ^ h)) :=
        law_bijective (write.bijective.prodMap Function.bijective_id)
      simpa only [Pseudorandom, uniform, Law.map_map, Equiv.symm_apply_apply, Prod.map_apply, id] using
        looks.map_proj (f := Prod.map write id) (free.proj.prodMap .id) }⟩

/-- The generators have size `2 ^ u ^ o(1)` at any level that is a power of `u`. -/
theorem Stretches.generatorsExist {k : ℕ} (hard : Stretches k) : GeneratorsExist := by
  intro η η_pos c _
  obtain ⟨θ, θ_pos, θ_lt⟩ := exists_between (half_pos η_pos)
  obtain ⟨C, large⟩ := exists_nat_gt (c / θ)
  rw [div_lt_iff₀ θ_pos] at large
  have numbers : ∀ᶠ u : ℕ in atTop, let w := ⌊(u : ℝ) ^ θ⌋₊; let t := 2 ^ ⌊(u : ℝ) ^ η⌋₊
      u ^ c ≤ w ^ C ∧ u ^ c ≤ 2 ^ w ∧ 2 ^ w ≤ t ∧ 2 * ((u ^ c + 1) * 4 ^ w) + 1 ≤ t ∧ 2 * 2 ^ ((w * 4 + 1) * w) ≤ t := by
    dsimp only
    growth
  have root : Tendsto (fun u : ℕ => ⌊(u : ℝ) ^ θ⌋₊) atTop atTop := by growth
  filter_upwards [numbers, root.eventually (hard.generators C)] with u ⟨level, key, short, circuits, programs⟩ generator
  exact ⟨_, _, key, short, le_rfl,
    ((generator _ le_rfl).mono (Nat.pow_le_pow_right two_pos level) level).structuredSeed circuits programs⟩

end RefutingSat
