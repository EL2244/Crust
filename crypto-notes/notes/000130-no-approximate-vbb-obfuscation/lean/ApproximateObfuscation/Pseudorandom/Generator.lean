import ApproximateObfuscation.Pseudorandom.Generator.Staircase

/-!
# A pseudorandom generator from any one-way function

The paper cites this theorem of Håstad, Impagliazzo, Levin and Luby. The shared library has a generator and proves it secure
against circuits, by a reduction that needs advice. Here the same generator is proved secure by a reduction that needs none.

1. `FreshBits`: in a stream of inner products that is made from `n` secret coins, more than `n` bits look like coins.
2. `Selection`, `Search`, `Replacement`: in a list of independent entries, all such bits can be replaced by coins at once.
3. `Column`: so the hash of such a list is pseudorandom.
4. `Staircase`: the generator hashes many such lists.
-/

set_option synthInstance.maxSize 2048

namespace ApproximateObfuscation

open Complexity Cryptography Hill

/-- **Håstad, Impagliazzo, Levin and Luby,** with or without advice. -/
theorem OneWayFunctionsExist.generator {𝒜 : Attackers} (h : OneWayFunctionsExist 𝒜) :
    ∃ (a : ℕ → ℕ) (G : ∀ n, Str (a n) → Str (a n + 1)), PTime enc a ∧ Efficient G ∧
      𝒜.Indist (fun n => law (G n)) fun n => unif (Str (a n + 1)) := by
  obtain ⟨m, f, hm, hf, hard⟩ := h.cannotInvert
  have hC := ptime_columns
  have hr := ptime_copies
  have hℓ := ptime_yield
  have pseudorandom : 𝒜.Indist (fun n => law (Hill.generator (f n))) fun n => unif (Output n (m n)) :=
    Generator.indist_staircase hm hC hr hℓ (efficient_stream hm hf) (Generator.indist_column hm hf hard)
  -- It remains to write the seed and the output as plain strings.
  obtain ⟨a, φ, ha, length, -, read, -⟩ := exists_flattening (fun n => Seed n (m n)) (by ptime)
  obtain ⟨b, ψ, hb, -, write, -⟩ := exists_flattening (fun n => Output n (m n)) (by ptime)
  obtain rfl : b = fun n => a n + 1 := funext fun n => by rw [ha, hb, len_output]
  refine ⟨a, fun n z => ψ n (Hill.generator (f n) ((φ n).symm z)), length, ?_, ?_⟩
  · exact efficient_iff.2 (write.call PTime.self.weaken
      ((efficient_staircase hm hf hC hr hℓ).call PTime.self.weaken (efficient_iff.1 read)))
  · exact (pseudorandom.map write).congr (fun n => law_equiv (φ n).symm fun ω => ψ n (Hill.generator (f n) ω))
      fun n => (law_bijective (ψ n).bijective).symm

end ApproximateObfuscation
