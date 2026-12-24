import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Cryptography.Monotonic
import Shared.Cryptography.OneWay.Construction
import Shared.Cryptography.OneWay.Flatten

/-! # The generator of Håstad, Impagliazzo, Levin and Luby is efficient, and its loss is polynomial -/

noncomputable section
namespace Cryptography
open Complexity Shared

namespace Hill
variable {m : ℕ → ℕ} {f : ∀ n, Str n → Str (m n)}

theorem efficient_stream (hm : PTime enc m) (hf : Efficient f) : Efficient fun n => stream (f n) := by
  unfold stream hashed
  efficient [hf.call]

theorem efficient_staircase (hm : PTime enc m) (hf : Efficient f) {C r ℓ : ℕ → ℕ} (hC : PTime enc C) (hr : PTime enc r)
    (hℓ : PTime enc ℓ) : Efficient fun n => staircase (stream (f n)) (C n) (r n) (ℓ n) := by
  unfold staircase copyAt
  efficient [(efficient_stream hm hf).call]

theorem ptime_copies : PTime enc copies := by unfold copies; ptime

theorem ptime_yield : PTime enc yield := by unfold yield copies; ptime

theorem ptime_columns : PTime enc columns := by unfold columns height copies; ptime

theorem reduces (hm : PolyBounded m) (f : ∀ n, Str n → Str (m n)) :
    Reduces (fun n => OneWay (f n)) fun n => Pseudorandom (law (generator (f n))) := by
  refine .of_size_and_loss (by monotonic) (fun n => Hill.size n (m n)) (fun n => loss n (m n))
    (.of_forall fun n S hS ε _ small h => h.pseudorandom_hill hS small) fun n S hn hS => ?_
  have hm := hm.comp hn
  have copies : PolyBounded fun i => copies (n i) := by unfold copies; fun_prop
  have height : PolyBounded fun i => height (n i) := by unfold height; fun_prop
  simp only [Hill.size, loss, margin, glSize, accuracy, columns, yield]
  fun_prop

end Hill

open Hill in
/-- One generator serves for every degree of hardness of `f`, with a polynomial loss at each length. -/
theorem Efficient.exists_generator {m : ℕ → ℕ} {f : ∀ n, Str n → Str (m n)} (hf : Efficient f) :
    ∃ (a b : ℕ → ℕ) (G : ∀ n, Str (a n) → Str (b n)), PTime enc a ∧ (∀ n, b n = a n + 1) ∧ Efficient G ∧
      Reduces (fun n => OneWay (f n)) fun n => Pseudorandom (law (G n)) := by
  have hm : PTime enc m := hf.length (x := fun _ _ => 0) (by ptime)
  have hr := ptime_copies
  have hℓ := ptime_yield
  have hC := ptime_columns
  obtain ⟨a, φ, ha, length, -, read, -⟩ := exists_flattening (fun n => Seed n (m n)) (by ptime)
  obtain ⟨b, ψ, hb, -, write, -, wires⟩ := exists_flattening (fun n => Output n (m n)) (by ptime)
  refine ⟨a, b, fun n z => ψ n (generator (f n) ((φ n).symm z)), length, fun n => by rw [ha, hb, len_output], ?_, ?_⟩
  · exact efficient_iff.2 (write.call PTime.self.weaken
      ((efficient_staircase hm hf hC hr hℓ).call PTime.self.weaken (efficient_iff.1 read)))
  · refine (reduces (polyBounded_of_pbound hm.pbound) f).trans (.of_imp (by monotonic) (.of_forall fun n S ε h => ?_))
    rw [law_equiv (φ n).symm fun ω => ψ n (generator (f n) ω), Pseudorandom, ← law_bijective (ψ n).bijective]
    exact Indist.map_proj h (wires n).1

/-- A one-way function gives a generator that stretches a seed of some polynomial length by one bit. -/
theorem OneWayFunctionExists.exists_stretch {L : Level} [L.IsStandard] (h : OneWayFunctionExists L) :
    ∃ (a b : ℕ → ℕ) (G : ∀ n, Str (a n) → Str (b n)), PTime enc a ∧ (∀ n, b n = a n + 1) ∧ Efficient G ∧
      L fun n => Pseudorandom (law (G n)) := by
  obtain ⟨m, f, hf, hard⟩ := h
  obtain ⟨a, b, G, length, longer, fast, reduces⟩ := hf.exists_generator
  exact ⟨a, b, G, length, longer, fast, Level.of_reduces hard reduces⟩

end Cryptography
