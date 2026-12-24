import RefutingSat.Translation.Coins
import RefutingSat.Translation.Programs

/-!
# A sparse generator with many seeds is a lookup matrix

The rows are the seeds and the columns are the addresses. Each term of an entry looks up a few bits of the seed, and its
function index names its truth table.
-/

noncomputable section
namespace RefutingSat
open Complexity Cryptography Finset Function

variable {X Y ι : Type} [Bits X] [Bits Y] {k a b : ℕ} {f g : X → F2}

/-- `f` is a sum of `terms` functions, each of which reads `k` input bits or constants. -/
def IsSparse (k terms : ℕ) (f : X → F2) : Prop :=
  ∃ term : Fin terms → (Fin k → Idx X ⊕ F2) × (Str k → F2), ∀ x, f x = ∑ i, (term i).2 fun c => wire ((term i).1 c) x

namespace IsSparse

theorem congr (h : IsSparse k a f) (eq : ∀ x, g x = f x) : IsSparse k a g := funext eq ▸ h

theorem zero : IsSparse k a fun _ : X => 0 := ⟨fun _ => (fun _ => .inr 0, 0), by simp⟩

theorem add (hf : IsSparse k a f) (hg : IsSparse k b g) : IsSparse k (a + b) fun x => f x + g x :=
  have ⟨first, hf⟩ := hf
  have ⟨second, hg⟩ := hg
  ⟨Fin.append first second, fun x => by simp [Fin.sum_univ_add, hf, hg]⟩

theorem mono (h : IsSparse k a f) (le : a ≤ b) : IsSparse k b f := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le le
  simpa using h.add (zero (a := c))

theorem sum (s : Finset ι) {f : ι → X → F2} (h : ∀ i, IsSparse k a (f i)) :
    IsSparse k (s.card * a) fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using zero
  | insert i s new ih =>
    exact (((h i).add ih).congr fun x => sum_insert new).mono (by rw [card_insert_of_notMem new]; linarith)

/-- Any function of at most `k` bits of the input is one term. -/
theorem single [Faithful Y] (read : X → Y) (φ : Y → F2) (proj : IsProj read) (short : len Y ≤ k) :
    IsSparse k 1 fun x => φ (read x) := by
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le (α := Idx Y) (β := Fin k) (by rwa [card_idx, Fintype.card_fin])
  choose w reads using fun j => mem_inputs_iff.1 (proj j)
  refine ⟨fun _ => (extend e w fun _ => .inr 0, fun u => extend bits φ 0 fun j => u (e j)), fun x => ?_⟩
  simp only [Fin.sum_univ_one, e.injective.extend_apply, reads]
  exact (Faithful.inj.extend_apply φ 0 (read x)).symm

end IsSparse

/-- A sparse generator that is pseudorandom on `4 ^ n` independent seeds gives a lookup matrix. -/
theorem lookupMatrix_of_sparse [Finite X] [Nonempty X] {n z L : ℕ} {generator : Law (X → Str n → F2)}
    (sparse : ∀ G ∈ generator.support, ∀ α, IsSparse k (2 ^ z) (G · α)) (short : len X + 2 ≤ 2 ^ z) (few : 2 ^ k ≤ z)
    (pseudorandom : (generator.bind fun G => law fun seeds : Str n × Str n → X => G ∘ seeds)
      ≈[2 ^ L, 1 / 2 ^ (L + 1)] unif _) :
    Generic.LookupMatrix n k z z L := by
  classical
  obtain ⟨pointer⟩ := Embedding.nonempty_of_card_le (α := Idx X ⊕ F2) (β := Str z) (by simpa [card_idx] using short)
  obtain ⟨index⟩ := Embedding.nonempty_of_card_le (α := Str k → F2) (β := Str z)
    (by simpa using Nat.pow_le_pow_right two_pos few)
  let flat : (Str n × Str n → Str n → F2) ≃ (Str n × Str n × Str n → F2) :=
    (Equiv.curry ..).symm.trans ((Equiv.prodAssoc ..).arrowCongr (.refl F2))
  have written := pseudorandom.map_proj (f := flat) (.pi fun p => (IsProj.apply p.2.2).comp (.apply (p.1, p.2.1)))
  rw [unif_map, law_bijective flat.bijective] at written
  obtain ⟨r, draw, possible, rounded⟩ := exists_pseudorandom (μ := generator.prod (unif (Str n × Str n → X)))
    (X := fun c => flat (c.1 ∘ c.2)) written
  choose term eq using fun ρ => sparse _ (Law.mem_support_prod.1 (possible ρ)).1
  let table (x : X) : Str z → F2 := extend pointer (wire · x) 0
  let Φ : Str z → Str k → F2 := extend index id 0
  have entry (ρ α x) : (draw ρ).1 x α =
      ∑ i, Φ (index (term ρ α i).2) fun c => table x (pointer ((term ρ α i).1 c)) := by
    simp only [Φ, table, index.injective.extend_apply, pointer.injective.extend_apply]
    exact eq ρ α x
  refine ⟨r, 2 ^ z, fun ρ i α c => pointer ((term ρ α i).1 c), fun ρ i α => index (term ρ α i).2,
    fun ρ _ a o => table ((draw ρ).2 (a, o)), Φ, le_rfl, ?_⟩
  refine (congrArg (Generic.Pseudorandom (ι := Str n × Str n × Str n) · _ _) (funext₂ fun ρ p => ?_)).mp rounded
  exact (entry ρ p.2.2 ((draw ρ).2 (p.1, p.2.1))).trans (xor_eq_sum ..).symm

end RefutingSat
