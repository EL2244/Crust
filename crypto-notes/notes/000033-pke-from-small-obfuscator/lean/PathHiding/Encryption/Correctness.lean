import PathHiding.Encryption.Steering
import PathHiding.Statements.Steps
import Shared.Probability.Basic

/-!
# The encapsulation is correct (Theorem 9.3a)

Almost surely no key triggers the hidden branch of Start. Then the sender starts from the true tag, and so he ends with the
true tag of his ciphertext.
-/

noncomputable section
set_option synthInstance.maxSize 4096
namespace PathHiding
open Complexity Cryptography

variable {N : ℕ}

theorem card_strings (n : ℕ) [Fintype (Str n)] : (Fintype.card (Str n) : ℝ) = 2 ^ n := by
  rw [card_eq_two_pow_len]
  simp

/-- The matrix `H`, by its rows. -/
abbrev HashMatrix (N : ℕ) : Type := Fin N → Secret N

/-- The data `q`, `H` and `v` of the hidden branch. -/
abbrev Branch (N : ℕ) : Type := Str N × HashMatrix N × Trigger N

namespace Generators
variable (G : Generators N)

/-- The key `q[x] + H x`, with which Start tries to unmask `v` on the input `x`. -/
def branchKey (q : Str N) (H : HashMatrix N) (x : Secret N) : Str N := G.tree.walk q (List.ofFn x) + fun j => H j ⬝ᵥ x

theorem value_start (a : Str N) (b : Branch N) (x : Secret N) {w : Trigger N}
    (unmasked : b.2.2 + G.mask (G.branchKey b.1 b.2.1 x) = w) :
    G.start.value (0, a, b) x = if w.1 = 0 then G.firstTag w.2.1 w.2.2 x else G.tag 0 (G.tree.walk a (List.ofFn x)) := by
  rw [TreeProgram.value, walk_start, foldl_shiftIn, ← unmasked]
  rfl

/-- Under some key, `v` begins with zeros. -/
def Triggered (v : Trigger N) : Prop := ∃ a, (v + G.mask a).1 = 0

/-- There are `2 ^ N` keys to try, and `2 N` bits that have to vanish. -/
theorem pr_triggered : ((unif (Branch N)).pr fun b => G.Triggered b.2.2) ≤ 1 / 2 ^ N := by
  rw [pr_unif_snd fun p : HashMatrix N × Trigger N => G.Triggered p.2, pr_unif_snd G.Triggered]
  refine (Law.pr_exists_le_card_mul_const _ (E := fun a (v : Trigger N) => (v + G.mask a).1 = 0) (p := 1 / 2 ^ (2 * N))
    fun a => ?_).trans_eq ?_
  · simp only [Prod.fst_add, LinearBits.add_eq_zero]
    rw [pr_unif_fst (· = (G.mask a).1), pr_unif_eq, card_strings]
  · rw [card_strings, two_mul, pow_add]
    field_simp

end Generators

namespace Scheme
variable (K : Scheme N)

/-- The public key, when everything but the coins of the encodings has been drawn. -/
def publicKey (k : Keys N) (b : Branch N) : Law K.PublicKey :=
  (law (K.startEncoding.enc (whole (0, k 0, b)))).prod (K.publishSteps k)

variable {K} in
/-- The sender ends at the true target. -/
theorem encapsulate_eq (correct : K.PartsAreCorrect) {k : Keys N} {b : Branch N} (free : ¬K.Triggered b.2.2)
    {pk : K.PublicKey} (published : pk ∈ (K.publicKey k b).support) {x : Secret N} {t : Tag N}
    (truthful : K.Truthful k x t) : K.encapsulate pk x = t := by
  obtain ⟨start, steps⟩ := Law.mem_support_prod.1 published
  have first : K.startEncoding.read pk.1 x = K.firstTag k t x := by
    obtain ⟨ρ, eq⟩ := mem_support_law.1 start
    rw [← eq, correct.start, TreeProgram.value_whole, K.value_start _ _ _ rfl, ite_eq_right fun zero => free ⟨_, zero⟩,
      K.firstTag_of_truthful k x truthful]
  have later (i : Fin (3 * N)) (z : Str (stepDepth N i)) :
      (K.stepEncoding i).read (pk.2 i) z = (K.step i).value (K.stepRoot k i) z := by
    obtain ⟨ρ, eq⟩ := mem_support_law.1 (Law.mem_support_pi.1 steps i)
    rw [← eq, correct.step, TreeProgram.value_whole]
  simp only [encapsulate, first, later]
  exact K.run_firstTag k x t

end Scheme

theorem encapsulation_is_correct : EncapsulationIsCorrect := by
  classical
  intro N K correct
  rw [Scheme.keyGen, Law.pr_bind]
  refine Law.ex_le_const _ fun k => le_trans ?_ K.pr_triggered
  rw [Law.pr_map, Scheme.publishStart, ← Law.bind_prod_left, Law.pr_bind, Law.pr_eq (unif _)]
  refine Law.ex_mono _ fun b => ?_
  split_ifs with free
  · exact Law.pr_le_one _ _
  refine (Law.pr_mono_support _ fun pk published ⟨x, wrong⟩ => wrong ?_).trans_eq (Law.pr_false _)
  have truthful := K.truthful_complete k x 0
  dsimp only
  rw [Scheme.encapsulate_eq correct free published truthful, truthful.key, K.trueValue_eq, Fin.val_last, word_last]
  rfl

end PathHiding
