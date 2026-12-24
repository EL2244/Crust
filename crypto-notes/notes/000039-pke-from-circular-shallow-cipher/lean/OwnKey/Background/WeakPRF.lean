import Shared.Complexity.Bits.Renaming
import Shared.Complexity.Math.Sizes
import Shared.Cryptography.OneWay.Construction
import Shared.Cryptography.Pseudorandom.Stream
import Shared.Cryptography.Pseudorandom.Tree
import Shared.Probability.Birthday
import Shared.Probability.Triangular

/-! # A weak pseudorandom function from a one-way function

The shared library has the generator of Håstad, Impagliazzo, Levin and Luby, and the tree of Goldreich, Goldwasser and
Micali. Here they are joined at one length. The size of the result is polynomial in that of the one-way function, and
its security is a fixed root of the hardness, however large that is. -/

noncomputable section
namespace OwnKey
open Complexity Cryptography

variable {l d c S T Z : ℕ} {ε : ℝ}

/-- f is a Z-secure weak pseudorandom function: under a uniform key, at most Z uniform inputs and the values at these
inputs together look uniform. -/
def IsWeakPRF (f : Str l → Str d → F2) (Z : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ Z →
    Pseudorandom (law fun p : Str l × (ι → Str d) => (p.2, fun i => f p.1 (p.2 i))) Z (1 / Z)

/-- Tuples with the same number of bits can be turned into one another without gates. -/
private theorem exists_rewiring (X Y : Type) [AddCommGroup X] [Bits X] [LinearBits X] [AddCommGroup Y] [Bits Y]
    [LinearBits Y] (same : len X = len Y) : ∃ e : X ≃ Y, IsProj e := by
  obtain ⟨write, write_free⟩ := same ▸ exists_isRenaming X
  obtain ⟨write', write'_free⟩ := exists_isRenaming Y
  exact ⟨write.trans write'.symm, write'_free.proj_symm.comp write_free.proj⟩

/-! ## A generator -/

section Generator
open Hill
variable {n m : ℕ}

/-- The dimensions of the generator are polynomial. -/
private theorem dimensions_le (two_le : 2 ≤ T) (n_le : n ≤ T) :
    copies n ≤ T ^ 6 ∧ height n ≤ T ^ 9 ∧ yield n ≤ T ^ 8 ∧ Hill.columns n ≤ T ^ 11 := by
  have copies_le : copies n ≤ T ^ 6 := by unfold copies; monomial_bound two_le
  have height_le : height n ≤ T ^ 9 := by unfold height; monomial_bound two_le
  exact ⟨copies_le, height_le, by unfold yield; monomial_bound two_le, by unfold Hill.columns; monomial_bound two_le⟩

/-- The generator is pseudorandom, with a polynomial loss. -/
private theorem pseudorandom_generator {f : Str n → Str m} (two_le : 2 ≤ S) (n_le : n ≤ S) (m_le : m ≤ S)
    (hard : OneWay f (S ^ 150) (1 / (S ^ 150 : ℕ))) : Pseudorandom (law (generator f)) S (1 / S) := by
  obtain ⟨-, _, _, _⟩ := dimensions_le two_le n_le
  have accuracy_le : accuracy n S ≤ S ^ 22 := by unfold accuracy; monomial_bound two_le
  have size_le : Hill.size n m S ≤ S ^ 150 := by unfold Hill.size glSize; monomial_bound two_le
  have loss_le : loss n m S ≤ S ^ 150 := by unfold loss margin; monomial_bound two_le
  refine (hard.mono size_le le_rfl).pseudorandom_hill (two_pos.trans_le two_le) ?_
  rw [mul_one_div]
  exact div_le_one_of_le₀ (Nat.cast_le.2 loss_le) (Nat.cast_nonneg _)

/-- A one-way function gives a generator that gains one bit. -/
theorem exists_generator_of_oneWay {f : Str n → Str m} (two_le : 2 ≤ T) (T_le : T ≤ S) (n_le : n ≤ T) (m_le : m ≤ T)
    (size : HasCirc f T) (hard : OneWay f (S ^ 150) (1 / (S ^ 150 : ℕ))) :
    ∃ l > 0, l ≤ T ^ 35 ∧ ∃ G : Str l → Str l × F2, HasCirc G (T ^ 35) ∧ Pseudorandom (law G) S (1 / S) := by
  obtain ⟨_, _, _, _⟩ := dimensions_le two_le n_le
  have secure := pseudorandom_generator (two_le.trans T_le) (n_le.trans T_le) (m_le.trans T_le) hard
  have length (l : ℕ) : len (Str l) = l := by simp
  obtain ⟨read, read_free⟩ := exists_rewiring (Str (len (Seed n m))) (Seed n m) (length _)
  obtain ⟨write, write_free⟩ := exists_rewiring (Output n m) (Str (len (Seed n m)) × F2) <| by
    rw [len_output, len_prod (β := F2), length, len_F2]
  obtain ⟨seed_pos, seed_le⟩ : 0 < len (Seed n m) ∧ len (Seed n m) ≤ T ^ 35 := by
    simp only [len_prod, len_fun, len_F2, Fintype.card_prod, Fintype.card_fin, Fintype.card_sum]
    exact ⟨by unfold yield copies; positivity, by monomial_bound two_le⟩
  refine ⟨len (Seed n m), seed_pos, seed_le, fun z => write (generator f (read z)),
    write_free.comp_circ (((hasCirc_generator size).comp_proj read_free).mono (by monomial_bound two_le)), ?_⟩
  rw [law_equiv read fun seed => write (generator f seed)]
  exact secure.map_proj write_free (law_bijective write.bijective)

end Generator

/-! ## The tree -/

/-- One bit of each leaf of the tree is a weak pseudorandom function. Distinct leaves look independent, and uniform
inputs are rarely equal. -/
theorem isWeakPRF_ggm {G : Str l → Str l × Str l} (j : Fin l) (size : HasCirc G c) (secure : Pseudorandom (law G) S ε)
    (room : Z + Z * (d * c) ≤ S) (small : Z * (d * ε) + Z ^ 2 / 2 ^ d ≤ 1 / Z) :
    IsWeakPRF (fun z (u : Str d) => ggm G z (List.ofFn u) j) Z := by
  intro ι _ few
  have nonneg : 0 ≤ ε := Indist.nonneg secure
  have distinct_inputs (u : ι → Str d) (distinct : Function.Injective u) :
      (law fun z => (u, fun i => ggm G z (List.ofFn (u i)) j)) ≈[Z, Z * (d * ε)] (unif (ι → F2)).map (u, ·) := by
    have leaves := ggm_prefixFree (S' := Z) (l := d) (p := fun i => List.ofFn (u i)) secure size (by simp)
      (fun _ _ above => distinct (List.ofFn_injective (above.eq_of_length (by simp)))) (le_trans (by gcongr) room)
    have values := leaves.map_proj (f := fun y i => y i j) (by fun_prop) (law_pi_unif fun _ => law_apply j)
    exact (Indist.map_proj values ((IsProj.const u).prodMk .id)).mono le_rfl (by gcongr)
  have collision : ((unif (ι → Str d)).pr fun u => ¬Function.Injective u) ≤ Z ^ 2 / 2 ^ d := by
    refine pr_not_injective.trans ?_
    rw [show (Fintype.card (Str d) : ℝ) = 2 ^ d by simp]
    gcongr
  rw [Pseudorandom, law_prod', unif_prod]
  exact (Indist.bind_bad _ (by positivity) fun u distinct => distinct_inputs u (not_not.1 distinct)).mono le_rfl
    (by linarith)

/-- A generator that gains one bit is enough for the tree, since running it 2l times doubles the seed. -/
theorem exists_weakPRF_of_generator {G : Str l → Str l × F2} (l_pos : 0 < l) (Z_pos : 0 < Z) (size : HasCirc G c)
    (secure : Pseudorandom (law G) S (1 / S)) (room : Z + Z * (d * (2 * l * c)) + 2 * l * c ≤ S)
    (strong : 4 * Z ^ 2 * d * l ≤ S) (long : 2 * Z ^ 3 ≤ 2 ^ d) :
    ∃ f : Str l → Str d → F2, HasCirc (Function.uncurry f) (d * (2 * l * c + 3 * l)) ∧ IsWeakPRF f Z := by
  obtain ⟨split, free⟩ := exists_rewiring (Str (2 * l)) (Str l × Str l) (by simp; omega)
  have doubling_size := free.comp_circ (hasCirc_stream size)
  have doubling_secure := (secure.stream size room).map_proj free (law_bijective split.bijective)
  refine ⟨_, ?_, isWeakPRF_ggm (d := d) ⟨0, l_pos⟩ doubling_size doubling_secure le_rfl ?_⟩
  · exact ((IsProj.apply _).comp_circ (hasCirc_ggm doubling_size)).mono (by simp)
  have half {x y : ℕ} (le : x * (2 * Z) ≤ y) : (x / y : ℝ) ≤ 1 / (2 * Z) := by
    refine div_le_of_le_mul₀ y.cast_nonneg (by positivity) ?_
    rw [one_div, le_inv_mul_iff₀' (by positivity)]
    exact_mod_cast le
  calc _ = (2 * Z * d * l : ℕ) / S + ((Z ^ 2 : ℕ) / (2 ^ d : ℕ) : ℝ) := by push_cast; ring
    _ ≤ 1 / (2 * Z) + 1 / (2 * Z) := add_le_add (half (by linarith)) (half (by linarith))
    _ = 1 / Z := by ring

/-! ## Both together -/

/-- **A one-way function of hardness Z^c gives a Z-secure weak pseudorandom function.** -/
theorem exists_weakPRF_of_oneWay : ∃ c : ℕ, ∀ {X Y : Type} [AddCommGroup X] [Bits X] [LinearBits X] [Finite X]
    [AddCommGroup Y] [Bits Y] [LinearBits Y] {F : X → Y} {T Z : ℕ},
    2 ≤ T → T ≤ Z → len X ≤ T → len Y ≤ T → HasCirc F T → OneWay F (Z ^ c) (1 / (Z : ℝ) ^ c) →
    ∃ (l d : ℕ) (f : Str l → Str d → F2),
      l ≤ T ^ c ∧ d ≤ T ^ c ∧ HasCirc (Function.uncurry f) (T ^ c) ∧ IsWeakPRF f Z := by
  refine ⟨76 * 150, ?_⟩
  intro X Y _ _ _ _ _ _ _ F T Z two_le T_le short_input short_output size hard
  have two_le_Z : 2 ≤ Z := two_le.trans T_le
  -- Write the input and the output as strings.
  obtain ⟨read, read_free⟩ := exists_rewiring (Str (len X)) X (by simp)
  obtain ⟨write, write_free⟩ := exists_rewiring Y (Str (len Y)) (by simp)
  replace hard : OneWay (fun x => write (F (read x))) ((Z ^ 76) ^ 150) (1 / ((Z ^ 76) ^ 150 : ℕ)) := fun A small => by
    rw [← Nat.cast_pow, pow_mul] at hard
    simpa only [← pr_unif_equiv read, write.injective.eq_iff] using
      hard _ (read_free.comp_circ (small.comp_proj write_free))
  -- A preimage can be guessed, so Z is far below 2^T, and inputs of T bits will rarely collide.
  have guess : (Z ^ 76) ^ 150 ≤ Fintype.card (Str (len X)) :=
    Nat.cast_le.1 (le_of_one_div_le_one_div (Nat.cast_pos.2 Fintype.card_pos) hard.one_div_card_le)
  have long : Z ^ 76 ≤ 2 ^ T :=
    (Nat.le_self_pow (by omega) _).trans (guess.trans (by simpa using Nat.pow_le_pow_right two_pos short_input))
  -- The one-way function gives a generator G, and G gives the function f.
  obtain ⟨l, l_pos, l_le, G, G_size, G_secure⟩ := exists_generator_of_oneWay two_le (by monomial_bound two_le_Z)
    short_input short_output (write_free.comp_circ (size.comp_proj read_free)) hard
  have l_le_Z : l ≤ Z ^ 35 := l_le.trans (Nat.pow_le_pow_left T_le _)
  obtain ⟨f, f_size, f_secure⟩ := exists_weakPRF_of_generator (d := T) l_pos (two_pos.trans_le two_le_Z) G_size G_secure
    (by monomial_bound two_le_Z) (by monomial_bound two_le_Z) (le_trans (by monomial_bound two_le_Z) long)
  have polynomial {x : ℕ} (le : x ≤ T ^ 76) : x ≤ T ^ (76 * 150) := by
    rw [pow_mul]
    exact le.trans (Nat.le_self_pow (by omega) _)
  exact ⟨l, T, f, polynomial (by monomial_bound two_le), polynomial (by monomial_bound two_le),
    f_size.mono (polynomial (by monomial_bound two_le)), f_secure⟩

end OwnKey
