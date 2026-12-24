import OwnKey.Background.Blocks
import OwnKey.Background.Distinguishers
import OwnKey.Background.Tables
import OwnKey.Ideal.ManyGames
import OwnKey.Ideal.Permutations
import Shared.Complexity.Math.Sizes
import Shared.Cryptography.Pseudorandom.Basic
import Shared.Probability.Triangular

/-! # A permutation that meets the assumptions, if its size is not bounded

This file tests the definitions, and is not in the paper. Its attackers are circuits that may depend on a random
permutation P but have no gates for it. Against them, P is a circular correlation robust hash function, and its mixed
cipher is pseudorandom and hides its key. All three facts come from one property of P, which is proved with many games,
like Proposition 10.1. -/

noncomputable section
namespace OwnKey
open Complexity Cryptography Function

variable {n S Z b : ℕ} {P : Str n → Str n}

/-- A uniform block k, and the values P(x ⊕ k) for x in A. -/
def shiftedValues (P : Str n → Str n) (A : Finset (Str n)) : Law (Str n × (A → Str n)) :=
  law fun k => (k, fun x => P (x + k))

/-- Any S such values look uniform to circuits of size S, even though these are given k. -/
def LooksRandom (P : Str n → Str n) (S : ℕ) : Prop :=
  ∀ A : Finset (Str n), A.card ≤ S → Pseudorandom (shiftedValues P A) S (1 / S)

/-! ## Some permutation has this property -/

/-- The shift rarely leads to a point at which the permutation is already fixed. -/
theorem close_shiftedValues {τ : List (Str n × Str n)} (possible : Possible (randomPermutation n) τ)
    (A : Finset (Str n)) : Close ((2 * τ.length * A.card + A.card ^ 2) / 2 ^ n)
      ((given (randomPermutation n) τ).bind (shiftedValues · A)) (unif _) := by
  let Fixed (k : Str n) : Prop := ∃ a ∈ τ, ∃ x : A, x + k = a.1
  have rare : (unif _).pr Fixed ≤ τ.length * (Fintype.card A * (1 / Fintype.card (Str n))) :=
    pr_exists_mem_list_le τ fun a => Law.pr_exists_le_card_mul_const _ fun x =>
      (pr_eq_of_unif (law_add_left x.1) a.1).le
  have shift_first : (given (randomPermutation n) τ).bind (shiftedValues · A) =
      (unif _).bind fun k => (given (randomPermutation n) τ).map fun P => (k, fun x : A => P (x + k)) :=
    Law.bind_comm ..
  rw [shift_first, unif_prod]
  refine (Close.bind_of_bad _ (bad := Fixed) (by positivity) fun k fresh =>
    (close_given_permutation possible ((add_left_injective k).comp (Subtype.val_injective (p := (· ∈ A))))
      fun a old x same => fresh ⟨a, old, x, same⟩).map (k, ·)).mono ((add_le_add le_rfl rare).trans_eq ?_)
  simp
  ring

/-- A fixed test succeeds for very few permutations. -/
theorem one_test_of_permutation (pos : 0 < S) {A : Finset (Str n)} (few : A.card ≤ S) (D : Str n × (A → Str n) → F2)
    (room : (2 * (3 * S * (b + 1) * S) * S + S ^ 2) * (2 * S) ≤ 2 ^ n) :
    ((randomPermutation n).pr fun P => 1 / S < |(shiftedValues P A).pr (D · = 1) - (unif _).pr (D · = 1)|) ≤
      1 / 2 ^ b := by
  have real : IsExperiment (fun P => (shiftedValues P A).map D) S :=
    ⟨_, unif (Str n), _, fun k => ((HasQueries.pi fun x : A => .query (x + k)).map fun y => D (k, y)).mono
      (by simpa using few), fun _ => rfl⟩
  have ideal : IsExperiment (fun _ : Str n → Str n => law D) S := ⟨_, unif _, _, fun y => .const (D y), fun _ => rfl⟩
  refine many_games pos real ideal fun τ short possible => ?_
  rw [Law.bind_const]
  refine ((close_shiftedValues possible A).map D).mono ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast le_trans (by gcongr : (2 * τ.length * A.card + A.card ^ 2) * (2 * S) ≤ _) room

/-- There are few sets and few tests, so some permutation passes them all. -/
theorem exists_looksRandom (large : 8 ≤ S) (above : n ≤ S) (room : S ^ 12 ≤ 2 ^ n) :
    ∃ P : Equiv.Perm (Str n), LooksRandom P S := by
  have sets : Describable (fun A : Finset (Str n) => A.card ≤ S) ((n + 1) * S) :=
    .of_finset _ ((card_filter_powerset_card_le Finset.univ S).trans (by rw [pow_mul]; gcongr; simp [pow_succ]))
      (by simp)
  have circuits {A : Finset (Str n)} (few : A.card ≤ S) :=
    describable_circuit (X := Str n × (A → Str n)) (S := S) (w := n + S * n + S + 5) (by simp; gcongr)
  have rare := sets.union_bound (t := 1) fun A few => (circuits few).union_bound fun D _ =>
    one_test_of_permutation (by omega) few D (le_trans (by monomial_bound large) room)
  obtain ⟨P, -, good⟩ := (unif (Equiv.Perm (Str n))).exists_not_of_pr_lt_one (rare.trans_lt (by norm_num))
  exact ⟨P, fun A few D small => not_lt.1 fun wins => good ⟨A, few, D, small, wins⟩⟩

/-! ## The property implies the assumptions -/

namespace LooksRandom
variable {ι : Type} [Fintype ι] {x : ι → Str n}

/-- The values still look uniform after each has passed through a cheap bijection, which may depend on k. -/
theorem masked (h : LooksRandom P S) (distinct : Injective x) {g : ι → Str n → Str n → Str n}
    (cheap : ∀ i, HasCirc (uncurry (g i)) (5 * n)) (bijective : ∀ i k, Bijective (g i k))
    (size : Z + Fintype.card ι * (5 * n + 1) ≤ S) :
    Pseudorandom (law fun k => (k, fun i => g i k (P (x i + k)))) Z (1 / S) := by
  let A := Finset.univ.map ⟨x, distinct⟩
  let point (i : ι) : A := ⟨x i, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩
  let mask (p : Str n × (A → Str n)) := (p.1, fun i => g i p.1 (p.2 (point i)))
  have circuit : HasCirc mask (0 + Fintype.card ι * (5 * n)) := IsProj.id.fst.hasCirc.prodMk <| .pi_const fun i =>
    (cheap i).comp_proj (f := fun p : Str n × (A → Str n) => (p.1, p.2 (point i))) (by fun_prop)
  have uniform : law mask = unif _ :=
    law_pair_unif (Y := fun k (y : A → Str n) i => g i k (y (point i))) law_id fun k =>
      (law_comp (law_restrict (Injective.of_comp (f := Subtype.val) (g := point) distinct))
        fun y i => g i k (y i)).trans (law_pi_unif fun i => law_bijective (bijective i k))
  rw [Nat.mul_succ] at size
  exact ((h A (by simp [A]; omega)).map (.of_eq uniform le_rfl) circuit (S' := Z) (by omega)).mono le_rfl
    (add_zero _).le

theorem circularCorrelationRobust (h : LooksRandom P S) (pos : 0 < Z) (size : Z + Z * (5 * n + 1) ≤ S) :
    CircularCorrelationRobust P Z := fun q few x b distinct => by
  have cheap (i : Fin q) : HasCirc (fun p : Str n × Str n => p.2 + b i • p.1) (5 * n) :=
    (IsProj.id.snd.wiring.add
      ((IsProj.const (b i)).wiring.smul IsProj.id.fst.wiring)).mono (by simp; omega)
  have labels := h.masked (Z := Z) distinct (g := fun i k y => y + b i • k) cheap
    (fun i k => (Equiv.addRight (b i • k)).bijective) (le_trans (by rw [Fintype.card_fin]; gcongr) size)
  exact (labels.map_proj IsProj.id.snd (law_snd id)).mono le_rfl (by gcongr; omega)

/-- The ciphertexts of distinct plaintexts look uniform, for every k' and even when k is given. -/
theorem ciphertexts (h : LooksRandom P S) (distinct : Injective x) (k' : Str n)
    (size : Z + Fintype.card ι * (5 * n + 1) ≤ S) :
    Pseudorandom (law fun k => (k, fun i => mixedCipher P (k, k') (x i))) Z (1 / S) :=
  h.masked distinct (g := fun _ _ y => y ⊞ₙ k')
    (fun _ => (hasCirc_addMod IsProj.id.snd.wiring (IsProj.const k').wiring).mono (by omega))
    (fun _ _ => (addModEquiv k').bijective) size

theorem mixedCipherIsPseudorandom (h : LooksRandom P S) (large : 6 ≤ S) (size : Z + (2 * Z + 1) * (5 * n + 1) ≤ S)
    (room : (2 * Z + 1) ^ 2 * 6 ≤ 2 ^ n) : MixedCipherIsPseudorandom P Z := indist_of_entries fun A few => by
  rw [← Fintype.card_coe] at few
  have cipher : (law fun key (x : A) => mixedCipher P key x) ≈[Z, 1 / S] unif _ := by
    rw [law_prod', ← (unif (Str n)).bind_const (unif (A → Str n))]
    exact .bind _ fun k' => (h.ciphertexts Subtype.val_injective k' (le_trans (by gcongr) size)).map_proj
      IsProj.id.snd (law_snd id)
  have birthday : ((2 * Z + 1 : ℕ) ^ 2 / 2 ^ n : ℝ) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    exact_mod_cast room
  have advantage : (1 / S : ℝ) ≤ 1 / 6 := by gcongr; exact_mod_cast large
  exact (cipher.trans (close_permutation_values Subtype.val_injective few).symm.indist).mono le_rfl (by linarith)

/-- Uniform ciphertexts say nothing about k, and a circuit that is given k can test a guess. -/
theorem hides_first_key (h : LooksRandom P S) (distinct : Injective x) (k' : Str n) {A : (ι → Str n) → Str n}
    (small : HasCirc A Z) (size : Z + 2 * n + Fintype.card ι * (5 * n + 1) ≤ S) :
    ((unif _).pr fun k => A (fun i => mixedCipher P (k, k') (x i)) = k) ≤ 1 / S + 1 / 2 ^ n := by
  have test := (small.comp_proj (IsProj.id (α := Str n × (ι → Str n))).snd).eqTest IsProj.id.fst.wiring
  have guess : ((unif _).pr fun p : Str n × (ι → Str n) => A p.2 = p.1) ≤ 1 / 2 ^ n := by
    rw [← unif_prod_unif, Law.pr_prod']
    exact Law.ex_le_const _ fun y => (Law.pr_mono _ fun _ => Eq.symm).trans (pr_block_eq (A y)).le
  exact (pr_le_of_test (h.ciphertexts distinct k' size) (test.mono (by simp))).trans (by linarith)

theorem keyRecoveryIsHard (h : LooksRandom P S) (pos : 0 < Z) (size : Z + 2 * n + Z * (5 * n + 1) ≤ S)
    (room : (1 + Z ^ 2) * (2 * Z) ≤ 2 ^ n) : KeyRecoveryIsHard P Z := fun A small => by
  have fixed (x : Fin Z → Str n) (distinct : Injective x) :
      ((unif _).pr fun key => A (fun i => (x i, mixedCipher P key (x i))) = key) ≤ 1 / S + 1 / 2 ^ n := by
    rw [← unif_prod_unif, Law.pr_prod']
    exact Law.ex_le_const _ fun k' => (Law.pr_mono _ fun _ => congrArg Prod.fst).trans <|
      h.hides_first_key distinct k' (A := fun y => (A fun i => (x i, y i)).1)
        (IsProj.id.fst.comp_circ (small.comp_proj (by fun_prop))) (by rwa [Fintype.card_fin])
  have birthday : ((unif _).pr fun x : Fin Z → Str n => ¬Injective x) ≤ Z ^ 2 / 2 ^ n :=
    pr_not_injective.trans_eq (by simp)
  calc _ = (unif (Fin Z → Str n)).ex fun x =>
          (unif _).pr fun key => A (fun i => (x i, mixedCipher P key (x i))) = key :=
        Law.ex_comm _ (unif (Fin Z → Str n)) _
    _ ≤ 1 / S + 1 / 2 ^ n + Z ^ 2 / 2 ^ n := (Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one ..)
        fun x distinct => fixed x (not_not.1 distinct)).trans (add_le_add le_rfl birthday)
    _ ≤ 1 / (2 * Z) + 1 / (2 * Z) := by
        rw [add_assoc, ← add_div]
        refine add_le_add (one_div_le_one_div_of_le (by positivity) ?_) ?_
        · exact_mod_cast (by rw [Nat.mul_succ] at size; omega : 2 * Z ≤ S)
        · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          exact_mod_cast room
    _ = 1 / Z := by ring

end LooksRandom

/-- If Z is below a small power of 2^n, then some permutation meets all three assumptions against size Z. -/
theorem exists_secure_permutation {M : ℕ} (pos : 0 < Z) (large : 8 ≤ M) (n_le : n ≤ M) (Z_le : Z ≤ M)
    (room : M ^ 48 ≤ 2 ^ n) : ∃ P : Equiv.Perm (Str n),
      CircularCorrelationRobust P Z ∧ MixedCipherIsPseudorandom P Z ∧ KeyRecoveryIsHard P Z := by
  obtain ⟨P, random⟩ := exists_looksRandom (n := n) (S := M ^ 4) (by monomial_bound large) (by monomial_bound large)
    (by rwa [← pow_mul])
  refine ⟨P, random.circularCorrelationRobust pos ?_, random.mixedCipherIsPseudorandom ?_ ?_ (le_trans ?_ room),
    random.keyRecoveryIsHard pos ?_ (le_trans ?_ room)⟩ <;> monomial_bound large

end OwnKey
