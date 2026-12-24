import ManyRounds.Main
import Shared.Complexity.Circuit.Boolean

/-! # Tests of the definitions

The cipher mixes as the paper says. The assumption holds for few pairs, and fails for four rounds or against large
circuits. The two properties and the two ingredients are not to be had for free. -/

noncomputable section
namespace ManyRounds.Sanity
open Filter Function Complexity Cryptography
open ThreeXors.Paper (Description hintInstance)

/-! ## The cipher -/

/-- The outlined word of Figure 1 takes its left half from c = 1 and its right half from ν = 3, counting from 0. -/
theorem outlined_word {K : Type} (y : Block 5 K) : shiftRows y (4, 2) = ![y (4, 1) 0, y (4, 3) 1] := by
  funext s
  fin_cases s <;> rfl

/-- After two rounds of mixing, every word can affect every other. -/
theorem every_word_affects_every_other {D u : ℕ} (C : Design D u) (β γ : Cell D) (s : Fin 2) :
    C.cipher 3 1 (Pi.single β 1) γ s ≠ C.cipher 3 1 0 γ s := by
  have twice (p) : C.cipher 3 1 p = C.mix 1 (C.mix 0 p) := by simp [Design.cipher, network, Fin.foldl_succ]
  let δ := C.cell 1 (γ s) s (C.column 0 β)
  rw [twice, twice, C.mix_zero, C.mix_zero, Design.mix, Finset.sum_eq_single_of_mem δ (by simp [δ]), C.mix_single,
    ite_eq_left (by simp [δ])]
  · simp [(C.suitable _ _ _).entry_ne_zero]
  · intro δ' here other
    rw [C.mix_single, ite_eq_right, mul_zero]
    exact fun h => other (by simp only [δ, h, ← (Finset.mem_filter.1 here).2, C.cell_column])

/-! ## The assumption -/

/-- One layer of S-boxes, on plaintexts that differ in every cell, gives nearly uniform words. -/
private theorem layer_close_to_uniform {Place W : Type} [Fintype Place] [Fintype W] [Nonempty W] (q : ℕ) :
    Close (Fintype.card Place * (q ^ 2 / Fintype.card W))
      (law fun (ω : (Place → Equiv.Perm W) × (Fin q → Place → W)) i => (ω.2 i, fun β => ω.1 β (ω.2 i β)))
      (unif (Fin q → (Place → W) × (Place → W))) := by
  rw [law_prod', ← law_bijective
    (Equiv.arrowProdEquivProdArrow (Fin q) (fun _ => Place → W) fun _ => Place → W).symm.bijective, law_prod]
  have swap : (law fun (y : Place → Fin q → W) i β => y β i) = unif _ := law_bijective (Equiv.piComm _).bijective
  have outputs {p : Fin q → Place → W} (distinct : ∀ β, Injective (p · β)) :
      Close (Fintype.card Place * (q.choose 2 / Fintype.card W))
        (law fun (S : Place → Equiv.Perm W) i β => S β (p i β)) (unif _) := by
    have := (Close.pi fun β => close_perm_comp (distinct β)).map fun y i β => y β i
    rw [← law_pi_eq_pi fun β (S : Equiv.Perm W) i => S (p i β), ← unif_pi, unif_map, swap] at this
    simpa using this
  have collide : ((unif (Fin q → Place → W)).pr fun p => ∃ β, ¬Injective (p · β)) ≤
      Fintype.card Place * (q.choose 2 / Fintype.card W) := by
    rw [← pr_unif_comp swap]
    exact Law.pr_exists_le_card_mul_const _ fun β => by
      simpa using (pr_unif_comp (law_apply (K := fun _ : Place => Fin q → W) β) _).trans_le pr_not_injective_le_choose
  refine (Close.bind_of_bad _ (bad := fun p => ∃ β, ¬Injective (p · β)) (by positivity) fun p distinct =>
    (outputs fun β => not_not.1 fun h => distinct ⟨β, h⟩).map fun y i => (p i, y i)).mono ?_
  grw [collide, ← mul_add, ← add_div, Nat.cast_choose_two]
  gcongr
  linarith [q.cast_nonneg (α := ℝ)]

/-- The assumption holds, against every size, for about √N/D pairs. -/
theorem few_pairs_reveal_nothing {D u r q : ℕ} (C : Design D u) (rounds : 1 ≤ r) (wide : D ≠ 0)
    (few : 3 * (D ^ 2 + 1) * q ^ 2 ≤ 4 ^ u) (Z : ℕ) : KPA (C.cipher r) q Z := by
  induction r, rounds using Nat.le_induction generalizing Z with
  | succ r _ ih => exact (another_round_is_safer D).choose_spec u C r q Z (ih _)
  | base =>
    have real := layer_close_to_uniform (Place := Cell D) (W := Word C.K) q
    have ideal := permutation_close_to_uniform (X := State D C.K) (Fin q)
    rw [← law_equiv ((Equiv.funUnique (Fin 1) _).prodCongr (.refl _)), Design.card_cell, C.card_word] at real
    rw [C.card_state, Fintype.card_fin] at ideal
    rw [KPA, knownPairs_eq, knownPairs_eq]
    have same (key p) : C.cipher 1 key p = fun β => key 0 β (p β) := by simp [Design.cipher, network, Fin.foldl_succ]
    simp only [same]
    refine ((real.trans ideal.symm).mono ?_).indist
    have long : ((4 ^ u : ℕ) : ℝ) ≤ ((4 ^ u) ^ D ^ 2 : ℕ) := Nat.cast_le.2 (Nat.le_self_pow (by positivity) _)
    have few : (3 * ((D ^ 2 : ℕ) + 1) * q ^ 2 : ℝ) ≤ (4 ^ u : ℕ) := by exact_mod_cast few
    grw [← long, ← add_one_mul, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

/-- A large circuit tries all keys. -/
private theorem search_breaks {Key X : Type} [Fintype Key] [Nonempty Key] [Fintype X] [Nonempty X] [Bits X] [Faithful X]
    (E : Key → X → X) {q : ℕ} (enough : 3 * Fintype.card Key ≤ Fintype.card X ^ q) (birthday : 4 * q ^ 2 ≤ Fintype.card X) :
    ∃ Z, ¬KPA E q Z := by
  classical
  let explained (z : Fin q → X × X) : Prop := ∃ k, ∀ i, E k (z i).1 = (z i).2
  obtain ⟨Z, size⟩ : ∃ Z, HasCirc (fun z => if explained z then (1 : F2) else 0) Z := ⟨_, .table _⟩
  refine ⟨Z, fun secure => ?_⟩
  have gap := secure _ size
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not, knownPairs_eq, pr_law] at gap
  rw [Law.pr_eq_one _ fun ω => ⟨ω.1, fun _ => rfl⟩] at gap
  have ideal := (permutation_close_to_uniform (X := X) (Fin q)).pr_le explained
  have chance : (unif _).pr explained ≤ Fintype.card Key * (1 / Fintype.card X) ^ q :=
    Law.pr_exists_le_card_mul_const _ fun k => by
      rw [pr_unif_forall fun z : X × X => E k z.1 = z.2, pr_unif_prod, Fintype.card_fin]
      simp only [eq_comm (a := E k _), pr_unif_eq, Law.ex_const, le_refl]
  have pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  have : (Fintype.card Key * (1 / Fintype.card X) ^ q : ℝ) ≤ 1 / 3 := by
    rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact_mod_cast enough
  have : ((Fintype.card (Fin q)) ^ 2 / Fintype.card X : ℝ) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ pos (by positivity), one_mul, mul_comm, Fintype.card_fin]
    exact_mod_cast birthday
  rw [pr_law] at ideal
  linarith [(abs_le.1 gap).2]

/-- With rN + 1 pairs, security rests on the size of the attacker. -/
theorem large_circuits_break_the_cipher {D u r : ℕ} (C : Design D u) (wide : 2 ≤ D) (long : 2 * r + 2 ≤ 4 ^ u) :
    ∃ Z, ¬KPA (C.cipher r) (r * 4 ^ u + 1) Z := by
  classical
  have four : (4 ^ u) ^ 4 ≤ (4 ^ u) ^ D ^ 2 := Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_left wide 2)
  refine search_breaks _ ?_ ?_
  · rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_perm, C.card_state, C.card_word, Design.card_cell, Fintype.card_fin,
      pow_succ, mul_comm 3]
    generalize 4 ^ u = N at *
    refine Nat.mul_le_mul ?_ (le_trans (le_trans (by decide) (Nat.pow_le_pow_left (show 2 ≤ N by omega) 4)) four)
    grw [N.factorial_le_pow]
    show ((N ^ N) ^ D ^ 2) ^ r ≤ (N ^ D ^ 2) ^ (r * N)
    exact le_of_eq (by ring)
  · rw [C.card_state]
    generalize 4 ^ u = N at *
    calc 4 * (r * N + 1) ^ 2 = (2 * r * N + 2) ^ 2 := by ring
      _ ≤ (N * N) ^ 2 := Nat.pow_le_pow_left (by nlinarith) 2
      _ ≤ _ := (by ring : (N * N) ^ 2 = N ^ 4).trans_le four

/-- The hypothesis of Theorem 1.1 holds with about √N/D pairs in place of N^(θD²). -/
theorem hypothesis_holds_for_few_pairs {r D : ℕ} (rounds : 1 ≤ r) (odd : Odd D) : ∀ᶠ u in atTop,
    ∃ (K : BinaryField u) (M : ℕ → Fin D → Fin 2 → Matrix (Fin D) (Fin D) K), (∀ j c s, IsSuitable (M j c s)) ∧
      ∀ q, 3 * (D ^ 2 + 1) * q ^ 2 ≤ 4 ^ u → ∀ Z, KPA (cipher r M) q Z := by
  filter_upwards [designs_exist D] with u ⟨C⟩
  obtain ⟨column, latin, matrix, suitable, name, same⟩ := shifts_form_a_latin_square D u odd C.K C.matrix C.suitable
  exact ⟨C.K, C.matrix, C.suitable, fun q few Z =>
    (few_pairs_reveal_nothing ⟨C.K, column, latin, matrix, suitable⟩ rounds odd.pos.ne' few Z).rename
      (.piCongrRight fun _ => name.symm.arrowCongr (.refl _)) (name.symm.arrowCongr (.refl _))
      (show IsProj fun (x : State D C.K) p => x (name p) by fun_prop) (same r)⟩

/-- It fails for four rounds or fewer. -/
theorem hypothesis_fails_for_four_rounds {r : ℕ} (few : r ≤ 4) {θ : ℝ} (pos : 0 < θ) : ∀ᶠ D in atTop, Odd D →
    ¬∀ J : ℕ, ∀ᶠ u in atTop, ∃ (K : BinaryField u) (M : ℕ → Fin D → Fin 2 → Matrix (Fin D) (Fin D) K),
      (∀ j c s, IsSuitable (M j c s)) ∧ KPA (cipher r M) (plaintexts θ D u) ((4 ^ u) ^ J) := by
  filter_upwards [four_rounds_are_broken r few θ pos] with D ⟨J, broken⟩ odd secure
  obtain ⟨u, broken, K, M, suitable, secure⟩ := (broken.and (secure J)).exists
  obtain ⟨C, secure⟩ := exists_secure_design odd suitable secure
  exact broken C _ id secure

/-! ## Matrices that are not suitable -/

section
variable {D : ℕ} {K : Type} [Field K]

theorem zero_entry_is_not_suitable {M : Matrix (Fin D) (Fin D) K} {i k : Fin D} (zero : M i k = 0) : ¬IsSuitable M :=
  fun h => h.entry_ne_zero i k zero

theorem subfield_entries_are_not_suitable {M : Matrix (Fin (D + 2)) (Fin (D + 2)) K} {F : Subfield K} (proper : F ≠ ⊤)
    (entries : ∀ i k, M i k ∈ F) : ¬IsSuitable M := fun h =>
  proper (h.crossRatio 0 1 0 1 Fin.zero_ne_one Fin.zero_ne_one F
    (F.div_mem (F.mul_mem (entries ..) (entries ..)) (F.mul_mem (entries ..) (entries ..))))

end

/-! ## The two ingredients -/

/-- The class of all functions of n bits needs 2^(n - z)/k products, since the tables determine the function. -/
theorem all_functions_need_many_products {n m k z : ℕ} (h : IsSumOfProducts (fun f : Str n → F2 => f) m k z) :
    2 ^ n ≤ m * k * 2 ^ z := by
  obtain ⟨reads, sum⟩ := h
  choose table sum using sum
  have determined : Injective table := fun f g same => funext fun x => (sum f x).trans (same ▸ (sum g x).symm)
  have count := Fintype.card_le_of_injective table determined
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul] at count
  exact ((Nat.pow_le_pow_iff_right one_lt_two).1 count).trans_eq (by ring)

/-- Proposition 8.3 allows L = 2^(y/2F), so sizes of about 2^(n^(1/2F)) for n = 2^y hidden bits. -/
theorem large_levels_are_allowed {F : ℕ} (pos : 0 < F) : ∀ᶠ y in atTop, F * (2 ^ (y / (F * 2)) + y) ≤ 2 ^ (y / F) :=
  eventually_le_two_pow_div F pos

/-- The dialogue has questions in every stage, for example about the input 0. -/
theorem questions_exist {D u R : ℕ} {C : Design D u} (L : Lists C R) (j : ℕ) (c : Fin D) : Nonempty (L.Question j) :=
  ⟨⟨⟨c, 0, 0, 0, 0⟩, 0, Allowed.zero, rfl, C.cell j c 0 c, C.column_cell .., 0,
    by simpa [Lists.asked] using .inr (.inr (.inr ⟨0, L.zero_mem_references 0⟩)), false, by simp⟩⟩

/-- A solver may try all hidden bits that begin with 1, and see whether any of them explains the first label for 1. With
probability 1/3 it says 0 without searching. This makes its error at most 1/3 in both cases. -/
private theorem solved_by_search {n s : ℕ} [NeZero n] : ∃ A : Fin 3 → _ → F2, ∀ (g : Description n s (n * n)) x,
    2 / 3 ≤ (unif (Fin 3)).ex fun j => (law (hintInstance g x)).pr fun view => A j view = x 0 := by
  let label (g : Description n s (n * n)) (x : Str n) : Str n := fun j => g.run x (finProdFinEquiv (0, j))
  let search (view : Description n s (n * n) × (Fin n → F2 → Str n)) : F2 :=
    if ∃ x, x 0 = 1 ∧ view.2 0 1 = label view.1 x then 1 else 0
  refine ⟨![0, search, search], fun g x => ?_⟩
  rcases F2.eq_zero_or_one (x 0) with first | first
  · have uniform : (law fun z : Fin n → F2 → Str n => z 0 1) = unif (Str n) :=
      (law_comp (law_apply (K := fun _ => F2 → Str n) 0) (· 1)).trans (law_apply (K := fun _ => Str n) 1)
    have explained : ((unif (Str n)).pr fun l => ∃ x, x 0 = 1 ∧ l = label g x) ≤ 1 / 2 :=
      calc _ ≤ ∑ x, (unif (Str n)).pr fun l => x 0 = 1 ∧ l = label g x := Law.pr_exists_le ..
        _ = (unif (Str n)).pr fun x => x 0 = 1 := by
          rw [Law.pr_eq, Law.ex_eq_sum]
          exact Finset.sum_congr rfl fun x _ => by by_cases one : x 0 = 1 <;> simp [one, pr_unif_eq]
        _ = 1 / 2 := by simpa using pr_eq_of_unif (law_apply (K := fun _ : Fin n => F2) 0) 1
    have fails : 1 / 2 ≤ (unif _).pr fun z => search (hintInstance g x z) = 0 := by
      simp only [search, hintInstance, first, one_ne_zero, ite_false, one_ne_zero.ite_eq_right_iff, Law.pr_not]
      linarith [(pr_unif_comp uniform _).trans_le explained]
    simp [ex_unif (Fin 3), Fin.sum_univ_three, first, pr_law]
    linarith
  · have finds (z) : search (hintInstance g x z) = 1 := ite_eq_left ⟨x, first, by simp [hintInstance, first, label]⟩
    norm_num [ex_unif (Fin 3), Fin.sum_univ_three, first, pr_law, finds, Matrix.cons_val_two]

/-- The hint problem is hard only because the solver is small. -/
theorem large_circuits_solve_the_hint_problem (y : ℕ) : ∃ L, ¬HintIsHard y L := by
  obtain ⟨A, solves⟩ := solved_by_search (n := 2 ^ y) (s := (2 ^ y) ^ 3)
  obtain ⟨Z, size⟩ : ∃ Z, ∀ j, HasCirc (A j) Z := ⟨_, fun _ => .table _⟩
  refine ⟨Z + 3, fun hard => ?_⟩
  obtain ⟨g, x, fails⟩ := hard (fun view => law (A · view))
    ⟨2, A, fun j => (size j).mono ((Nat.le_add_right Z 3).trans Nat.lt_two_pow_self.le), fun _ => rfl⟩
  have small : (1 : ℝ) / 2 ^ (Z + 3) ≤ 1 / 2 ^ 3 := one_div_pow_le_one_div_pow_of_le one_le_two (Nat.le_add_left 3 Z)
  have swapped : ((law (hintInstance g x)).bind fun view => law (A · view)).pr (· = x 0) =
      (unif (Fin 3)).ex fun j => (law (hintInstance g x)).pr fun view => A j view = x 0 := Law.ex_comm ..
  linarith [solves g x]

end ManyRounds.Sanity
