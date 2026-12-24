import DecodingToLWE.Definitions.Problems
import DecodingToLWE.Preliminaries.Probability.Conditioning

/-! # Regular vectors (Definition 6.1)

Only two things matter about a uniform regular vector: it chooses one position in each block, and it is symmetric within the
blocks. This file checks both for `regular`, the law in the statements. -/

noncomputable section
namespace DecodingToLWE
open Classical Complexity Cryptography

/-! ## Any blocks -/

section
variable {R I N : Type}

/-- The vector `x` has a 1 at one position of each block, and is 0 elsewhere. -/
def Selects [Zero R] [One R] (block : N → I) (x : N → R) : Prop :=
  ∃ pick : I → N, (∀ i, block (pick i) = i) ∧ ∀ j, (pick (block j) = j → x j = 1) ∧ (pick (block j) ≠ j → x j = 0)

/-- The permutations that keep every position in its block. -/
abbrev BlockPerm (block : N → I) := {π : Equiv.Perm N // ∀ j, block (π j) = block j}

instance (block : N → I) : Nonempty (BlockPerm block) := ⟨⟨1, fun _ => rfl⟩⟩

/-- `σ` is the law of a uniform regular vector for these blocks. -/
structure IsRegularLaw [Zero R] [One R] (block : N → I) (σ : Law (N → R)) : Prop where
  selects : Always σ (Selects block)
  symmetric : ∀ (π : BlockPerm block) (F : (N → R) → ℝ), (σ.ex fun x => F (x ∘ π.1)) = σ.ex F

variable [Zero R] [One R] {block : N → I} {x y : N → R}

/-- Two regular vectors differ by one swap in each block. -/
theorem Selects.exists_perm (hx : Selects block x) (hy : Selects block y) : ∃ π : BlockPerm block, x ∘ π.1 = y := by
  obtain ⟨p, hp, hx⟩ := hx
  obtain ⟨q, hq, hy⟩ := hy
  let swap (j : N) := Equiv.swap (p (block j)) (q (block j)) j
  have stays (j : N) : block (swap j) = block j := by
    simp only [swap, Equiv.swap_apply_def]; split_ifs <;> simp only [hp, hq]
  have twice (j : N) : swap (swap j) = j := by
    show Equiv.swap (p (block (swap j))) (q (block (swap j))) (swap j) = j
    rw [stays]; exact Equiv.swap_apply_self ..
  refine ⟨⟨Function.Involutive.toPerm swap twice, stays⟩, funext fun j => ?_⟩
  have chosen : p (block (swap j)) = swap j ↔ q (block j) = j := by
    rw [stays, ← (Equiv.swap (p (block j)) (q (block j))).injective.eq_iff (a := q (block j)), Equiv.swap_apply_right]
  by_cases h : q (block j) = j
  · exact ((hx _).1 (chosen.2 h)).trans ((hy j).1 h).symm
  · exact ((hx _).2 (mt chosen.1 h)).trans ((hy j).2 h).symm

/-- So permuting each block of any regular vector gives a uniform one. -/
theorem IsRegularLaw.shuffle [Finite N] {σ : Law (N → R)} (h : IsRegularLaw block σ) (hx : Selects block x) (F : (N → R) → ℝ) :
    ((unif (BlockPerm block)).ex fun π => F (x ∘ π.1)) = σ.ex F := by
  rw [← ex_const (unif (BlockPerm block)) (σ.ex F), ← ex_congr (h.symmetric · F), ex_comm]
  refine (ex_const σ _).symm.trans (ex_congr_supp fun y hy => ?_)
  obtain ⟨ρ, rfl⟩ := hx.exists_perm (h.selects y hy)
  let after (π : BlockPerm block) : BlockPerm block := ⟨ρ.1 * π.1, fun j => (ρ.2 _).trans (π.2 j)⟩
  have injective : Function.Injective after := fun _ _ e => Subtype.ext (mul_left_cancel (congrArg Subtype.val e))
  exact (ex_unif_bijective (Finite.injective_iff_bijective.1 injective) fun π => F (x ∘ π.1)).symm

end

/-! ## The blocks of the statements -/

variable {n w : ℕ}

/-- The block of a position. -/
def blockOf (pos : 0 < w) (j : Fin n) : Fin w := ⟨j % w, Nat.mod_lt _ pos⟩

/-- There are regular strings, so the conditioning in the definition of `regular` makes sense. -/
theorem onePerBlock_first (le : w ≤ n) : OnePerBlock w fun j : Fin n => if j.val < w then 1 else 0 := fun i hi =>
  ⟨⟨i, by omega⟩, ⟨Nat.mod_eq_of_lt hi, ite_eq_left hi⟩, fun j ⟨block, one⟩ => by
    have small : j.val < w := by_contra fun large => zero_ne_one ((ite_eq_right large).symm.trans one)
    exact Fin.ext ((Nat.mod_eq_of_lt small).symm.trans block)⟩

/-- `regular` chooses one position in each block, and is symmetric within the blocks. -/
theorem regular_isRegular (R : Type) [Semiring R] (pos : 0 < w) (le : w ≤ n) : IsRegularLaw (blockOf pos) (regular R n w) where
  selects := Always.map fun x hx => by
    have one : OnePerBlock w x := of_mass_cond (pr_unif_pos ⟨_, onePerBlock_first le⟩) hx
    choose pick chosen unique using fun i : Fin w => one i i.2
    refine ⟨pick, fun i => Fin.ext (chosen i).1, fun j => ⟨fun e => ?_, fun ne => ?_⟩⟩
    · show ((x j).val : R) = 1
      rw [← e, (chosen _).2]; exact Nat.cast_one
    · have zero : x j = 0 := (by decide : ∀ a : F2, a ≠ 1 → a = 0) _ fun e => ne (unique (blockOf pos j) j ⟨rfl, e⟩).symm
      show ((x j).val : R) = 0
      rw [zero]; exact Nat.cast_zero
  symmetric π F := by
    have stable (π : BlockPerm (blockOf (n := n) pos)) (x : Str n) (h : OnePerBlock w x) : OnePerBlock w (x ∘ π.1) := by
      intro i hi
      obtain ⟨j, ⟨block, one⟩, unique⟩ := h i hi
      obtain ⟨j, rfl⟩ := π.1.surjective j
      exact ⟨j, ⟨(congrArg Fin.val (π.2 j)).symm.trans block, one⟩, fun k hk =>
        π.1.injective (unique _ ⟨(congrArg Fin.val (π.2 k)).trans hk.1, hk.2⟩)⟩
    have undo (x : Str n) : (x ∘ π.1) ∘ π.1.symm = x := funext fun j => congrArg x (π.1.apply_symm_apply j)
    have same := map_unif_cond (φ := fun x : Str n => x ∘ π.1) (E := OnePerBlock w) (G := OnePerBlock w) π.1.bijective.comp_right
      (fun x => ⟨fun h => undo x ▸ stable ⟨π.1.symm, fun j => by rw [← π.2, Equiv.apply_symm_apply]⟩ _ h, stable π x⟩)
      _ (onePerBlock_first le)
    exact congrArg (Law.ex · fun x : Str n => F fun j => ((x j).val : R)) same

/-- A regular vector is the indicator of a set of `w` positions. -/
theorem exists_set_of_regular {R : Type} [Semiring R] (pos : 0 < w) (le : w ≤ n) {x : Fin n → R}
    (h : x ∈ (regular R n w).support) : ∃ T : Finset (Fin n), T.card = w ∧ x = fun j => if j ∈ T then 1 else 0 := by
  obtain ⟨pick, inBlock, values⟩ := always_iff.1 (regular_isRegular R pos le).selects x h
  refine ⟨Finset.univ.image pick, ?_, funext fun j => ?_⟩
  · rw [Finset.card_image_of_injective _ (Function.LeftInverse.injective inBlock), Finset.card_univ, Fintype.card_fin]
  · by_cases chosen : j ∈ Finset.univ.image pick
    · rw [ite_eq_left chosen]
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 chosen
      exact (values _).1 (congrArg pick (inBlock i))
    · rw [ite_eq_right chosen]
      exact (values j).2 fun e => chosen (Finset.mem_image.2 ⟨_, Finset.mem_univ _, e⟩)

end DecodingToLWE
