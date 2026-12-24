import ConstantNoise.Programming.Sampling
import ConstantNoise.Programming.Tables
import Shared.Probability.RandomSubsets

/-! # Random permutations

The shuffle of Fisher and Yates, stopped after `w` steps, gives `w` values of a uniform permutation. A table records
only the entries that have moved, so the cost does not depend on the number of points. -/

noncomputable section
namespace ConstantNoise
open Complexity Finset Equiv
variable {α ι : Type} [Bits α] {m : ℕ}

/-- The first `w` values are distributed as those of a uniform permutation. -/
def UniformUpTo (w : ℕ) (μ : Law (Perm (Fin m))) : Prop :=
  ∀ φ : Perm (Fin m) → ℝ, (∀ π π' : Perm (Fin m), (∀ i : Fin m, i < w → π i = π' i) → φ π = φ π') → μ.ex φ = (unif _).ex φ

/-- One step of the shuffle: exchange the value at `a` with that at a uniform point from `a` on. -/
theorem UniformUpTo.step {a : Fin m} {μ : Law (Perm (Fin m))} (h : UniformUpTo a μ) (some : (univ.filter (a ≤ ·)).Nonempty) :
    UniformUpTo (a + 1) (μ.bind fun π => (unifOn _ some).map fun j => π * swap a j) := fun φ local_ => by
  simp only [Law.ex_bind, Law.ex_map]
  rw [h, Law.ex_comm]
  · simp only [ex_unif_comp (law_mul_right _) φ, Law.ex_const]
  intro π π' same
  -- The two permutations take the later points to the same set of values.
  have later (j : Fin m) : a ≤ j ↔ a ≤ π'.symm (π j) := by
    rw [← not_lt, ← not_lt, not_iff_not]
    refine ⟨fun lt => by rwa [same j lt, symm_apply_apply], fun lt => ?_⟩
    rwa [π.injective ((same _ lt).trans (π'.apply_symm_apply _))] at lt
  rw [ex_unifOn, ex_unifOn]
  refine congrArg (· / _) (sum_equiv (π.trans π'.symm) (by simpa using later) fun j hj => local_ _ _ fun i hi => ?_)
  replace hj : a ≤ j := by simpa using hj
  rcases (show i ≤ a from Nat.le_of_lt_succ hi).eq_or_lt with rfl | lt
  · simp
  · rw [Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne lt.ne (lt.trans_le hj).ne,
      swap_apply_of_ne_of_ne lt.ne (show i ≠ (π.trans π'.symm) j from (lt.trans_le ((later j).1 hj)).ne), same i lt]

variable [NeZero m]

/-- The function that a table of moved entries stands for. -/
def moved (table : Table (Fin m) (Option (Fin m))) (i : Fin m) : Fin m := (table i).getD i

@[fun_prop] theorem isProj_some {β : Type} [Bits β] {f : α → β} (h : IsProj f) : IsProj fun a => some (f a)
  | .inl _ => const_mem_inputs 1
  | .inr j => h j

theorem updates_moved (small : m ≤ 2 ^ 21) : Updates (fun table (i : Fin m) => (table, moved table i)) 180 := by
  have short := len_fin_le small
  have length : len (Fin m × Option (Fin m)) = len (Fin m) + (1 + len (Fin m)) := by rw [len_prod, Cryptography.len_option]
  exact (Updates.lookup.bind (Computes.small (fun p : Fin m × Option (Fin m) => p.2.getD p.1) (by omega)).updates).mono
    (by rw [Cryptography.len_option]; omega)

/-- Two look-ups and two writes exchange two values. -/
theorem exists_swap (small : m ≤ 2 ^ 21) (a : Fin m) : ∃ next : Table (Fin m) (Option (Fin m)) → Fin m → _,
    Updates (fun table j => (next table j, ())) 540 ∧ ∀ table j, moved (next table j) = moved table ∘ swap a j := by
  have short := len_fin_le small
  have store := Updates.store (K := Fin m) (V := Option (Fin m))
  refine ⟨fun table j => Function.update (Function.update table a (some (moved table j))) j (some (moved table a)), ?_,
    fun table j => funext fun i => ?_⟩
  · exact ((updates_moved small).bind (((updates_moved small).comp_proj (.const a)).bind
      ((store.comp_proj ((IsProj.const a).prodMk (isProj_some IsProj.id.fst.snd))).bind
        (store.comp_proj (IsProj.id.fst.fst.fst.prodMk (isProj_some IsProj.id.fst.snd)))))).mono
      (by rw [Cryptography.len_option]; omega)
  · simp only [Function.comp, swap_apply_def, moved, Function.update_apply]
    split_ifs <;> simp_all

/-- After `w` steps from a blank table, the table stands for a permutation whose first `w` values are uniform. -/
theorem exists_shuffle (small : m ≤ 2 ^ 21) {w : ℕ} (le : w ≤ m) :
    ∃ (f : Table (Fin m) (Option (Fin m)) → α → Law (_ × Unit)) (μ : Law (Perm (Fin m))),
      Performs f (w * 2610) ∧ UniformUpTo w μ ∧ ((fun a => (f blank a).map fun y => moved y.1) = fun _ => μ.map (⇑)) := by
  induction w with
  | zero =>
    refine ⟨_, .pure 1, (IsProj.const ()).computes.updates, fun φ h => ?_, rfl⟩
    rw [Law.ex_congr (unif _) fun π => h π 1 (by simp), Law.ex_const]; rfl
  | succ w ih =>
    obtain ⟨f, μ, cost, uniform, law_f⟩ := ih (by omega)
    let a : Fin m := ⟨w, le⟩
    have some : (univ.filter (a ≤ ·)).Nonempty := ⟨a, by simp⟩
    have : NeZero (m - w) := ⟨by omega⟩
    have short := len_fin_le small
    have short' := len_fin_le (show m - w ≤ 2 ^ 21 by omega)
    let shift (x : Fin (m - w)) : Fin m := ⟨w + x, by omega⟩
    have pick : Samples (fun _ : α × Unit => unifOn _ some) 2070 :=
      (((Samples.fin (m - w) (by omega)).map ((Computes.small shift (by omega)).comp_proj IsProj.id.snd)).mono
        (by omega)).congr fun _ => (law_eq_unifOn_of_injective (X := shift)
          (fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))) some fun j => by
            simp only [mem_filter, mem_univ, true_and, Fin.ext_iff, Fin.le_def, shift, a]
            exact ⟨fun h => ⟨⟨j - w, by omega⟩, Nat.add_sub_cancel' h⟩, fun ⟨x, h⟩ => by omega⟩).symm
    obtain ⟨next, swaps, spec⟩ := exists_swap small a
    refine ⟨_, _, (cost.bind (pick.performs.bind (swaps.performs.comp_proj IsProj.id.snd))).mono (by omega),
      UniformUpTo.step (a := a) uniform some, funext fun x => ?_⟩
    refine Eq.trans (b := ((f blank x).map fun y => moved y.1).bind fun g => (unifOn _ some).map fun j => g ∘ swap a j) ?_
      (by rw [congrFun law_f x]; rfl)
    exact Law.bind_congr (f blank x) fun y => Law.map_congr (unifOn _ some) (spec y.1)

/-- The values of a uniform permutation at distinct points. -/
theorem Samples.permutation [Fintype ι] (small : m ≤ 2 ^ 21) {point : ι → Fin m} (inj : Function.Injective point) :
    Samples (fun _ : α => law fun (π : Perm (Fin m)) i => π (point i)) (Fintype.card ι * 2800 + 1) := by
  have le : Fintype.card ι ≤ m := by simpa using Fintype.card_le_of_injective _ inj
  let first (i : ι) : Fin m := (Fintype.equivFin ι i).castLE le
  obtain ⟨f, μ, cost, uniform, law_f⟩ := exists_shuffle (α := α) small le
  refine ((cost.bind (Updates.reads (f := fun table _ i => moved table (first i)) fun i =>
    (updates_moved small).comp_proj (.const (first i))).performs).fromBlank.mono (by rw [count_table]; omega)).congr
    fun a => Law.ext' fun φ => ?_
  obtain ⟨ρ, hρ⟩ := Perm.exists_extending_pair first point ((Fin.castLE_injective le).comp (Equiv.injective _)) inj
  calc _ = (unif (Perm (Fin m))).ex fun π => φ fun i => π (first i) := by
        rw [ex_law, ← ex_unif_comp (law_mul_right ρ) fun π => φ fun i => π (first i)]
        simp only [Perm.mul_apply, hρ]
    _ = μ.ex fun π => φ fun i => π (first i) :=
        (uniform (fun π => φ fun i => π (first i)) fun π π' same =>
          congrArg φ (funext fun i => same (first i) (Fintype.equivFin ι i).2)).symm
    _ = _ := (congrArg (Law.ex · fun g : Fin m → Fin m => φ fun i => g (first i)) (congrFun law_f a)).symm

/-- The values of a uniform permutation at `w` distinct points form a uniform set. -/
theorem uniformSet_eq_image {n w : ℕ} {point : Fin w → Fin n} (inj : Function.Injective point) :
    uniformSet n w = (law fun (π : Perm (Fin n)) i => π (point i)).map fun rows => univ.image rows := by
  have card : #(univ.image point) = w := by rw [card_image_of_injective _ inj, card_fin]
  have some : (univ.filter fun x : Finset (Fin n) => #x = w).Nonempty := ⟨_, (mem_filter_univ _).2 card⟩
  have image := law_perm_image (univ.image point) (powersetCard_nonempty.2 (card_le_univ _))
  simp only [card, ← univ_filter_card_eq, image_image] at image
  rw [uniformSet, unif_cond _ some, ← image]
  rfl

end ConstantNoise
