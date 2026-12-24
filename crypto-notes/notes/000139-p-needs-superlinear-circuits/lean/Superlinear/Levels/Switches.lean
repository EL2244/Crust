import Superlinear.Levels.Keys
import Superlinear.Predictors.Butterfly
import Shared.LinearAlgebra.Binomial

/-! # The labels that a butterfly can route (Definition 18.3, and Step 3 of Lemma 18.4)

The predictor that we are given is good on average over the settings of the switches, and a layer needs one that is good
on average over all arrays of labels. A setting gives labels, namely the destinations of the items, and these labels
determine the setting. There are so many settings that uniform labels come from one of them with probability at least
`1 / 4 ^ r` for each position. That is exponentially small, but so was the correlation.

There are lists `T`, whose addresses have `r` digits of `u` bits. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
set_option synthInstance.maxSize 4096
variable {T : Type} {r u : ℕ}

/-- The labels of a setting: the address to which the butterfly takes each item. -/
def labelsOf (σ : Switches T r u) (p : Position T r u) : Address r u := (σ.perm p).2

/-- The permutation that the first `n` layers compute. -/
def firstLayers (σ : Switches T r u) (n : ℕ) : Equiv.Perm (Position T r u) :=
  ((List.finRange r).take n).foldl (fun π s => π.trans (σ s).1) (Equiv.refl _)

/-! ## The labels determine the switches -/

section
variable (σ : Switches T r u)

theorem firstLayers_succ (s : Fin r) (p : Position T r u) : firstLayers σ (s + 1) p = (σ s).1 (firstLayers σ s p) := by
  rw [firstLayers, List.take_succ_eq_append_getElem (by simp), List.foldl_append, List.getElem_finRange]
  rfl

theorem firstLayers_all : firstLayers σ r = σ.perm := by
  rw [firstLayers, List.take_of_length_le (by simp)]
  rfl

/-- The layers from `n` up to `m` keep an item in its list, and change only their own digits. -/
theorem firstLayers_keeps {n m : ℕ} (le : n ≤ m) (inside : m ≤ r) (p : Position T r u) :
    (firstLayers σ m p).1 = (firstLayers σ n p).1 ∧
      ∀ t : Fin r, t.val < n ∨ m ≤ t.val → (firstLayers σ m p).2 t = (firstLayers σ n p).2 t := by
  induction m, le using Nat.le_induction with
  | base => exact ⟨rfl, fun _ _ => rfl⟩
  | succ m le ih =>
    obtain ⟨list, digits⟩ := ih (by omega)
    obtain ⟨list', digits'⟩ := (σ ⟨m, inside⟩).2 (firstLayers σ m p)
    rw [firstLayers_succ σ ⟨m, inside⟩]
    refine ⟨list'.trans list, fun t outside => ?_⟩
    exact (digits' t (Fin.ne_of_val_ne (by dsimp only; omega))).trans (digits t (by omega))

/-- The labels of a setting describe its permutation. -/
theorem goal_labelsOf : (Cells.arrays T (Address r u)).goal (labelsOf σ) = σ.perm :=
  funext fun p => Prod.ext (firstLayers_all σ ▸ (firstLayers_keeps σ r.zero_le le_rfl p).1.symm) rfl

/-- On its way, an item has the first digits of its label and the last digits of its start. -/
theorem firstLayers_eq {n : ℕ} (inside : n ≤ r) (τ : T) (i : Address r u) :
    firstLayers σ n (τ, i) = (τ, afterLayers n (fun a => labelsOf σ (τ, a)) i) := by
  have before := firstLayers_keeps σ n.zero_le inside (τ, i)
  have after := firstLayers_keeps σ inside le_rfl (τ, i)
  refine Prod.ext before.1 (funext fun t => ?_)
  dsimp only [afterLayers]
  split_ifs with corrected
  · rw [labelsOf, ← firstLayers_all, after.2 t (.inl corrected)]
  · exact before.2 t (by omega)

/-- So the labels say what each layer does. -/
theorem switch_afterLayers (s : Fin r) (τ : T) (i : Address r u) :
    (σ s).1 (τ, afterLayers s (fun a => labelsOf σ (τ, a)) i) =
      (τ, afterLayers (s + 1) (fun a => labelsOf σ (τ, a)) i) := by
  rw [← firstLayers_eq σ s.2.le, ← firstLayers_succ, firstLayers_eq σ s.2]

/-- The keys that are found from the labels of a setting are those that the predictor expects. -/
theorem switched_labelsOf {K : Type} (keys : Position T r u → K) (s : Fin r) (τ : T) :
    Switched s (fun a => labelsOf σ (τ, a)) (fun a => keys (τ, a)) fun a => keys ((σ s).1.symm (τ, a)) := by
  refine ⟨Function.Injective.bijective_of_finite fun i j collide => ?_, fun i => congrArg keys ?_⟩
  · have same : firstLayers σ (s + 1) (τ, i) = firstLayers σ (s + 1) (τ, j) := by
      rw [firstLayers_eq σ s.2, firstLayers_eq σ s.2, collide]
    exact congrArg Prod.snd ((firstLayers σ (s + 1)).injective same)
  · exact (σ s).1.symm_apply_eq.2 (switch_afterLayers σ s τ i).symm

end

theorem labelsOf_injective : Function.Injective (labelsOf : Switches T r u → _) := by
  refine fun σ σ' same => funext fun s => Subtype.ext (Equiv.ext fun p => ?_)
  obtain ⟨⟨τ, i⟩, rfl⟩ := (firstLayers σ s).surjective p
  rw [firstLayers_eq σ s.2.le, switch_afterLayers, same, switch_afterLayers]

/-! ## Counting the settings -/

variable [Fintype T] [DecidableEq T]

/-- One layer has at least `2 ^ u / 4` settings for each position. Each line along its digit can be permuted freely, and
`n!` is at least `(n / 4) ^ n`. -/
theorem many_layers (s : Fin r) [Fintype {π : Equiv.Perm (Position T r u) // AlongDigit s π}] :
    (2 ^ u) ^ Fintype.card (Position T r u) ≤
      4 ^ Fintype.card (Position T r u) * Fintype.card {π : Equiv.Perm (Position T r u) // AlongDigit s π} := by
  classical
  let Line := T × ({t // t ≠ s} → Word u)
  let onLine : Position T r u ≃ Line × Word u :=
    ((Equiv.refl T).prodCongr ((Equiv.funSplitAt s (Word u)).trans (Equiv.prodComm _ _))).trans
      (Equiv.prodAssoc _ _ _).symm
  have along (f : Line → Equiv.Perm (Word u)) :
      AlongDigit s (onLine.trans ((Equiv.prodCongrRight f).trans onLine.symm)) := fun p => by
    have sameLine := congrArg Prod.fst (onLine.apply_symm_apply (Equiv.prodCongrRight f (onLine p)))
    exact ⟨congrArg (fun l : Line => l.1) sameLine, fun t other => congrFun (congrArg Prod.snd sameLine) ⟨t, other⟩⟩
  let layer (f : Line → Equiv.Perm (Word u)) : {π : Equiv.Perm (Position T r u) // AlongDigit s π} := ⟨_, along f⟩
  have injective : Function.Injective layer := fun f g same => funext fun l => Equiv.ext fun x => by
    simpa [layer] using congrArg (fun π => π.1 (onLine.symm (l, x))) same
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Fintype.card_le_of_injective _ injective))
  rw [Fintype.card_congr onLine, Fintype.card_prod Line, Fintype.card_fun (α := Line), Fintype.card_perm, card_word,
    Nat.pow_mul', Nat.pow_mul' 4, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left ((Nat.pow_self_le_three_pow_mul_factorial _).trans (by gcongr; omega)) _

/-- There are at most `4 ^ r` times as many arrays of labels as settings, for each position. -/
theorem many_switches [Fintype (Switches T r u)] : Fintype.card (Position T r u → Address r u) ≤
    2 ^ (2 * r * Fintype.card (Position T r u)) * Fintype.card (Switches T r u) := by
  classical
  calc Fintype.card (Position T r u → Address r u) = ∏ _s : Fin r, (2 ^ u) ^ Fintype.card (Position T r u) := by
        rw [Fintype.card_fun, Fintype.card_fun (α := Fin r), card_word, prod_const, card_univ, pow_right_comm]
    _ ≤ ∏ s : Fin r,
          4 ^ Fintype.card (Position T r u) * Fintype.card {π : Equiv.Perm (Position T r u) // AlongDigit s π} :=
        prod_le_prod fun s _ => many_layers s
    _ = _ := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Fintype.card_pi, pow_right_comm, Nat.pow_mul,
          Nat.pow_mul]
        exact congrArg _ (@Fintype.card_congr' _ _ (_) (_) rfl)

/-- **Step 3 of Lemma 18.4.** The mean of a nonnegative function over all labels is not much smaller than its mean over
the labels of a random setting. -/
theorem le_ex_labels {f : (Position T r u → Address r u) → ℝ} {μ : ℕ} (nonneg : ∀ α, 0 ≤ f α)
    (mean : 1 / 2 ^ μ ≤ (unif (Switches T r u)).ex fun σ => f (labelsOf σ)) :
    1 / 2 ^ (μ + 2 * r * Fintype.card (Position T r u)) ≤ (unif (Position T r u → Address r u)).ex f := by
  have := Fintype.ofFinite (Switches T r u)
  have many : (Fintype.card (Position T r u → Address r u) : ℝ) ≤
    2 ^ (2 * r * Fintype.card (Position T r u)) * Fintype.card (Switches T r u) := by exact_mod_cast many_switches
  have among : ∑ σ : Switches T r u, f (labelsOf σ) ≤ ∑ α, f α :=
    (sum_map univ ⟨_, labelsOf_injective⟩ f).symm.trans_le (sum_le_univ_sum_of_nonneg nonneg)
  rw [pow_add, ← div_div]
  refine (div_le_div_of_nonneg_right mean (by positivity)).trans ?_
  rw [ex_unif, ex_unif, div_div, mul_comm (Fintype.card _ : ℝ)]
  exact div_le_div₀ (sum_nonneg fun α _ => nonneg α) among (Nat.cast_pos.2 Fintype.card_pos) many

end Superlinear.Recursion
