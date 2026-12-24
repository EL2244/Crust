import Shared.Cryptography.Noise.ManySecrets
import Shared.Cryptography.Pseudorandom.Basic
import Shared.Probability.Triangular
import WeightedVote.Definitions.Trees

/-!
# A tree looks like one large random table

Take two random tables, read the entries of one as keys and those of the other as inputs, and apply the weak function to
all pairs. The result looks like a random table whose index is twice as long. A tree repeats this.

The paper answers an attacker's queries one at a time. Here the reduction handles whole tables, so no oracle is needed.
It can afford this, because at the height that is chosen against an attacker of polynomial or quasi-polynomial size, the
table at the root also has such a size.
-/

noncomputable section
namespace WeightedVote
open Complexity Cryptography Fintype

variable {S T Q t : ℕ} {ε : ℝ}

/-! ## One node -/

/-- The values of a weak PRF, for many random keys on the same random inputs, form a pseudorandom matrix. This is a hybrid
argument over the keys. -/
theorem pseudorandom_keys_by_inputs {K X J ι : Type} [Finite K] [Nonempty K] [Bits X] [Finite X] [Nonempty X] [Fintype J]
    [Fintype ι] {f : K → X → F2} (weak : Pseudorandom ((law f).bind (examples (card ι))) T ε)
    (circ : ∀ k, HasCirc (f k) t) (size : S + card J * (card ι * t) ≤ T) :
    Pseudorandom (law fun (p : (J → K) × (ι → X)) j i => f (p.1 j) (p.2 i)) S (card J * ε) := by
  have reindex (Z : Type) [Finite Z] [Nonempty Z] : (law fun (z : Fin (card ι) → Z) i => z (equivFin ι i)) = unif _ :=
    law_restrict (equivFin ι).injective
  have unzip : (law fun z : ι → X × F2 => (fun i => (z i).1, fun i => (z i).2)) = unif _ :=
    law_bijective (Equiv.arrowProdEquivProdArrow ι _ _).bijective
  -- One key, with the examples indexed by `ι`. The ideal answers are drawn along with the key.
  have one : ((unif (K × (ι → F2))).bind fun ω => (unif (ι → X)).map fun x => (x, fun i => f ω.1 (x i))) ≈[T, ε]
      (unif (K × (ι → F2))).bind fun ω => (unif (ι → X)).map fun x => (x, ω.2) := by
    have h := (weak.map_proj (by fun_prop) (reindex _)).map_proj (by fun_prop) unzip
    unfold Pseudorandom at h
    convert h using 1 <;> ext φ
    · simp only [examples, Law.ex_bind, Law.ex_map, ex_law, ex_unif_pair, Law.ex_const]
      exact Law.ex_congr _ fun k => (ex_unif_comp (reindex X) fun x => φ (x, fun i => f k (x i))).symm
    · simp only [Law.ex_bind, Law.ex_map, ex_unif_pair, Law.ex_const]
      exact Law.ex_comm ..
  have many := (Noise.indist_copies (J := J) one (fun ω => .pi_const fun i => (circ ω.1).comp_proj (IsProj.apply i))
    (fun ω => (IsProj.const ω.2).hasCirc) size).map_proj IsProj.id.snd
  rw [← unif_prod_unif, Law.iid, Law.pi_prod, ← unif_pi, ← unif_pi] at many
  unfold Pseudorandom
  convert many using 1 <;> ext φ <;>
    simp only [Law.ex_bind, Law.ex_map, ex_law, ex_unif_pair, Law.ex_prod, Law.ex_const]

/-- Pieces of all the strings in a uniform table are uniform and independent. -/
theorem law_pieces_of_table {I : Type} [Finite I] {m n : ℕ} {e : Fin m → Fin n} (inj : Function.Injective e) :
    (law fun (G : I → Entry n) (p : I × Fin n) => G p.1 p.2 ∘ e) = unif _ :=
  (law_equiv (Equiv.curry I (Fin n) (Str n)).symm fun G p => G p ∘ e).trans (law_restrict₂ Function.injective_id inj)

variable {I Y : Type} {k M : ℕ} {f : Str k → Str M → F2}

/-- The table that holds `op` of every pair of entries from two tables. -/
def pairTable (op : Y → Y → Y) (G : (I → Y) × (I → Y)) (u : I × I) : Y := op (G.1 u.1) (G.2 u.2)

theorem hasCirc_allPairs (circ : HasCirc (Function.uncurry f) t) :
    HasCirc (fun p : Entry (k + M) × Entry (k + M) => allPairs f p.1 p.2) ((k + M) * ((k + M) * t)) := by
  refine (HasCirc.pi_const fun i => .pi_const (s := t) fun l => ?_).mono (by simp)
  exact circ.comp_proj (f := fun p : Entry (k + M) × Entry (k + M) =>
    (fun a => p.1 i (Fin.castAdd M a), fun a => p.2 l (Fin.natAdd k a))) (by fun_prop)

/-- **Two random tables give a pseudorandom table whose index is twice as long.** -/
theorem pseudorandom_pairTable [Fintype I] (weak : ∀ q ≤ Q, Pseudorandom ((law f).bind (examples q)) T ε)
    (circ : HasCirc (Function.uncurry f) t) (strings : card I * (k + M) ≤ Q) (size : S + Q * (Q * t) ≤ T) :
    Pseudorandom (law (pairTable (I := I) (allPairs f))) S (Q * ε) := by
  replace strings : card (I × Fin (k + M)) ≤ Q := by simpa using strings
  have matrix := pseudorandom_keys_by_inputs (J := I × Fin (k + M)) (S := S) (weak _ strings)
    (fun key => circ.comp_proj ((IsProj.const key).prodMk IsProj.id)) (le_trans (by gcongr) size)
  -- The strings of the first table supply the keys, and those of the second the inputs.
  have pieces := law_pair (fun (G : I → Entry (k + M)) (p : I × Fin (k + M)) => G p.1 p.2 ∘ Fin.castAdd M)
    fun (G : I → Entry (k + M)) (p : I × Fin (k + M)) => G p.1 p.2 ∘ Fin.natAdd k
  rw [law_pieces_of_table (Fin.castAdd_injective k M), law_pieces_of_table (Fin.natAdd_injective M k),
    unif_prod_unif] at pieces
  rw [← law_comp pieces] at matrix
  -- The new table is the matrix, cut into blocks.
  let blocks : (I × Fin (k + M) → I × Fin (k + M) → F2) ≃ (I × I → Entry (k + M)) :=
    ⟨fun A u i l => A (u.1, i) (u.2, l), fun G p q => G (p.1, q.1) p.2 q.2, fun _ => rfl, fun _ => rfl⟩
  have rewiring : IsProj blocks := show IsProj fun (A : I × Fin (k + M) → I × Fin (k + M) → F2) (u : I × I) i l =>
    A (u.1, i) (u.2, l) by fun_prop
  exact (matrix.map_proj rewiring (law_bijective blocks.bijective)).mono le_rfl
    (mul_le_mul_of_nonneg_right (by exact_mod_cast strings) (Indist.nonneg (weak _ strings)))

theorem hasCirc_pairTable [Fintype I] (circ : HasCirc (Function.uncurry f) t) (strings : card I * (k + M) ≤ Q) :
    HasCirc (pairTable (I := I) (allPairs f)) (Q * (Q * t)) := by
  refine (HasCirc.pi_const fun u : I × I => (hasCirc_allPairs circ).comp_proj
    (f := fun G : (I → Entry (k + M)) × (I → Entry (k + M)) => (G.1 u.1, G.2 u.2)) (by fun_prop)).mono ?_
  calc _ = card I * (k + M) * (card I * (k + M) * t) := by rw [card_prod]; ring
    _ ≤ _ := by gcongr

/-! ## A tree -/

/-- The values at the leaves of a tree are the values at the leaves of its two subtrees. -/
def subtrees {h : ℕ} : (Str (h + 1) → Y) ≃ (Str h → Y) × (Str h → Y) :=
  ((Fin.snocEquiv fun _ => F2).symm.arrowCongr (.refl Y)).trans <|
    (Equiv.curry F2 (Str h) Y).trans (piFinTwoEquiv fun _ => Str h → Y)

/-- The table at the root of a tree whose leaf `v` has the table `G v`. Its index consists of an index for every leaf. -/
def rootTable (op : Y → Y → Y) (h : ℕ) (G : Str h → I → Y) (u : Str h → I) : Y := root op h fun v => G v (u v)

/-- The table at the root is made of the tables of two independent subtrees. -/
theorem law_rootTable_succ [Finite I] [Finite Y] [Nonempty Y] (op : Y → Y → Y) (h : ℕ) :
    law (rootTable (I := I) op (h + 1)) =
      (((law (rootTable op h)).prod (law (rootTable op h))).map (pairTable op)).map fun G u => G (subtrees u) := by
  rw [← law_pair, law_map, law_map, ← law_equiv (subtrees (Y := I → Y) (h := h))]
  rfl

/-- **The table at the root is pseudorandom.** Here `Q` bounds the number of strings in it, and each of the `2 ^ h - 1`
inner nodes contributes `Q * ε` to the advantage. -/
theorem pseudorandom_rootTable [Fintype I] [Nonempty I] (weak : ∀ q ≤ Q, Pseudorandom ((law f).bind (examples q)) T ε)
    (circ : HasCirc (Function.uncurry f) t) {h : ℕ} (strings : card I ^ 2 ^ h * (k + M) ≤ Q)
    (size : S + h * (Q * (Q * t)) ≤ T) :
    Pseudorandom (law (rootTable (I := I) (allPairs f) h)) S ((2 ^ h - 1) * (Q * ε)) := by
  induction h generalizing S with
  | zero =>
    have inj : Function.Injective fun u : Str 0 → I => u 0 := fun u u' e => funext fun v => Subsingleton.elim 0 v ▸ e
    exact .of_eq ((law_comp (law_apply (K := fun _ : Str 0 => I → Entry (k + M)) 0) _).trans (law_restrict inj)) (by simp)
  | succ h ih =>
    rw [add_one_mul] at size
    replace strings : card I ^ 2 ^ h * (k + M) ≤ Q :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right card_pos (Nat.pow_le_pow_right two_pos h.le_succ))).trans strings
    have child := ih (S := S + Q * (Q * t)) strings (by omega)
    replace strings : card (Str h → I) * (k + M) ≤ Q := by simpa using strings
    have node := (child.prod child).map (pseudorandom_pairTable (S := S) weak circ strings (by omega))
      (hasCirc_pairTable circ strings) le_rfl
    rw [law_rootTable_succ]
    exact (node.map_proj (.pi fun _ => .apply _) (law_restrict subtrees.injective)).mono le_rfl (le_of_eq (by ring))

end WeightedVote
