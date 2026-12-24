import OneHardCode.Ring.Closing
import OneHardCode.Garbling.Sharings
import OneHardCode.Rules.Conditioning
import Shared.Algebra.Counting.RandomMatrix

/-!
# The ring is a sharing

The links of the ring do not look uniform to someone who knows the whole relation. But let every link be a tuple, and take one
random combination of its components. Two such combinations look uniform together, so one of them looks uniform even given any
single position of the relation. Each position can therefore be a share.

The paper multiplies by a random matrix where we take a random combination.
-/

namespace OneHardCode.Planting
open Complexity Cryptography Fintype

variable {V Ω ι : Type} [AddCommGroup V] [Module F2 V] {small noise : Set V} {n u t a : ℕ} {ε : ℝ}

/-- Two independent combinations of a tuple take every pair of values. -/
theorem two_combinations_onto {M : Matrix Bool (Fin n) F2} (full : M.rank = card Bool) :
    Function.Surjective fun x : Fin n → V => (codeword x (M true), codeword x (M false)) := fun y => by
  obtain ⟨B, inverse⟩ := Matrix.rank_eq_card_height_iff_exists_right_inverse.1 full
  have dual (b : Bool) : (fun k => codeword (M b) fun i => B i k) = unit b := funext fun k => by
    simpa [codeword_def, unit_apply, Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm (a := k)] using congrFun₂ inverse b k
  have value (b : Bool) := (codeword_transpose (fun b => cond b y.1 y.2) (fun k i => B i k) (M b)).trans
    ((congrArg _ (dual b)).trans (codeword_unit _ b))
  exact ⟨fun i => codeword (fun b => cond b y.1 y.2) fun k => B i k, Prod.ext (value true) (value false)⟩

/-- A short relation among tuples has `u` positions, and holds for every combination of the components. -/
theorem SumOf.exists_positions [Fintype ι] {list : ι → Fin n → V} {target : Fin n → V}
    (relation : SumOf (Set.range list ∪ {J | ∀ i, J i ∈ small}) u target) :
    ∃ σ : Fin u → Option ι, ∀ c, SumOf small (u * n) (codeword target c + ∑ s, (σ s).elim 0 fun i => codeword (list i) c) := by
  obtain ⟨e, J, sparse, hJ, eq⟩ := relation.exists_sparse
  obtain ⟨σ, hσ⟩ := OneHardCode.exists_positions (sparse_iff.1 sparse)
  refine ⟨σ, fun c => (hJ.bind (codeword · c) (codeword_add_left · · c) fun J hJ =>
    (SumOf.sum_univ fun i => (SumOf.of_mem (hJ i)).smul _).mono (by simp)).congr ?_⟩
  rw [← hσ, codeword_comm, eq, codeword_add_left, funext (codeword_at list e), add_add_cancel_middle]

variable [Finite V]

/-- Two random combinations of a pseudorandom tuple are pseudorandom together. -/
theorem two_combinations {μ : Law Ω} {X : Ω → Fin n → V} (h : μ.map X ∼[ε] unif _) :
    (μ.bind fun ω => (law (codeword (X ω))).prod (law (codeword (X ω)))) ∼[ε + 4 * (1 / 2 ^ n)] (unif V).prod (unif V) := by
  have each := Near.bind_unless (unif (Matrix Bool (Fin n) F2)) (good := fun M => M.rank = card Bool)
    (μ := fun M => μ.map fun ω => (codeword (X ω) (M true), codeword (X ω) (M false))) (ν := fun _ => unif _)
    Matrix.pr_rank_ne_card_height_le h.nonneg fun M _ full =>
      (h.map fun x => (codeword x (M true), codeword x (M false))).congr rfl (law_onto (two_combinations_onto full))
  have rows : (law fun M : Matrix Bool (Fin n) F2 => (M true, M false)) = (unif _).prod (unif _) :=
    (law_onto fun c => ⟨.of fun b => cond b c.1 c.2, rfl⟩).trans unif_prod_unif.symm
  exact (each.congr ((Law.bind_comm _ _ _).trans (μ.bind_congr fun ω =>
    congrArg (·.map fun c => (codeword (X ω) c.1, codeword (X ω) c.2)) rows))
    ((Law.bind_const _ _).trans unif_prod_unif.symm)).mono (by norm_num [div_eq_mul_inv])

/-- **The positions of a hidden relation are the shares of a sharing on a uniform list** (Lemma 15.14). -/
theorem HiddenRelation.sharing (h : HiddenRelation {J : Fin n → V | ∀ i, J i ∈ small} (2 ^ a) u ε)
    (split : Splittable noise) (absorbs : ∀ J, SumOf small (u * n) J → J ∈ noise) (pos : 0 < u) (room : u + 4 ≤ 2 ^ t) :
    Nonempty (Sharing noise True t a 0 ((2 ^ a + 1) * (2 * √(ε + 4 * (1 / 2 ^ n))))) := by
  obtain ⟨ι, _, μ, entries, near, relation⟩ := h
  have : Nonempty (Fin u) := ⟨⟨0, pos⟩⟩
  choose! σ positions using fun x (drawn : x ∈ μ.support) => (relation x drawn).exists_positions
  -- See the whole list, with its target, as one tuple.
  let tuple (x : (ι → Fin n → V) × (Fin n → V)) (k : Fin n) := (fun i => x.1 i k, x.2 k)
  have linear : Affine tuple := by unfold tuple; affine
  have twice := two_combinations
    ((near.map tuple).congr rfl (law_onto fun y => ⟨(fun i k => (y k).1 i, fun k => (y k).2), rfl⟩))
  refine Sharing.of_noisy (S := Fin u) split (by simpa using room) ⟨ι, entries, unif _, fun _ => rfl⟩ (μ.prod (unif (Str n)))
    (fun ω i => codeword (ω.1.1 i) ω.2) (fun ω => codeword ω.1.2 ω.2) (fun ω s Λ => (σ ω.1 s).elim 0 Λ) (fun ω _ s => ?short)
    (fun ω drawn => absorbs _ (positions _ (Law.mem_support_prod.1 drawn).1 _))
    fun s => ⟨μ.map fun x Λ => (σ x s).elim 0 Λ, ?secure⟩
  case short =>
    cases σ ω.1 s
    exacts [.zero _, short_entry _]
  case secure =>
    -- One position has at most `2 ^ a + 1` values, and that much may leak.
    rw [unif_prod_unif]
    refine ((twice.leak (σ · s) fun o y => (fun Λ : ι → V => o.elim 0 Λ, y)).congr ?_ (by rfl)).mono ?_
    · reorder using ext <;> simp [tuple, codeword_def, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
    · rw [card_option]
      gcongr
      exact_mod_cast Nat.succ_le_succ entries

end OneHardCode.Planting
