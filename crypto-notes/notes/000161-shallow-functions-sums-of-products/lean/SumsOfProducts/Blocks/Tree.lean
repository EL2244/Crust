import SumsOfProducts.Blocks.Absorbing
import SumsOfProducts.Blocks.Guessing

/-!
# The tree of digests (Lemmas 14.5 and 14.6)

At one level of the tree, every batch of `m` factors becomes one factor with longer vectors. The same `m` teams serve
all the batches. What a member takes over from all of them still depends on only one vector that the member cannot see,
so at the end of the level we can afford to sum over its values.
-/

noncomputable section

namespace SumsOfProducts.Blocks

open Degrees
open scoped Function Pointwise

variable {k Ω P : Type} [Field k]

/-- The products with one factor for each player, which that player knows. -/
def cylinders [Fintype P] (C : P → Subalgebra k (Ω → k)) : Submonoid (Ω → k) where
  carrier := {f | ∃ φ : P → Ω → k, (∀ v, φ v ∈ C v) ∧ ∏ v, φ v = f}
  one_mem' := ⟨fun _ => 1, fun v => (C v).one_mem, Finset.prod_const_one⟩
  mul_mem' := by
    rintro _ _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
    exact ⟨fun v => φ v * ψ v, fun v => (C v).mul_mem (hφ v) (hψ v), Finset.prod_mul_distrib⟩

variable [DecidableEq P]

theorem subset_cylinders [Fintype P] (C : P → Subalgebra k (Ω → k)) (v : P) : (C v : Set (Ω → k)) ⊆ cylinders C := by
  refine fun f hf => ⟨fun u => if u = v then f else 1, fun u => ?_, by simp⟩
  dsimp only
  split_ifs with e
  exacts [e ▸ hf, (C u).one_mem]

/-- Out of enough players, `m` disjoint teams of `q` can be chosen, with `n` players `S₀` left over. -/
theorem exists_teams {S : Finset P} {m q n : ℕ} (enough : m * q + n ≤ S.card) :
    ∃ (S₀ : Finset P) (A : Fin m → Finset P), S₀ ⊆ S ∧ n ≤ S₀.card ∧ (∀ i, A i ⊆ S \ S₀) ∧ (∀ i, (A i).card = q) ∧
      Pairwise (Disjoint on A) := by
  obtain ⟨S₀, subset, size⟩ := Finset.exists_subset_card_eq (show n ≤ S.card by omega)
  obtain ⟨e⟩ : Nonempty (Fin m × Fin q ↪ (S \ S₀ : Finset P)) := Function.Embedding.nonempty_of_card_le <| by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, Finset.card_sdiff_of_subset subset]
    omega
  refine ⟨S₀, fun i => Finset.univ.image fun j => (e (i, j)).1, subset, size.ge, fun i b hb => ?_, fun i => ?_,
    fun i i' ne => Finset.disjoint_left.2 fun b hb hb' => ne ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
    exact (e _).2
  · exact (Finset.card_image_of_injective _ fun j j' h => congrArg Prod.snd (e.injective (Subtype.ext h))).trans
      (by simp)
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨j', -, h⟩ := Finset.mem_image.1 hb'
    exact congrArg Prod.fst (e.injective (Subtype.ext h.symm))

variable [Fintype k]

/-- Written out in bits, the digests make the merged factors into one factor of the next level. -/
theorem Batch.merged_subset_factors (B : Batch k (Ω → k) P) (S : Finset P) (s : ℕ) :
    B.merged S s ⊆ factors B.C (stretch B.ℓ * B.V) S B.G := by
  rintro f ⟨M, hf⟩
  have short : fieldBits B.ℓ * Fintype.card (Fin B.V ⊕ Fin (teamSize B.ℓ) × Slot (rounds B.ℓ) B.V) ≤
      stretch B.ℓ * B.V := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    refine (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (maxLength_le B.fits.length_pos))) _)).trans_eq ?_
    rw [stretch]
    ring
  choose w bits encoded decoded using fun v => exists_bits B.card_field short (Sum.elim (M.α v) (M.d v))
  have digests : M.ofDegrees (fun _ => s * lowDegree B.ℓ) ≤ ∏ v ∈ B.G, alg k (w v) :=
    Finset.prod_le_prod fun v _ => pow_le_subalgebra (aff_le one_le_alg fun i => decoded v (.inl i))
  have masks : aff k (M.masks 0) ≤ ∏ v ∈ B.G, alg k (w v) := aff_le (Finset.one_le_prod fun _ _ => one_le_alg) fun z =>
    Finset.single_le_prod (f := fun v => alg k (w v)) (fun _ _ => one_le_alg) z.2.1 (decoded z.1.1 (.inr z.1.2))
  have store : M.store s ≤ (knownTo B.C B.G).toSubmodule * ∏ v ∈ B.G, alg k (w v) := by
    rw [Batch.Digests.store, mul_assoc]
    refine mul_le_mul_right ((mul_le_mul' digests (pow_le_pow_left' masks _)).trans ?_) _
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun v _ => mul_le_subalgebra le_rfl (pow_le_subalgebra le_rfl)
  exact ⟨w, fun v u hu ne j => alg_le_subalgebra (𝔄 := B.C u)
    (Sum.forall.2 ⟨M.α_on v u hu ne, M.d_on v u hu ne⟩) (encoded v j), bits, store hf⟩

variable {C : P → Subalgebra k (Ω → k)} {ℓ V m : ℕ} {S S₀ : Finset P} {v₀ b : P}

/-- A function that `b` knows up to one vector on that forehead is a short sum: another player checks the vector. -/
theorem guess_forehead [Fintype P] (hk : Fintype.card k = 2 ^ fieldBits ℓ) (hv₀ : v₀ ∈ S) (ne : v₀ ≠ b)
    {β : Fin V → Ω → k} (hβ : OnForehead C S b β) :
    {f | f ∈ (C b).toSubmodule * alg k β} ⇝[fieldBits ℓ * V] (cylinders C : Set (Ω → k)) :=
  ((guess hk (hβ v₀ hv₀ ne) (C b).toSubmodule).mono (by rw [Fintype.card_fin])).mono_right
    (Submonoid.mul_subset (subset_cylinders C v₀) (subset_cylinders C b))

variable [DecidableEq k] [CharP k 2]

/-- The batches `y ∈ T` are merged one after the other, by the same teams. -/
theorem merge_batches {J : Type} {A : Fin m → Finset P} {G : J → Finset P} (hk : Fintype.card k = 2 ^ fieldBits ℓ)
    (fits : Fits ℓ V) (hm : m ≤ 2 ^ ℓ) (active : S₀ ⊆ S) (hA : ∀ i, A i ⊆ S \ S₀) (size : ∀ i, (A i).card = teamSize ℓ)
    (disjoint : Pairwise (Disjoint on A)) (hG : ∀ y, G y ⊆ S₀ ∧ (G y).card ≤ groupSize ℓ) (T : Finset J)
    (few : T.card ≤ 2 ^ ℓ) :
    (∏ y ∈ T, ∏ i, factors C V S (G y ∪ A i)) ⇝[T.card * (m * factorCost ℓ)]
      (∏ y ∈ T, factors C (stretch ℓ * V) S₀ (G y)) * ∏ i, ∏ b ∈ A i, taken C V S b (T.card * 2 ^ (2 * ℓ)) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, one_mul]
    refine .of_subset (Set.singleton_subset_iff.2 ?_)
    simpa only [Finset.prod_const_one] using Set.finsetProd_mem_finsetProd Finset.univ _ _ fun i _ =>
      Set.finsetProd_mem_finsetProd (A i) _ _ fun b _ => one_mem_taken (C := C) (S := S) (v := b) (V := V)
        (e := (∅ : Finset J).card * 2 ^ (2 * ℓ))
  | insert y T hy ih =>
    rw [Finset.card_insert_of_notMem hy] at few
    rw [Finset.prod_insert hy, Finset.prod_insert hy, Finset.card_insert_of_notMem hy, Nat.succ_mul T.card,
      Nat.succ_mul T.card]
    have low : T.card * 2 ^ (2 * ℓ) < 2 ^ (4 * ℓ) :=
      (Nat.mul_lt_mul_of_pos_right few (Nat.two_pow_pos _)).trans_le
        ((pow_add _ _ _).ge.trans (Nat.pow_le_pow_right Nat.two_pos (by omega)))
    let B : Batch k (Ω → k) P := ⟨C, G y, ℓ, V, fits, hk, (hG y).2⟩
    have last := (Batch.merge_batch (B := B) size disjoint low Finset.univ (by simpa using hm) (hG y).1 active
      fun i _ => hA i).mono_right (Set.mul_subset_mul_right (B.merged_subset_factors _ _))
    rw [Finset.card_univ, Fintype.card_fin] at last
    refine ((ih (by omega)).mul_left _).trans ?_
    rw [mul_left_comm, mul_comm (factors C (stretch ℓ * V) S₀ (G y)), mul_assoc]
    exact last.mul_left _

variable [Fintype P]

/-- **Lemma 14.5** (one level). -/
theorem merge_level {J : Type} [Fintype J] {A : Fin m → Finset P} {G : J → Finset P}
    (hk : Fintype.card k = 2 ^ fieldBits ℓ) (fits : Fits ℓ V) (hm : m ≤ 2 ^ ℓ) (active : S₀ ⊆ S) (hv₀ : v₀ ∈ S₀)
    (hA : ∀ i, A i ⊆ S \ S₀) (size : ∀ i, (A i).card = teamSize ℓ) (disjoint : Pairwise (Disjoint on A))
    (hG : ∀ y, G y ⊆ S₀ ∧ (G y).card ≤ groupSize ℓ) (few : Fintype.card J ≤ 2 ^ ℓ) :
    (∏ y, ∏ i, factors C V S (G y ∪ A i)) ⇝[Fintype.card J * (m * factorCost ℓ) + m * (teamSize ℓ * (fieldBits ℓ * V))]
      (∏ y, factors C (stretch ℓ * V) S₀ (G y)) * (cylinders C : Set (Ω → k)) := by
  have member (e i) (b) (hb : b ∈ A i) : taken C V S b e ⇝[fieldBits ℓ * V] (cylinders C : Set (Ω → k)) :=
    fun f ⟨β, hβ, hf⟩ =>
      have polynomial : aff k β ^ e ≤ alg k β := pow_le_subalgebra (aff_le one_le_alg (mem_alg β))
      guess_forehead hk (active hv₀) (fun e : v₀ = b => (Finset.mem_sdiff.1 (hA i hb)).2 (e ▸ hv₀)) hβ f
        (mul_le_mul_right polynomial (C b).toSubmodule hf)
  have team (e i) : (∏ b ∈ A i, taken C V S b e) ⇝[teamSize ℓ * (fieldBits ℓ * V)] (cylinders C : Set (Ω → k)) :=
    ((Rewrites.prod (member e i)).mono (by rw [size])).mono_right (prod_subset_submonoid fun _ _ h => h)
  refine (merge_batches hk fits hm active hA size disjoint hG Finset.univ few).trans (Rewrites.mul_left ?_ _)
  exact ((Rewrites.prod fun i _ => team _ i).mono (by rw [Finset.card_univ, Fintype.card_fin])).mono_right
    (prod_subset_submonoid fun _ _ h => h)

/-- The cost of a tree with `h` levels and batches of `m`, whose leaves have vectors of length `V`. -/
def treeCost (ℓ m h V : ℕ) : ℕ :=
  h * m ^ h * factorCost ℓ + (h * (m * teamSize ℓ) + 1) * (fieldBits ℓ * (stretch ℓ ^ h * V))

/-- **Lemma 14.6** (all levels). Players can be assigned to `m ^ h` factors so that their product is a short sum. -/
theorem merge_tree (hk : Fintype.card k = 2 ^ fieldBits ℓ) (fits : ∀ V, 0 < V → V ≤ 2 ^ ℓ → Fits ℓ V) (hm : 0 < m)
    (h : ℕ) (few : m ^ h ≤ 2 ^ ℓ) (shallow : h ≤ ℓ) (hV : 0 < V) (short : stretch ℓ ^ h * V ≤ 2 ^ ℓ)
    (enough : h * (m * teamSize ℓ) + 2 ≤ S.card) :
    ∃ (J : Type) (_ : Fintype J) (G : J → Finset P), Fintype.card J = m ^ h ∧
      (∀ y, G y ⊆ S ∧ (G y).card ≤ 1 + h * teamSize ℓ) ∧
      (∏ y, factors C V S (G y)) ⇝[treeCost ℓ m h V] (cylinders C : Set (Ω → k)) := by
  induction h generalizing V S with
  | zero =>
    obtain ⟨v₀, hv₀, b, hb, ne⟩ := Finset.one_lt_card.1 (show 1 < S.card by omega)
    refine ⟨Fin 1, inferInstance, fun _ => {b}, by simp, by simp [hb], ?_⟩
    rw [Fin.prod_univ_one, show treeCost ℓ m 0 V = fieldBits ℓ * V by simp [treeCost]]
    rintro f ⟨w, hw, -, hf⟩
    rw [Finset.prod_singleton] at hf
    exact guess_forehead hk hv₀ ne (hw b) f
      (mul_le_mul_left (knownTo_le (C := C) (Finset.mem_singleton_self b)) (alg k (w b)) hf)
  | succ h ih =>
    have longer : 0 < stretch ℓ := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have fewer : m ^ h ≤ m ^ (h + 1) := Nat.pow_le_pow_right hm h.le_succ
    have shorter : V ≤ stretch ℓ ^ (h + 1) * V := Nat.le_mul_of_pos_left V (Nat.pow_pos longer)
    obtain ⟨S₀, A, active, left, hA, size, disjoint⟩ :=
      exists_teams (S := S) (m := m) (q := teamSize ℓ) (n := h * (m * teamSize ℓ) + 2) (le_of_eq_of_le (by ring) enough)
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.1 (show 0 < S₀.card by omega)
    obtain ⟨J, _, G, count, hG, upper⟩ := ih (V := stretch ℓ * V) (fewer.trans few) (by omega) (Nat.mul_pos longer hV)
      (le_of_eq_of_le (by ring) short) left
    have lowest := merge_level (C := C) hk (fits V hV (shorter.trans short))
      ((Nat.le_self_pow h.succ_ne_zero m).trans few) active hv₀ hA size disjoint
      (fun y => ⟨(hG y).1, (hG y).2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) 1)⟩) (by omega)
    refine ⟨J × Fin m, inferInstance, fun y => G y.1 ∪ A y.2, by simp [count, pow_succ], fun y => ⟨?_, ?_⟩, ?_⟩
    · exact Finset.union_subset ((hG _).1.trans active) ((hA _).trans Finset.sdiff_subset)
    · exact (Finset.card_union_le _ _).trans ((Nat.add_le_add (hG _).2 (size _).le).trans_eq (by ring))
    rw [Fintype.prod_prod_type]
    refine ((lowest.trans (upper.mul_right _)).mono ?_).mono_right (Submonoid.coe_mul_self_eq _).le
    calc _ ≤ m ^ h * (m * factorCost ℓ) + m * (teamSize ℓ * (fieldBits ℓ * (stretch ℓ ^ (h + 1) * V))) +
          (h * m ^ (h + 1) * factorCost ℓ +
            (h * (m * teamSize ℓ) + 1) * (fieldBits ℓ * (stretch ℓ ^ h * (stretch ℓ * V)))) := by
          rw [count, treeCost]
          exact Nat.add_le_add (by gcongr)
            (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left h fewer)) _)
      _ = treeCost ℓ m (h + 1) V := by rw [treeCost]; ring

end SumsOfProducts.Blocks
