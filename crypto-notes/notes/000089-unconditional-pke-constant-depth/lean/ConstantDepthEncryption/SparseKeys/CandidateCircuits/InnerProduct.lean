import ConstantDepthEncryption.Background.Parity
import Shared.Algebra.Polynomial.Lagrange
import Shared.Algebra.Polynomial.Roots

/-!
# The inner product with a sparse vector is in AC⁰

The paper cites this from Degwekar, Vaikuntanathan and Vasudevan (their Lemma 2.5). The circuit is not told where the ones of the
sparse vector are. So it hashes the positions into polylogarithmically many buckets, with each of a few hash functions. One of
these puts the ones into different buckets, and then their parity is that of the number of occupied buckets.

Throughout, the vectors have at most `2 ^ ν` positions and at most `ν²` ones.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Finset Polynomial

variable {Ω ι : Type} [Bits Ω] [Fintype ι] {d ν : ℕ}

/-- **Perfect hashing.** Name each position by a polynomial of degree below `ν`, and hash it by evaluating at a point `a`. Two
positions collide at no more than `ν` points, so in a field of more than `ν⁵` elements some point separates any `ν²` positions. -/
theorem exists_hash_family (two : 2 ≤ ν) (short : Fintype.card ι ≤ 2 ^ ν) :
    ∃ (K : Type) (_ : Fintype K) (hash : K → ι → K),
      Fintype.card K ≤ ν ^ 6 ∧ ∀ S : Finset ι, #S ≤ ν ^ 2 → ∃ a, Set.InjOn (hash a) S := by
  classical
  obtain ⟨q, prime, large, small⟩ := Nat.exists_prime_lt_and_le_two_mul (ν ^ 5) (by positivity)
  have := Fact.mk prime
  obtain ⟨name⟩ : Nonempty (ι ↪ degreeLT (ZMod q) ν) :=
    Function.Embedding.nonempty_of_card_le (by simpa using short.trans (Nat.pow_le_pow_left prime.two_le ν))
  let hash (a : ZMod q) (i : ι) : ZMod q := (name i).1.eval a
  have degree (i : ι) : (name i).1.natDegree ≤ ν := mem_degreeLT_succ.1 (degreeLT_mono ν.le_succ (name i).2)
  have collisions {i j : ι} (ne : i ≠ j) : #{a | hash a i = hash a j} ≤ ν :=
    card_filter_eval_eq_eval_le (fun eq => ne (name.injective (Subtype.ext eq))) (degree i) (degree j) _
  refine ⟨ZMod q, inferInstance, hash, ?_, fun S few => ?_⟩
  · rw [ZMod.card, pow_succ' ν 5]
    exact small.trans (Nat.mul_le_mul_right _ two)
  let bad : Finset (ZMod q) := S.offDiag.biUnion fun pair => {a | hash a pair.1 = hash a pair.2}
  have rare : #bad < #(univ : Finset (ZMod q)) :=
    calc #bad ≤ #S.offDiag * ν := card_biUnion_le_card_mul _ _ _ fun _ mem => collisions (mem_offDiag.1 mem).2.2
      _ ≤ ν ^ 2 * ν ^ 2 * ν := Nat.mul_le_mul_right _ (offDiag_card S ▸ (Nat.sub_le ..).trans (Nat.mul_le_mul few few))
      _ = ν ^ 5 := by ring
      _ < _ := by simpa using large
  obtain ⟨a, -, good⟩ := exists_mem_notMem_of_card_lt_card rare
  refine ⟨a, fun i hi j hj collide => by_contra fun ne => good ?_⟩
  exact mem_biUnion.2 ⟨(i, j), mem_offDiag.2 ⟨hi, hj, ne⟩, by simpa using collide⟩

open Classical in
/-- If the ones of `z` go to different buckets, their parity is that of the occupied buckets. -/
theorem sum_occupied {K : Type} [Fintype K] {hash : ι → K} {z : ι → F2} (separates : Set.InjOn hash {i | z i = 1}) :
    (∑ bucket, if ∃ i, z i = 1 ∧ hash i = bucket then 1 else 0) = ∑ i, z i := by
  rw [sum_boole, F2.sum_eq_card, ← card_image_of_injOn (s := {i | z i = 1}) (f := hash) (by simpa using separates)]
  congr 2
  ext
  simp

/-- The parity of a string that is promised to have few ones takes 16 further layers. -/
theorem ShallowMap.sparse_sum {z : Ω → ι → F2} (hz : ShallowMap ((2 ^ ν) ^ 6) d z) (two : 2 ≤ ν)
    (short : Fintype.card ι ≤ 2 ^ ν) (sparse : ∀ x, #{i | z x i = 1} ≤ ν ^ 2) :
    ShallowMap ((2 ^ ν) ^ 6) (d + 16) fun x => ∑ i, z x i := by
  classical
  obtain ⟨K, _, hash, few, perfect⟩ := exists_hash_family two short
  have table : 2 ^ ν ≤ (2 ^ ν) ^ 6 := Nat.le_self_pow (by omega) _
  have positions : Nat.card ι ≤ (2 ^ ν) ^ 6 := by simpa using short.trans table
  have points : Nat.card K ≤ (2 ^ ν) ^ 6 := by simpa using few.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 6)
  have one (i : ι) : Shallow ((2 ^ ν) ^ 6) d (z · i = 1) := shallowMap_F2.1 (hz.apply i)
  -- For each hash function, test whether it separates the ones, and take the parity of the occupied buckets.
  have separates (a : K) : Shallow ((2 ^ ν) ^ 6) (d + 4) fun x => Set.InjOn (hash a) {i | z x i = 1} :=
    .all positions fun i => .imp (one i).deeper (.all positions fun j => (one j).imp (.const _))
  have occupied (a bucket : K) : Shallow ((2 ^ ν) ^ 6) (d + 2) fun x => ∃ i, z x i = 1 ∧ hash a i = bucket :=
    .any positions fun i => (one i).and (.const _)
  have parity (a : K) :
      ShallowMap ((2 ^ ν) ^ 6) (d + 14) fun x => ∑ bucket, if ∃ i, z x i = 1 ∧ hash a i = bucket then (1 : F2) else 0 :=
    .sum (d := d + 2) table few fun bucket _ => shallowMap_F2.2 ((occupied a bucket).congr (by simp))
  -- Accept if some hash function passes the test and finds an odd number.
  have formula := Shallow.any points fun a => (shallowMap_F2.1 (parity a)).and (separates a).deeper
  refine shallowMap_F2.2 (formula.congr fun x => ?_)
  obtain ⟨a, good⟩ : ∃ a, Set.InjOn (hash a) {i | z x i = 1} := by simpa using perfect _ (sparse x)
  exact ⟨fun odd => ⟨a, (sum_occupied good).trans odd, good⟩, fun ⟨_, odd, good⟩ => (sum_occupied good).symm.trans odd⟩

/-- **The inner product with a sparse vector** takes 17 further layers. -/
theorem ShallowMap.sparse_dotProduct {k y : Ω → ι → F2} (hk : ShallowMap ((2 ^ ν) ^ 6) d k) (hy : ShallowMap ((2 ^ ν) ^ 6) d y)
    (two : 2 ≤ ν) (short : Fintype.card ι ≤ 2 ^ ν) (sparse : ∀ x, hammingNorm (k x) ≤ ν ^ 2) :
    ShallowMap ((2 ^ ν) ^ 6) (d + 17) fun x => k x ⬝ᵥ y x := by
  have terms : ShallowMap ((2 ^ ν) ^ 6) (d + 1) fun x i => k x i * y x i := .pi fun i =>
    shallowMap_F2.2 (((shallowMap_F2.1 (hk.apply i)).and (shallowMap_F2.1 (hy.apply i))).congr fun _ => F2.mul_eq_one_iff)
  exact terms.sparse_sum two short fun x => (sparse x).trans' (card_le_card fun i => by simp +contextual [F2.mul_eq_one_iff])

end ConstantDepthEncryption
