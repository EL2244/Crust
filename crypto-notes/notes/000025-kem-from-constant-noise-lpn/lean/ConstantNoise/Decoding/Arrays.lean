import ConstantNoise.Decoding.Hybrids
import ConstantNoise.Programming.Shuffling

/-!
# The cost of fetching, shuffling and combining rows

The matrices have over a million rows, so the solver cannot afford a circuit for fetching a row by its index. It writes
the rows into a table and looks them up.
-/

noncomputable section
namespace ConstantNoise.Decoding
open Complexity Finset Equiv
variable {α ι V : Type} [Bits α] [Fintype ι] [Bits V] [ZeroBits V] {n k c : ℕ}

/-- Fetch the entries of an array at many indices. -/
theorem computes_gather (small : n ≤ 2 ^ 21) (A : α → Fin n → V) (index : α → ι → Fin n) (hA : IsProj A := by is_proj)
    (hindex : IsProj index := by is_proj) :
    Computes (fun a i => A a (index a i)) ((2 * n + Fintype.card ι) * (len V + 43) + 1) := by
  refine (Computes.lookups.comp_proj (hA.prodMk hindex)).mono ?_
  have short := len_fin_le small
  rw [Fintype.card_fin]
  nlinarith [Nat.mul_le_mul_left n short, Nat.mul_le_mul_left (Fintype.card ι) short]

theorem samples_shuffle [NeZero n] (small : n ≤ 2 ^ 21) :
    Samples (shuffle (n := n) (V := V)) (n * (3 * len V + 2929) + 2) := by
  have order := Samples.permutation (α := Fin n → V) small Function.injective_id
  refine (order.map (computes_gather small Prod.fst Prod.snd)).mono ?_
  rw [Fintype.card_fin]
  exact le_of_eq (by ring)

/-- Draw the syndromes of `L` independent sets of `w` rows. -/
theorem samples_syndromes (w L : ℕ) [NeZero w] [NeZero n] (le : w ≤ n) (small : n ≤ 2 ^ 21) :
    Samples (fun A : Fin n → Str k => (randomSyndrome w A).iid (Fin L)) (n * (2 * k + 43) + L * (w * (k + 2843) + 1) + 1) := by
  have sets := Samples.pi (ι := Fin L) fun _ => Samples.permutation (α := Fin n → Str k) small (Fin.castLE_injective le)
  refine ((sets.map (Computes.sums w)).congr fun A => ?_).mono ?_
  · rw [randomSyndrome_eq (x := univ.map ⟨_, Fin.castLE_injective le⟩) (by simp)]
    refine Eq.trans ?_ (Law.pi_map _ fun _ (rows : Fin w → Fin n) => ∑ j, A (rows j))
    simp only [shuffle, law_map, syndrome, sum_map]
    rfl
  · have short := len_fin_le small
    simp only [Fintype.card_fin, len_bits]
    nlinarith [Nat.mul_le_mul_left n short, Nat.mul_le_mul_left (L * w) short]

/-- Many combinations of the same `c` rows, from tables of all sums within `count` groups of `b` rows. -/
theorem computes_combine (count b : ℕ) [NeZero count] (few : count ≤ 256) (enough : c ≤ count * b) :
    Computes (fun (p : (Fin c → Str k) × (ι → Str c)) i => combine (p.2 i) p.1)
      (count * 2 ^ b * (3 * k + 2 * b + 17) + Fintype.card ι * (count * (k + 2 * b + 17)) + 1) := by
  obtain ⟨e⟩ : Nonempty (Fin c ↪ Fin count × Fin b) := Function.Embedding.nonempty_of_card_le (by simpa using enough)
  let X := (Fin c → Str k) × (ι → Str c)
  have rows : IsProj fun (p : X) g j => Function.extend e p.1 0 (g, j) :=
    .pi fun g => .pi fun j => (IsProj.apply (g, j)).comp (IsProj.extend e IsProj.id.fst (.const _))
  have keys : IsProj fun (p : X) i g j => Function.extend e (p.2 i) 0 (g, j) :=
    .pi fun i => .pi fun g => .pi fun j =>
      (IsProj.apply (g, j)).comp (IsProj.extend e ((IsProj.apply i).comp IsProj.id.snd) (.const _))
  refine (((Computes.combinations count b few).comp_proj (rows.prodMk keys)).congr fun p => funext fun i => ?_).mono
    (by simp only [len_bits, Fintype.card_fin, le_refl])
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_of_injective e e.injective _ _ (fun q hq => by simp [Function.extend_apply' _ _ q hq])
    fun j => by simp [e.injective.extend_apply]

end ConstantNoise.Decoding
