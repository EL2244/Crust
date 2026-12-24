import PlantedXor.Masking.Procedures
import PlantedXor.Variants.Enlarging
import Shared.Cryptography.Approximate.Permutations
import Shared.Probability.Triangular

/-!
# The planted XOR as a one-time pad (Sections 3 and 11.2)

To encrypt a string, publish a random table and add the XOR of a few of its entries. The key is the list of their
addresses, and decryption makes one lookup for each.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter Finset

theorem law_columns {K : Type} [Finite K] {L M : ℕ} {φ : K → Fin L} (inj : Function.Injective φ) :
    (law fun (H : Matrix (Fin L) (Fin M) F2) i k => H (φ k) i) = unif (Fin M → K → F2) :=
  (law_equiv (Equiv.piComm fun (_ : Fin L) (_ : Fin M) => F2) fun H i k => H i (φ k)).trans
    (law_restrict₂ Function.injective_id inj)

/-- Some of the bits of the strings of a planted instance form a planted instance. -/
theorem plantedSum_eq_restrict {K : Type} [Finite K] {L M t : ℕ} {φ : K → Fin L} (inj : Function.Injective φ) :
    plantedSum (K → F2) M t = (planted L M t).bind fun x => .pure (fun i k => x.1 (φ k) i, fun k => x.2 (φ k)) := by
  rw [plantedSum, ← law_columns (M := M) inj]
  simp only [planted, withSolution, syndromeDecoding, law_bind, Law.map_bind, Law.bind_bind]
  refine Law.bind_congr _ fun H => Law.map_congr (fixedWeight M t) fun z => Prod.ext rfl (funext fun k => ?_)
  simp [Finset.sum_apply, Matrix.mulVec, dotProduct, mul_comm]

theorem unif_eq_restrict {K : Type} [Finite K] {L M : ℕ} {φ : K → Fin L} (inj : Function.Injective φ) :
    unif ((Fin M → K → F2) × (K → F2)) =
      (unif (Instance L M)).bind fun x => .pure (fun i k => x.1 (φ k) i, fun k => x.2 (φ k)) := by
  rw [← unif_prod_unif, ← law_columns (M := M) inj, ← law_restrict (Ω := F2) inj, ← law_pair]
  rfl

/-- The positions of the ones of `z`. -/
def ones {M : ℕ} (z : Str M) : List (Fin M) := sorted (univ.filter fun i => z i ≠ 0)

theorem length_ones {M : ℕ} (z : Str M) : (ones z).length = hammingNorm z := length_sorted _

theorem sum_map_ones {M : ℕ} {V : Type} [AddCommGroup V] [Module F2 V] (z : Str M) (f : Fin M → V) :
    ((ones z).map f).sum = ∑ i, z i • f i := by
  rw [ones, sum_map_sorted, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  obtain h | h := F2.eq_zero_or_one (z i) <;> simp [h]

theorem sum_getD {N V : Type} [AddCommMonoid V] (f : N → V) (blank : N) :
    ∀ (l : List N) (n : ℕ), l.length ≤ n → ∑ i : Fin n, f (l.getD i blank) = (l.map f).sum + (n - l.length) • f blank
  | [], n, _ => by simp
  | x :: l, n + 1, le => by
    simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ,
      sum_getD f blank l n (Nat.le_of_succ_le_succ le), List.map_cons, List.sum_cons, List.length_cons,
      Nat.add_sub_add_right, add_assoc]

variable {D : ℕ} {α : Type} [Setting D α] {K N : α → Type} [∀ a, Coded (K a)] [∀ a, Finite (K a)] [∀ a, Coded (N a)]
  [∀ a, Finite (N a)] {w : ℕ}

/-- The assumption covers all strings of at most `q ^ w` bits. -/
theorem plantedSum_alike (hK : Sized K w) (hw : Admissible α w) :
    (fun a => plantedSum (K a → F2) (strings w a) (summands w a)) ≈ₕ fun _ => unif _ := by
  obtain ⟨φ, hφ, inj⟩ := hK.exists_injective
  have listed := hK.listed
  exact Hybrid.use (Hybrid.computational hw) (fun a _ x => .pure (fun i k => x.1 (φ a k) i, fun k => x.2 (φ a k)))
    (inj.mono fun _ inj _ => plantedSum_eq_restrict inj) (inj.mono fun _ inj _ => unif_eq_restrict inj)

/-- **The basic pad**, equation (11.1). A secret string `y` of `q ^ w` bits becomes a public string plus `q` lookups in a
public table. Any set `N` with at least `q ^ (D * w)` elements can serve for the addresses. -/
theorem Masking.pad (hK : Sized K w) (hw : Admissible α w) (blank : ∀ a, N a)
    (many : ∀ᶠ a in large α, q a ^ (D * w) ≤ Nat.card (N a)) (hN : Listed code N := by fast)
    (hblank : PTime code blank := by fast) :
    Masking fun a (_ : Unit) (y : K a → F2) (c : (N a → K a → F2) × (K a → F2)) (π : Fin (q a) → N a) =>
      y = c.2 + ∑ i, c.1 (π i) := by
  classical
  have listed := hK.listed
  obtain ⟨φ, hφ, inj⟩ := Listed.exists_injective_of_le (ι := fun a : α => Fin (strings w a)) (by ptime) hN hblank
  have hφ := hφ.unlam
  -- The list of addresses is filled up to length `q` with `blank`, and the public string makes up for these lookups.
  obtain ⟨table, htable, table_apply⟩ : ∃ table : ∀ a, (Fin (strings w a) → K a → F2) → N a → K a → F2, Fast table ∧
      ∀ a, Function.Injective (φ a) → ∀ H i, table a H (φ a i) = H i :=
    ⟨fun a H n => ∑ i, if φ a i = n then H i else 0, by fast, fun a inj H i => by simp [inj.eq_iff]⟩
  obtain ⟨pub, eq, hpub⟩ : ∃ pub : ∀ a, (Fin (strings w a) → K a → F2) × (K a → F2) → (N a → K a → F2) × (K a → F2),
      (pub = fun a x => (table a x.1, x.2 - (q a - summands w a) • table a x.1 (blank a))) ∧ Fast pub := ⟨_, rfl, by fast⟩
  refine ⟨fun a _ y => (unif (Fin (strings w a) → K a → F2)).bind fun H => (fixedWeight (strings w a) (summands w a)).map
      fun z => (pub a (H, y - ∑ i, z i • H i), fun i => ((ones z).map (φ a)).getD i.val (blank a)),
    fun a _ => law (pub a), by fast, by fast, many.mono fun a many _ y c mem => ?_, ?_⟩
  · obtain ⟨H, -, mem⟩ := Law.mem_support_bind.1 mem
    obtain ⟨z, hz, rfl⟩ := Law.mem_support_map.1 mem
    have length : ((ones z).map (φ a)).length = summands w a := by
      rw [List.length_map, length_ones, (mem_support_fixedWeight (summands_le_strings w a)).1 hz]
    have inj := inj a ((Nat.card_fin _).trans_le ((strings_le w a).trans many))
    subst eq
    dsimp only
    rw [sum_getD (table a H) _ _ _ (length.trans_le (summands_le w a)), length, List.map_map, sum_map_ones]
    simp only [Function.comp, table_apply a inj]
    abel
  · refine Hybrid.use (plantedSum_alike hK hw) (fun a y x => .pure (pub a (x.1, y.2 - x.2))) (.of_forall fun _ _ => rfl)
      (.of_forall fun a y => ?_)
    exact (law_equiv ((Equiv.refl _).prodCongr (Equiv.subLeft y.2)) (pub a)).symm

end PlantedXor
