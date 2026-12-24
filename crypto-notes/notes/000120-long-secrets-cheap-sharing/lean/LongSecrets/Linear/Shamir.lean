import Shared.Algebra.Fields.Defs
import Shared.Algebra.Polynomial.Lagrange
import LongSecrets.Linear.Schemes
/-!
# Shamir's threshold scheme

The secret is read as an element `s` of the extension `K` of degree `L`. The dealer's polynomial is `s + X p`, for a uniform `p` of
degree less than `t - 1`.
-/
noncomputable section
namespace LongSecrets.LinearScheme
open Finset Module Function Polynomial FiniteField

theorem exists_points (ι K : Type) [Fintype ι] [Field K] [Fintype K] :
    ∃ α : ι → K, Fintype.card ι < Fintype.card K → Injective α ∧ ∀ i, α i ≠ 0 := by
  classical
  by_cases h : Fintype.card ι < Fintype.card K
  · obtain ⟨e⟩ : Nonempty (ι ↪ Kˣ) := Embedding.nonempty_of_card_le (by rw [Fintype.card_units]; omega)
    exact ⟨fun i => e i, fun _ => ⟨Units.val_injective.comp e.injective, fun i => (e i).ne_zero⟩⟩
  · exact ⟨0, fun h' => absurd h' h⟩

/-- A point of `K` for each party. The points are distinct and nonzero if there is room. -/
def point {ι : Type} [Fintype ι] (K : Type) [Field K] [Fintype K] : ι → K := (exists_points ι K).choose

variable (F : Type) [Field F] [Finite F] (L : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Shamir's scheme among the parties in `P`, with threshold `t`. The other parties get nothing. -/
def shamir (P : Finset ι) (t : ℕ) : LinearScheme F L ι where
  Coins := Fin (t - 1) → ExtensionOfDegree F L
  Share i := ↥(P ∩ {i}) → ExtensionOfDegree F L
  share i := LinearMap.pi fun _ =>
    { toFun := fun (s, p) => pad F _ _ s + point _ i * ∑ d, p d * point _ i ^ (d : ℕ)
      map_add' := fun x y => by simp [add_mul, sum_add_distrib]; ring
      map_smul' := fun c x => by simp [← smul_sum] }

variable {F L} {P A : Finset ι} {t : ℕ}

theorem size_shamir (hL : L ≠ 0) (i : ι) : (shamir F L P t).size i = if i ∈ P then L else 0 := by
  refine (finrank_pi_fintype F (M := fun _ : ↥(P ∩ {i}) => ExtensionOfDegree F L)).trans ?_
  rw [sum_const, finrank_extensionOfDegree F hL, card_univ, Fintype.card_coe]
  split_ifs with h <;> simp [h]

theorem size_shamir_le (hL : L ≠ 0) (i : ι) : (shamir F L P t).size i ≤ L := by
  rw [size_shamir hL]
  split_ifs <;> omega

private theorem share_eq_zero_iff (i : ι) (s : Fin L → F) (p : degreeLT (ExtensionOfDegree F L) (t - 1)) :
    (shamir F L P t).share i (s, degreeLTEquiv _ _ p) = 0 ↔ (i ∈ P → pad F _ _ s + point _ i * p.1.eval (point _ i) = 0) := by
  rw [eval_eq_sum_of_mem_degreeLT p.2]
  exact ⟨fun h hi => congrFun h ⟨i, by simp [hi]⟩, fun h => funext fun ⟨j, hj⟩ => h (by grind)⟩

private theorem point_spec (room : Fintype.card ι < Nat.card F ^ L) :
    Injective (point (ExtensionOfDegree F L) : ι → _) ∧ ∀ i : ι, point (ExtensionOfDegree F L) i ≠ 0 := by
  refine (exists_points ι (ExtensionOfDegree F L)).choose_spec (room.trans_le ?_)
  rcases eq_or_ne L 0 with rfl | hL
  · exact Fintype.card_pos
  · rw [← Nat.card_eq_fintype_card, natCard_eq_pow_finrank (K := F) (V := ExtensionOfDegree F L), finrank_extensionOfDegree F hL]

/-- Any `t` shares determine the secret, since a polynomial of degree less than `t` with `t` roots is zero. -/
theorem reveals_shamir (room : Fintype.card ι < Nat.card F ^ L) (ht : 1 ≤ t) (h : t ≤ #(A ∩ P)) : (shamir F L P t).Reveals A := by
  intro s r zero
  rcases eq_or_ne L 0 with rfl | hL
  · exact Subsingleton.elim _ _
  obtain ⟨p, rfl⟩ := (degreeLTEquiv (ExtensionOfDegree F L) (t - 1)).surjective r
  have low : C (pad F _ (ExtensionOfDegree F L) s) + X * p.1 ∈ degreeLT _ #(A ∩ P) := mem_degreeLT_iff_coeff.2 fun k hk => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simpa [coeff_C] using mem_degreeLT_iff_coeff.1 p.2 k (by omega)
  have vanishes := eq_zero_of_degree_lt_of_eval_index_eq_zero _ (point_spec room).1.injOn (mem_degreeLT.1 low) fun i hi => by
    simpa using (share_eq_zero_iff i s p).1 (zero i (mem_inter.1 hi).1) (mem_inter.1 hi).2
  exact pad_injective (F := F) (W := ExtensionOfDegree F L) (by simp [finrank_extensionOfDegree F hL])
    (by simpa using congrArg (Polynomial.eval 0) vanishes)

/-- Fewer than `t` shares say nothing, since `p` can take any values at `t - 1` points. -/
theorem hides_shamir (room : Fintype.card ι < Nat.card F ^ L) (h : #(A ∩ P) < t) : (shamir F L P t).Hides A := by
  intro s
  obtain ⟨distinct, nonzero⟩ := point_spec room
  obtain ⟨p, low, values⟩ := exists_mem_degreeLT_eval_eq (s := A ∩ P) distinct.injOn fun i => -pad F _ _ s / point _ i
  refine ⟨degreeLTEquiv _ (t - 1) ⟨p, degreeLT_mono (by omega) low⟩, fun i hi => (share_eq_zero_iff i s _).2 fun hP => ?_⟩
  rw [values i (mem_inter.2 ⟨hi, hP⟩), mul_div_cancel₀ _ (nonzero i), add_neg_cancel]

end LongSecrets.LinearScheme
