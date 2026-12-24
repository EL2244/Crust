import WalkingOut.Oracle.Construction.AllLengths
import WalkingOut.Oracle.Construction.Sparse
import WalkingOut.Oracle.Construction.Union

/-!
# The forests that a protocol can reach (Section 10.5)

A circuit of size `n` can reach only the forests whose strings have at most `n` bits. Their union is uniformly random,
and it is sparse once the smallest ones are fixed.
-/

noncomputable section
namespace WalkingOut.Oracle.Forests
open Finset Forest
variable (F : Forests) (n Θ : ℕ) {ℓ : ℕ}

/-- The lengths whose strings have at most `n` bits. -/
def visible : Finset ℕ := {ℓ ∈ range (n + 1) | (F.shape ℓ).s ≤ n}

theorem le_s (ℓ : ℕ) : ℓ ≤ (F.shape ℓ).s := (F.long ℓ).trans (Nat.le_mul_of_pos_left _ four_pos)

variable {F n} in
theorem mem_visible : ℓ ∈ F.visible n ↔ (F.shape ℓ).s ≤ n :=
  mem_filter.trans (and_iff_right_of_imp fun short => mem_range_succ_iff.2 ((F.le_s ℓ).trans short))

theorem card_visible_le : Fintype.card (F.visible n) ≤ n + 1 :=
  (Fintype.card_coe _).trans_le ((card_filter_le _ _).trans_eq (card_range _))

/-- The union of the visible forests. Those with `2^w < Θ` are the paper's small tables, and count as fixed. -/
@[reducible] def joined : Forest :=
  .sigma (fun ℓ : F.visible n => (F.shape ℓ).forest) (fun ℓ => Θ ≤ 2 ^ (F.shape ℓ).w) n fun ℓ => by
    have short : 4 * (F.shape ℓ).w ≤ n := mem_visible.1 ℓ.2
    have := (F.shape ℓ).le_w
    show (F.shape ℓ).T ≤ n
    omega

/-- Its configuration. -/
def join (x : F.Config) : (F.joined n Θ).Config := fun j => x j.1.1 (j.1.2, j.2)

/-- That configuration is uniform. -/
theorem measure_join (E : (F.joined n Θ).Config → Prop) :
    F.measure.real {x | E (F.join n Θ x)} = (unif (F.joined n Θ).Config).pr E :=
  let together : (∀ ℓ : F.visible n, (F.shape ℓ).forest.Config) ≃ (F.joined n Θ).Config :=
    { toFun := fun y j => y j.1.1 (j.1.2, j.2), invFun := component }
  (uniformProduct_restrict (Ω := fun ℓ => (F.shape ℓ).forest.Config) (F.visible n) fun y => E (together y)).trans
    (pr_unif_equiv together E)

/-- The union is sparse, because each of its at most `n + 1` unfixed members has `2^w ≥ Θ`. -/
def sparse (B : ℕ) (pos : 1 ≤ Θ) : (F.joined n Θ).Sparse B ((n + 1) * (B + 1) / Θ) :=
  .sigma (σ := (B + 1) / Θ) (fun ℓ : F.visible n => (F.shape ℓ).sparse B)
    (fun ℓ large => by gcongr; exact mod_cast large) (by positivity)
    (by rw [mul_div_assoc]; gcongr; exact mod_cast F.card_visible_le n)

end WalkingOut.Oracle.Forests
