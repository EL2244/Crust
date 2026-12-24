import OwnKey.Background.Blocks
import OwnKey.Background.Distinguishers
import Shared.Probability.Birthday
import Shared.Probability.Part

/-! # From advantage 1/3 to advantage 1/Z

The table of the mixed cipher under one key contains its tables under all related keys, and these are as good as fresh
keys. So a distinguisher can be run many times over, and a small advantage would grow into a large one. -/

noncomputable section
namespace OwnKey
open Complexity Cryptography Function

variable {n R S Z : ℕ} {P : Str n → Str n}

/-! ## Many views of one table -/

variable {ι : Type} [Fintype ι] {x : ι → Str n}

/-- The values Π(xᵢ ⊕ d) ⊞ d' of a table Π, for each of R pairs (d, d'). -/
def views (x : ι → Str n) (d : Fin R → Str n × Str n) (table : Str n → Str n) : Fin R → ι → Str n :=
  fun t i => table (x i + (d t).1) ⊞ₙ (d t).2

theorem hasCirc_views (x : ι → Str n) (d : Fin R → Str n × Str n) :
    HasCirc (views x d) (R * (Fintype.card ι * (5 * n))) :=
  (HasCirc.pi_const fun t => .pi_const fun i => hasCirc_addMod (IsProj.apply (x i + (d t).1)).wiring
    (IsProj.const (d t).2).wiring).mono (by simp)

/-- The views of the cipher are the ciphertexts of x under independent uniform keys. -/
theorem views_of_cipher : ((unif (Fin R → Str n × Str n)).bind fun d => (law (mixedCipher P)).map (views x d)) =
    (law fun key i => mixedCipher P key (x i)).iid (Fin R) := by
  refine (Law.bind_comm _ (unif _) fun d key => .pure (views x d (mixedCipher P key))).trans <|
    (Law.bind_congr _ fun key => ?_).trans (Law.bind_const ..)
  rw [← law_equiv (shiftKey key), Law.iid, ← law_pi_eq_pi]
  exact law_congr fun d => funext₂ fun t i => by rw [shiftKey_comm, mixedCipher_shiftKey, views]

/-- Random shifts of distinct plaintexts rarely collide. -/
theorem pr_shifts_collide_le (distinct : Injective x) :
    ((unif (Fin R → Str n × Str n)).pr fun d => ¬Injective fun p : Fin R × ι => x p.2 + (d p.1).1) ≤
      (R * Fintype.card ι) ^ 2 / 2 ^ n := by
  have pair (p q : Fin R × ι) :
      ((unif (Fin R → Str n × Str n)).pr fun d => x p.2 + (d p.1).1 = x q.2 + (d q.1).1 ∧ p ≠ q) ≤ 1 / 2 ^ n := by
    by_cases same : q.1 = p.1
    · exact (Law.pr_eq_zero _ fun d ⟨collide, differ⟩ =>
        differ (Prod.ext same.symm (distinct (add_right_cancel (same ▸ collide))))).trans_le (by positivity)
    · refine (isPart_update p.1).pr_le fun d => ?_
      rw [← pr_block_eq (-x p.2 + (x q.2 + (d q.1).1)), ← pr_unif_fst (Ξ := Str n) (· = _)]
      exact Law.pr_mono _ fun a collide => eq_neg_add_of_add_eq (by simpa [same] using collide.1)
  refine le_trans (Law.pr_mono _ fun d collide => ?_)
    ((Law.pr_exists_le_card_mul_const _ fun pq : _ × _ => pair pq.1 pq.2).trans_eq (by simp; ring))
  obtain ⟨p, q, collide⟩ := not_injective_iff.1 collide
  exact ⟨(p, q), collide⟩

/-- The views of a random permutation are close to uniform. -/
theorem views_of_permutation (distinct : Injective x) :
    Close ((R * Fintype.card ι) ^ 2 / 2 ^ n + (R * Fintype.card ι) ^ 2 / 2 ^ n)
      ((unif (Fin R → Str n × Str n)).bind fun d => (randomPermutation n).map (views x d))
      ((unif (ι → Str n)).iid (Fin R)) := by
  rw [← unif_fun, ← Law.bind_const (unif (Fin R → Str n × Str n)) (unif (Fin R → ι → Str n))]
  refine (Close.bind_of_bad _ (by positivity) fun d spread => ?_).mono
    (add_le_add le_rfl (pr_shifts_collide_le distinct))
  let add := (Equiv.curry (Fin R) ι (Str n)).trans (.piCongrRight fun t => .piCongrRight fun _ => addModEquiv (d t).2)
  rw [← law_bijective add.bijective]
  exact ((close_permutation_values (not_not.1 spread) le_rfl).map add).mono (by simp)

/-! ## The cipher at distinct plaintexts -/

/-- Under a uniform key, the ciphertexts of any Z distinct plaintexts are Z-indistinguishable from a uniform string. -/
def CiphertextsLookRandom (P : Str n → Str n) (Z : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (x : ι → Str n), Injective x → Fintype.card ι ≤ Z →
    Pseudorandom (law fun key i => mixedCipher P key (x i)) Z (1 / Z)

/-- **The first step of Theorem 1.2.** Many views of the cipher look like many views of a random permutation, and so
like uniform strings. Hence one view does, with a much smaller advantage. -/
theorem MixedCipherIsPseudorandom.ciphertextsLookRandom (secure : MixedCipherIsPseudorandom P S) (two_le : 2 ≤ Z)
    (length_le : n ≤ Z) (small : Z ^ 32 ≤ S) (below_birthday : Z ^ 18 ≤ 2 ^ n) : CiphertextsLookRandom P Z := by
  intro ι _ x distinct few
  have fits : Z ^ 25 + 16 * Z ^ 2 * (Fintype.card ι * (5 * n)) ≤ Z ^ 32 := by monomial_bound two_le
  have many := Indist.bind (unif _) fun d => Indist.map secure (hasCirc_views x d) (fits.trans small)
  rw [views_of_cipher] at many
  refine indist_of_many_samples two_le ((many.trans (views_of_permutation distinct).indist).mono le_rfl ?_)
  have rare : ((16 * Z ^ 2 : ℕ) * Fintype.card ι) ^ 2 / 2 ^ n ≤ (1 / 12 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    exact_mod_cast le_trans (by monomial_bound two_le) below_birthday
  linarith

end OwnKey
