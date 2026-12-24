import KeysThatCompose.Comparing
import KeysThatCompose.Pairs

/-!
# Key recovery on one orbit (Theorem 6.4)

Eve can break the walk on pairs only by comparing keys, and whoever can compare keys can find them.
-/

namespace KeysThatCompose
open Complexity Cryptography Filter

section
variable {G X : Type} [Group G] [Finite G] [MulAction G X] {t S : ℕ}

/-- The real key is a working key. -/
theorem le_recoveryRate {μ : Law X} {A : (Fin t → X × X) → G} {p : ℝ}
    (finds : ∀ g, p ≤ (knownPairs μ t g).pr (A · = g)) : p ≤ recoveryRate μ A :=
  Law.const_le_ex _ fun g => (finds g).trans <|
    Law.pr_le_ex _ (fun _ => Law.pr_nonneg ..) fun _ found => (μ.pr_eq_one fun _ => by rw [found]).ge

/-- If no key changed the public block, then every key would work. -/
theorem ResistsKeyRecovery.moves [Bits G] [Bits X] {x : X} (h : ResistsKeyRecovery G (randomEncryption G x) t S) :
    ∃ g : G, g • x ≠ x := by
  by_contra! fixed
  have fails := h (fun _ => 1) (IsProj.const _).hasCirc
  norm_num [recoveryRate, randomEncryption, fixed, Law.pr] at fails

end

theorem agreement_unless_keys_are_found : AgreementUnlessKeysAreFound := fun C ν hC hν => by
  obtain ⟨a, b, m, P, efficient, few, secure⟩ := agreement_unless_keys_are_compared C ν hC hν
  obtain ⟨c, -, find⟩ := comparing_keys_finds_them C hC
  refine ⟨a, b, m, P, efficient, few, secure.of_reduction (d := c + 10) (by omega) ?_⟩
  filter_upwards [eventually_ge_atTop 7] with n large S hS hard
  refine hard.mono (one_div_natCast_le (by omega) (Nat.le_self_pow (by omega) S)) fun x ⟨moves, resists⟩ =>
    ⟨moves, by_contra fun compares => ?_⟩
  have enough : 6400 * n ^ 2 * S ^ 2 * Nat.log 2 n ≤ S ^ (c + 10) :=
    calc _ ≤ S ^ 5 * S ^ 2 * S ^ 2 * S := by
          gcongr
          exacts [le_trans (by norm_num) (Nat.pow_le_pow_left (large.trans hS) 5), (Nat.log_le_self 2 n).trans hS]
      _ = S ^ 10 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨A, circ, finds⟩ := find n large S hS x compares _ enough
  obtain ⟨g, fails⟩ := resists A (circ.mono (Nat.pow_le_pow_right (by omega) (by omega)))
  exact fails.not_ge (finds g)

theorem one_orbit : OneOrbit := fun C ν hC hν => by
  obtain ⟨a, b, m, P, efficient, few, secure⟩ := agreement_unless_keys_are_found C ν hC hν
  refine ⟨a, b, m, P, efficient, few, secure.of_reduction one_pos (.of_forall fun n S _ hard => ?_)⟩
  rw [pow_one] at hard
  refine hard.mono le_rfl fun x resists => ⟨resists.moves, fun A circ => ?_⟩
  by_contra! finds
  linarith [resists A circ, le_recoveryRate finds]

/-- The case of a public block that is a constant of the cipher, where there are no exceptional blocks to allow for. -/
theorem one_orbit_of_constant_block (C : ∀ n, Cipher (EvenKey n)) (x : ∀ n, (C n).Block) (hC : Cipher.IsEfficient C)
    (hx : PolyTime x) : KeyAgreementIn (fun n => 2 * n - 3)
      (AsLongAs fun n S => ResistsKeyRecovery (EvenKey n) (randomEncryption (EvenKey n) (x n)) S S) := by
  have := hx.ptime
  obtain ⟨a, b, m, P, efficient, few, secure⟩ := one_orbit C (fun n => .pure (x n)) hC (drawable_iff.2 (by ptime))
  refine ⟨a, b, m, P, efficient, few, secure.of_reduction one_pos (.of_forall fun n S _ resists => ?_)⟩
  rw [pow_one] at resists
  simp [NearlyAll, Law.pr, resists]

end KeysThatCompose
