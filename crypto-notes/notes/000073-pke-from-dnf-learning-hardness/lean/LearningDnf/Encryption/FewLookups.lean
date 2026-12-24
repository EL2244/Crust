import LearningDnf.Encryption.Pads
import LearningDnf.Encryption.Shallow
import LearningDnf.Identity

/-! # The hypothesis of the Three XORs scheme, from a generator with few lookups

Here the number K of lookups in a product is at most a fixed power of the scheme's parameter ω = 2^j, and the pointers
are much longer. Then the overhead of the identity does not grow with their length z, so one setting serves for all z.
The paper quotes this case from note 000075 on circuit minimization. We get it from the same theorem on many keys as the
other case. -/

noncomputable section
namespace LearningDnf
open Filter Generic Encryption

variable {κ c₀ x : ℕ}

private theorem sq_le_two_pow {z : ℕ} (h : 5 ≤ z) : z * z ≤ 2 ^ z :=
  Nat.le_induction (by decide) (fun z _ ih => by rw [pow_succ]; nlinarith) z h

/-- With U = 2^(E j), let K ≤ (8U)^x. A lookup generator and a hard hint problem give the scheme's hypothesis, for every
depth W that leaves room for a product of K factors. -/
theorem hypothesis_of_few_lookups_of_le (large : Large κ c₀) (pos : 0 < x) :
    ∃ c, ∀ᶠ j : ℕ in atTop, ∀ W z K L, x * (E κ * j + 3) + 4 ≤ W → 2 ^ (c * j) ≤ z → K ≤ 2 ^ (x * (E κ * j + 3)) →
      HasLookupGenerator (2 ^ j * (U κ j * z)) K z (L + 2 ^ j * (U κ j * z)) →
      HintIsHard (2 * z) (L + 2 ^ j * (U κ j * z)) → HintIsHard ((W + 1) * z) L → Hypothesis κ W j z L := by
  obtain ⟨c, c_pos, pads⟩ := pads_of_generator
  obtain ⟨j₀, settings⟩ := ThreeXors.matrix_gives_pads κ c₀ x large.1 pos
  -- Both K and U are at most ω^e. The overhead is τ = 2^i with i = j/c.
  obtain ⟨e, he⟩ : ∃ e, e = x * (E κ + 3) := ⟨_, rfl⟩
  obtain ⟨c', identities⟩ := identities_for_few_lookups (e * (2 * c))
  obtain ⟨i₀, identities⟩ := eventually_atTop.1 identities
  refine ⟨c' + e, ?_⟩
  filter_upwards [eventually_ge_atTop (j₀ + 3), eventually_ge_atTop ((i₀ + 1) * c)]
    with j j_ge i_ge W z K L depth z_ge K_le generator hints hints'
  have pow {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right two_pos h
  replace i_ge : i₀ + 1 ≤ j / c := (Nat.le_div_iff_mul_le c_pos).2 i_ge
  have K_small : 2 ^ (x * (E κ * j + 3)) ≤ 2 ^ (e * j) := pow <| by
    rw [he, mul_assoc]; exact Nat.mul_le_mul_left x (by rw [add_mul]; omega)
  have U_small : U κ j ≤ 2 ^ (e * j) := le_trans (by
    rw [U, ← pow_mul']; exact pow ((Nat.le_add_right _ 3).trans (Nat.le_mul_of_pos_left _ pos))) K_small
  have eight_le : 2 ^ 3 ≤ 2 ^ (x * (E κ * j + 3)) := pow ((Nat.le_add_left 3 _).trans (Nat.le_mul_of_pos_left _ pos))
  have le_z : 2 ^ (e * j) ≤ z := (pow (Nat.mul_le_mul_right j (by omega))).trans z_ge
  have le_power : 2 ^ (e * j) ≤ 2 ^ (e * (2 * c) * (j / c)) := pow <| by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left e (by have := Nat.lt_mul_div_succ j c_pos; nlinarith)
  have five_le : 5 ≤ z := by omega
  have fits {a : ℕ} (h : a ≤ 2 ^ (e * j)) : a * z ≤ 2 ^ z :=
    (Nat.mul_le_mul_right z (h.trans le_z)).trans (sq_le_two_pow five_le)
  have z_le : z ≤ U κ j * z := Nat.le_mul_of_pos_left z (Nat.pow_pos j.two_pow_pos)
  have overhead : (2 ^ (j / c)) ^ c ≤ 2 ^ j := by rw [← pow_mul]; exact pow (Nat.div_mul_le_self j c)
  have loss := Nat.mul_le_mul_right (U κ j * z) overhead
  have addresses : 4 * (U κ j * z) + 3 ≤ 2 ^ j * (U κ j * z) := by
    have := Nat.mul_le_mul_right (U κ j * z) (pow (show 3 ≤ j by omega))
    omega
  replace generator := generator.mono (Nat.two_pow_pos _) le_rfl K_le le_rfl le_rfl
  refine ⟨?_, ?_, hints'⟩
  · exact pads large (settings j (by omega)).1 rfl (Nat.two_pow_pos _) (by omega) (fits K_small) (fits U_small)
      (identities (j / c) (by omega) _ z _ (K_small.trans le_power)
        ((pow (Nat.mul_le_mul (by omega) (Nat.div_le_self j c))).trans z_ge) z_le
        (Nat.mul_le_mul_right z (U_small.trans le_power)))
      overhead (generator.mono (Nat.two_pow_pos _) loss le_rfl le_rfl (by omega)) (hintIsHard_of_le hints (by omega))
  · exact shallow_of_generator (generator.mono (Nat.two_pow_pos _) le_rfl le_rfl le_rfl (Nat.le_add_right L _)) addresses
      five_le (Nat.two_pow_pos _) ((K_small.trans le_z).trans Nat.lt_two_pow_self.le) le_rfl
      (Nat.mul_le_mul_right z ((Nat.le_add_left 4 _).trans depth)) depth

/-- The same for the setting (x (E j + 4), j), which is the one in the paper. -/
theorem hypothesis_of_few_lookups (large : Large κ c₀) (pos : 4 ≤ x) :
    ∃ c, ∀ᶠ j : ℕ in atTop, Setting c₀ (x * (E κ * j + 4)) j ∧ ∀ z K L, 2 ^ (c * j) ≤ z → K ≤ 2 ^ (x * (E κ * j + 3)) →
      HasLookupGenerator (2 ^ j * (U κ j * z)) K z (L + 2 ^ j * (U κ j * z)) →
      HintIsHard (2 * z) (L + 2 ^ j * (U κ j * z)) → HintIsHard ((x * (E κ * j + 4) + 1) * z) L →
      Hypothesis κ (x * (E κ * j + 4)) j z L := by
  obtain ⟨c, hypothesis⟩ := hypothesis_of_few_lookups_of_le large (x := x) (by omega)
  obtain ⟨j₀, settings⟩ := ThreeXors.matrix_gives_pads κ c₀ x large.1 (by omega)
  refine ⟨c, ?_⟩
  filter_upwards [hypothesis, eventually_ge_atTop j₀] with j hypothesis j_ge
  exact ⟨(settings j j_ge).1, fun z K L => hypothesis _ z K L (by rw [Nat.mul_succ x (_ + 3)]; omega)⟩

end LearningDnf
