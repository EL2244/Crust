import OptimalRounds.General.LowerBounds

/-!
# The time that a change takes to spread (Remark 11.3)

A round multiplies the number of words in which two states differ by at most `a`. So if `a ^ r` is less than the number
of words, then two inputs that differ in one word have outputs that agree in some fixed word, for every key. A uniform
permutation rarely does that.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Equiv Finset Function AESIndependence
open MulAction (is_two_pretransitive_iff)

variable {W V : Type} [AddCommGroup W] {m a t : ℕ}

/-- A change in the word at `p` reaches at most `a ^ r` words. -/
theorem exists_reach (E : Cipher W m a) (p : Fin m × Fin a) {x x' : Fin m → Fin a → W}
    (same : ∀ q ≠ p, uncurry x q = uncurry x' q) (r : ℕ) :
    ∃ reach : Finset (Fin m × Fin a), #reach ≤ a ^ r ∧ ∀ keys, ∀ q ∉ reach,
      uncurry (keyAlternating (fun _ => E.round) r keys x) q =
        uncurry (keyAlternating (fun _ => E.round) r keys x') q := by
  induction r with
  | zero => exact ⟨{p}, by simp, fun keys q hq => congrArg (· + keys 0 q.1 q.2) (same q (by simpa using hq))⟩
  | succ r ih =>
    obtain ⟨reach, few, agree⟩ := ih
    refine ⟨(reach ×ˢ univ).image fun ((q, j) : _ × Fin a) => E.shuffle (q.1, j), card_image_le.trans ?_,
      fun keys q hq => ?_⟩
    · simpa [pow_succ] using Nat.mul_le_mul_right a few
    have column : keyAlternating (fun _ => E.round) r (Fin.init keys) x (E.shuffle.symm q).1 =
        keyAlternating (fun _ => E.round) r (Fin.init keys) x' (E.shuffle.symm q).1 :=
      funext fun i => agree _ ((E.shuffle.symm q).1, i) fun mem =>
        hq (mem_image.2 ⟨(((E.shuffle.symm q).1, i), (E.shuffle.symm q).2), by simpa using mem, by simp⟩)
    exact congrArg (fun v : Fin a → W => E.mix (E.shuffle.symm q).1 (fun i => E.sbox (E.shuffle.symm q).1 i (v i))
      (E.shuffle.symm q).2 + keys (Fin.last _) q.1 q.2) column

variable [Fintype V]

theorem exists_injective_extending (ht : t + 2 ≤ Fintype.card V) {v v' : V} (ne : v ≠ v') :
    ∃ x : Fin (t + 2) → V, Injective x ∧ x 0 = v ∧ x 1 = v' := by
  obtain ⟨x⟩ : Nonempty (Fin (t + 2) ↪ V) := Embedding.nonempty_of_card_le (by simpa)
  obtain ⟨π, maps⟩ := is_two_pretransitive_iff.1 (Perm.isMultiplyPretransitive V 2) (x.injective.ne zero_ne_one) ne
  exact ⟨π ∘ x, π.injective.comp x.injective, maps⟩

/-- Under a uniform permutation, two outputs agree in a given bit less than half of the time. -/
theorem pr_same_bit_lt [AddCommGroup V] (bit : V →+ ZMod 2) {one v v' : V} (hone : bit one = 1) (ne : v ≠ v') :
    ((unif (Perm V)).pr fun π => bit (π v) = bit (π v')) < 1 / 2 := by
  classical
  -- Flipping the bit of the second output matches each such permutation with one that has different bits.
  let flip (π : Perm V) : Perm V := swap (π v') (π v' + one) * π
  have second (π : Perm V) : flip π v' = π v' + one := swap_apply_left _ _
  have first (π : Perm V) (same : bit (π v) = bit (π v')) : flip π v = π v :=
    swap_apply_of_ne_of_ne (π.injective.ne ne) fun h => by simp [h, hone] at same
  have injective : Injective flip := fun π π' h => by
    have same : π v' = π' v' := add_right_cancel (by rw [← second, h, second] : π v' + one = π' v' + one)
    simpa [flip, same] using h
  -- It misses the permutations whose two outputs differ by exactly `one`.
  have one_ne : one ≠ 0 := by rintro rfl; simp at hone
  obtain ⟨missed, missed_v, missed_v'⟩ : ∃ π : Perm V, π v = 0 ∧ π v' = one :=
    is_two_pretransitive_iff.1 (Perm.isMultiplyPretransitive V 2) ne one_ne.symm
  have fewer : #{π : Perm V | bit (π v) = bit (π v')} < #{π : Perm V | ¬bit (π v) = bit (π v')} := by
    rw [← card_image_of_injective _ injective]
    refine card_lt_card ((ssubset_iff_of_subset ?_).2 ⟨missed, by simp [missed_v, missed_v', hone], ?_⟩)
    · refine image_subset_iff.2 fun π hπ => ?_
      have same := (mem_filter.1 hπ).2
      simp [first π same, second, same, hone]
    · simp only [mem_image, mem_filter, mem_univ, true_and, not_exists, not_and]
      rintro π same rfl
      rw [first π same] at missed_v
      rw [second, add_eq_right] at missed_v'
      exact ne (π.injective (missed_v.trans missed_v'.symm))
  have less : ((unif (Perm V)).pr fun π => bit (π v) = bit (π v')) <
      (unif (Perm V)).pr fun π => ¬bit (π v) = bit (π v') := by
    rw [pr_unif, pr_unif]
    exact div_lt_div_of_pos_right (Nat.cast_lt.2 fewer) (Nat.cast_pos.2 Fintype.card_pos)
  rw [Law.pr_not] at less
  linarith

/-- A cipher under which two outputs always agree in some bit is far from pairwise independent. -/
theorem not_close_of_same_bit [AddCommGroup V] {K : Type} [Finite K] [Nonempty K] {e : K → V → V} (bit : V →+ ZMod 2)
    {one v v' : V} (hone : bit one = 1) (ne : v ≠ v') (same : ∀ key, bit (e key v) = bit (e key v'))
    (ht : t + 2 ≤ Fintype.card V) {ε : ℝ} (hε : ε < 1) :
    ¬(SeparationAtMost (law e) (t + 2) ε ∨ StatisticallyClose (law e) (t + 2) (1 / 2)) := by
  obtain ⟨x, hx, rfl, rfl⟩ := exists_injective_extending ht ne
  rintro (separation | close)
  · obtain ⟨y, hy, y₀, y₁⟩ := exists_injective_extending (v := 0) (v' := one) ht (by rintro rfl; simp at hone)
    have occurs := (mul_pos (sub_pos.2 hε) (p₀_pos ht)).trans_le (separationAtMost_iff.1 separation x y hx hy)
    rw [sends, pr_law] at occurs
    obtain ⟨key, maps⟩ := Law.exists_of_pr_pos _ occurs
    simpa [maps, y₀, y₁, hone] using same key
  · have advantage := (abs_le.1 (close x hx fun y => bit (y 0) = bit (y 1))).2
    simp only [Law.pr_map, uniformPermutation, pr_law, comp_apply, same, Law.pr_true] at advantage
    linarith [pr_same_bit_lt bit hone ne]

theorem diffusion_needed {b r : ℕ} {ε : ℝ} (E : Cipher (Word b) m a) (hb : 0 < b) (two_le : 2 ≤ t)
    (ht : t ≤ Fintype.card (Fin m → Fin a → Word b)) (hε : ε < 1)
    (close : SeparationAtMost (E.rounds r) t ε ∨ StatisticallyClose (E.rounds r) t (1 / 2)) : m * a ≤ a ^ r := by
  by_contra! fewer
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' two_le
  obtain ⟨p⟩ : Nonempty (Fin m × Fin a) :=
    Fintype.card_pos_iff.1 (by simp only [Fintype.card_prod, Fintype.card_fin]; omega)
  let changed : Fin m → Fin a → Word b := fun c i _ => if (c, i) = p then 1 else 0
  obtain ⟨reach, few, agree⟩ := exists_reach E p (x := changed) (x' := 0) (fun q hq => funext fun _ => ite_eq_right hq) r
  obtain ⟨q, -, beyond⟩ := exists_mem_notMem_of_card_lt_card (t := univ) (few.trans_lt (by simpa using fewer))
  exact not_close_of_same_bit (.mk' (fun x : Fin m → Fin a → Word b => x q.1 q.2 ⟨0, hb⟩) fun _ _ => rfl)
    (one := 1) (v := changed) (v' := 0) rfl (fun h => by simpa [changed] using congrFun₃ h p.1 p.2 ⟨0, hb⟩)
    (fun keys => congrFun (agree keys q beyond) ⟨0, hb⟩) ht hε close

end OptimalRounds.Sparse
