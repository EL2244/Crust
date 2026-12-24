import OneWayActions.Votes.Histories
import OneWayActions.Tables.Overwriting

/-!
# Encodings are sparse

Apart from the shortest ones, encodings are unlikely to be guessed or to coincide. These are the terms that the paper
collects in `τ`.
-/

noncomputable section
namespace OneWayActions.Hashing
open Cryptography Classical

variable (H : Hashing)

theorem card_le_of_small {Q : ℕ} (s : Finset H.Position) (h : ∀ z ∈ s, (H.upTo (H.length z)).card ≤ Q) : s.card ≤ Q := by
  rcases s.eq_empty_or_nonempty with rfl | nonempty
  · exact Nat.zero_le _
  obtain ⟨z, mem, longest⟩ := s.exists_max_image H.length nonempty
  exact (Finset.card_le_card fun z' mem' => H.mem_upTo.2 (longest z' mem')).trans (h z mem)

/-- The at most `Q` positions with the shortest encodings. These could be guessed, so every experiment begins by asking for
them all. They are the paper's *small tables*. -/
def small (Q : ℕ) : Finset H.Position :=
  (finite_of_card_le (S := {z | (H.upTo (H.length z)).card ≤ Q}) Q H.card_le_of_small).toFinset

theorem mem_small {H : Hashing} {Q : ℕ} {z : H.Position} : z ∈ H.small Q ↔ (H.upTo (H.length z)).card ≤ Q :=
  Set.Finite.mem_toFinset _

theorem card_small_le (Q : ℕ) : (H.small Q).card ≤ Q := H.card_le_of_small _ fun _ => mem_small.1

/-- The queries that ask for the small tables, as far as their encodings have at most `q` bits. -/
def smallQueries (Q q : ℕ) : List H.Query := ((H.small Q).filter (H.length · ≤ q)).toList.map .encode

variable {H} {U : Finset H.Query} {Q : ℕ}

/-- In order of length, the `k`-th term is at most `1 / k²`. -/
theorem sum_inv_sq_le (s : Finset H.Position) :
    ∑ z ∈ s, 1 / ((H.upTo (H.length z)).card : ℝ) ^ 2 ≤ 2 - 2 / (s.card + 1 : ℝ) := by
  induction s using Finset.induction_on_max_value H.length with
  | empty => simp
  | insert z s new longest ih =>
    have rank : (insert z s).card ≤ (H.upTo (H.length z)).card := Finset.card_le_card <|
      Finset.insert_subset (H.mem_upTo.2 le_rfl) fun z' mem => H.mem_upTo.2 (longest z' mem)
    rw [Finset.sum_insert new]
    rw [Finset.card_insert_of_notMem new] at rank ⊢
    generalize s.card = k at rank ih
    generalize (H.upTo (H.length z)).card = r at rank
    have term : 1 / (r : ℝ) ^ 2 ≤ 1 / (k + 1) ^ 2 := by gcongr; exact_mod_cast rank
    have step : (2 : ℝ) / (k + 1) - 2 / (k + 1 + 1) - 1 / (k + 1) ^ 2 = k / ((k + 1) ^ 2 * (k + 1 + 1)) := by
      field_simp
      ring
    have : (0 : ℝ) ≤ k / ((k + 1) ^ 2 * (k + 1 + 1)) := by positivity
    push_cast
    linarith

/-- A bound on the probability that an encoding in `U` coincides with another one. -/
def crowding (U : Finset H.Query) : ℝ := ∑ i ∈ U with IsEncoding i, (H.upTo (width i)).card / 2 ^ width i

/-- Outside the small tables, that probability is small. -/
theorem crowding_le (h : ∀ z ∈ H.small Q, .encode z ∉ U) : crowding U ≤ 1 / (16 * (Q + 1) ^ 2) := by
  let s := U.preimage Query.encode fun _ _ _ _ => Query.encode.inj
  have mem_s (z) : z ∈ s ↔ .encode z ∈ U := Finset.mem_preimage
  have image : U.filter IsEncoding = s.image .encode := by ext (z | w) <;> simp [mem_s, IsEncoding]
  have term (z) (mem : z ∈ s) : ((H.upTo (H.length z)).card : ℝ) / 2 ^ H.length z ≤
      1 / (32 * (Q + 1) ^ 2) * (1 / ((H.upTo (H.length z)).card : ℝ) ^ 2) := by
    have large : Q + 1 ≤ (H.upTo (H.length z)).card := not_le.1 fun le => h z (mem_small.2 le) ((mem_s z).1 mem)
    have sparse := H.sparse z
    generalize (H.upTo (H.length z)).card = r at large sparse
    have pos : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
    calc (r : ℝ) / 2 ^ H.length z ≤ r / (2 * r) ^ 5 :=
          div_le_div_of_nonneg_left pos.le (by positivity) (by exact_mod_cast sparse)
      _ = 1 / (32 * (r : ℝ) ^ 2) * (1 / (r : ℝ) ^ 2) := by field_simp; norm_num
      _ ≤ _ := by gcongr; exact_mod_cast large
  calc crowding U = ∑ z ∈ s, ((H.upTo (H.length z)).card : ℝ) / 2 ^ H.length z := by
        rw [crowding, image, Finset.sum_image fun _ _ _ _ => Query.encode.inj]
        rfl
    _ ≤ 1 / (32 * (Q + 1) ^ 2) * 2 := by
        refine (Finset.sum_le_sum term).trans ?_
        rw [← Finset.mul_sum]
        gcongr
        exact (sum_inv_sq_le s).trans (sub_le_self _ (by generalize s.card = k; positivity))
    _ = _ := by field_simp; norm_num

/-- Outside the small tables, encodings are very sparse. -/
theorem density_le (h : ∀ z ∈ H.small Q, .encode z ∉ U) : density U ≤ 1 / (16 * (Q + 1) ^ 2) := by
  refine le_trans (Finset.sum_le_sum fun i mem => ?_) (crowding_le h)
  obtain ⟨z, rfl⟩ := (Finset.mem_filter.1 mem).2
  exact div_le_div_of_nonneg_right (Nat.one_le_cast.2 (card_upTo_pos z)) (by positivity)

theorem card_mul_density_le {n B : ℕ} (le : n ≤ B) (h : ∀ z ∈ H.small Q, .encode z ∉ U) :
    n * density U ≤ B * (1 / (16 * (Q + 1) ^ 2)) :=
  (mul_le_mul_of_nonneg_left (density_le h) (Nat.cast_nonneg _)).trans (by gcongr)

/-- The encodings with which the entry `i` could coincide. -/
def otherEncodings (F : Table H.Query) (i : H.Query) : Finset (List Bool) :=
  ((H.upTo (width i)).filter (.encode · ≠ i)).image fun z => F (.encode z)

/-- If drawing the entries `U` afresh spoils a proper table, then one of them coincides with another encoding. -/
theorem exists_mem_otherEncodings {F₀ F : Table H.Query} (proper : F₀.Proper) (mem : F ∈ (redraw U F₀).support)
    (improper : ¬F.Proper) : ∃ i ∈ U.filter IsEncoding, F i ∈ otherEncodings F i := by
  have valid := proper.valid.redraw mem
  by_contra none
  -- Otherwise, encodings that coincide are both old.
  have old (z z' : H.Position) (eq : F (.encode z) = F (.encode z')) (ne : Query.encode z' ≠ .encode z) :
      F (.encode z) = F₀ (.encode z) := by
    have length : H.length z' = H.length z := (valid (.encode z')).symm.trans (eq ▸ valid (.encode z))
    refine (mem_support_redraw.1 mem).2 _ fun fresh => none ⟨_, Finset.mem_filter.2 ⟨fresh, z, rfl⟩, ?_⟩
    exact Finset.mem_image.2 ⟨z', Finset.mem_filter.2 ⟨H.mem_upTo.2 length.le, ne⟩, eq.symm⟩
  refine improper ⟨valid, ?_⟩
  rintro _ _ ⟨z, rfl⟩ ⟨z', rfl⟩ eq
  by_contra ne
  exact ne (proper.injective _ _ ⟨z, rfl⟩ ⟨z', rfl⟩ (by rw [← old z z' eq (Ne.symm ne), ← old z' z eq.symm ne, eq]))

/-- A fresh entry is independent of the other encodings, so it is unlikely to be one of them. -/
theorem pr_mem_otherEncodings_le (F₀ : Table H.Query) {i : H.Query} (fresh : i ∈ U) :
    ((redraw U F₀).pr fun F => F i ∈ otherEncodings F i) ≤ (H.upTo (width i)).card / 2 ^ width i := by
  rw [pr_redraw_update fresh]
  refine Law.ex_le_const _ fun F => ?_
  have same (y) : otherEncodings (Function.update F i y) i = otherEncodings F i :=
    Finset.image_congr fun z hz => Function.update_of_ne (Finset.mem_filter.1 hz).2 _ _
  have few : (otherEncodings F i).card ≤ (H.upTo (width i)).card := Finset.card_image_le.trans (Finset.card_filter_le _ _)
  simp only [same, Function.update_self]
  exact (pr_randomString_mem_le _ _).trans (div_le_div_of_nonneg_right (Nat.cast_le.2 few) (by positivity))

/-- **Fresh encodings rarely coincide** with each other or with the old ones. -/
theorem pr_not_proper_le {F₀ : Table H.Query} (proper : F₀.Proper) (U : Finset H.Query) :
    ((redraw U F₀).pr fun F => ¬F.Proper) ≤ crowding U :=
  calc _ ≤ (redraw U F₀).pr fun F => ∃ i ∈ U.filter IsEncoding, F i ∈ otherEncodings F i :=
        Law.pr_mono_support _ fun _ => exists_mem_otherEncodings proper
    _ ≤ ∑ i ∈ U.filter IsEncoding, (redraw U F₀).pr fun F => F i ∈ otherEncodings F i := Law.pr_exists_mem_le _ _ _
    _ ≤ crowding U := Finset.sum_le_sum fun _ mem => pr_mem_otherEncodings_le F₀ (Finset.mem_filter.1 mem).1

/-- There is room for distinct encodings. -/
theorem exists_proper (H : Hashing) : ∃ F : Table H.Query, F.Proper := by
  have room (b : ℕ) (le : (H.upTo b).card ≤ 2 ^ b) : ∃ f : H.Position → Fin b → Bool, Set.InjOn f (H.upTo b) :=
    ((H.upTo b).finite_toSet.exists_injOn_of_encard_le (t := .univ) (by simpa using ENat.natCast_le_natCast.2 le)).imp
      fun _ => And.right
  choose! f inj using room
  let F : Table H.Query := fun | .encode z => List.ofFn (f (H.length z) z) | .vote w => blank (Query.vote w)
  have valid : F.Valid := fun | .encode z => List.length_ofFn | .vote w => valid_blank _
  refine ⟨F, valid, ?_⟩
  rintro _ _ ⟨z, rfl⟩ ⟨z', rfl⟩ eq
  have length : H.length z' = H.length z := (valid (.encode z')).symm.trans (eq ▸ valid (.encode z))
  have few := (Nat.le_mul_of_pos_left _ two_pos).trans ((Nat.le_self_pow (by decide) _).trans (H.sparse z))
  simp only [F] at eq
  rw [length] at eq
  exact congrArg _ (inj _ few (H.mem_upTo.2 le_rfl) (H.mem_upTo.2 length.le) (List.ofFn_injective eq))

end OneWayActions.Hashing
