import FeistelBeyondBirthday.Contracting.Collisions
import Shared.LinearAlgebra.Binomial

/-! # Under a good key, collisions cannot come in bulk (Section 3.3; Lemma 9.5, Steps 2 to 4)

List a set of plaintexts in the reverse order of peeling, and call a member *late* if it collides with an earlier one near the end of the
network. Each late member has had a coincidence of its own since it was last alone. If there are few late members and everybody
collides, then each of the others has met one of these few, and the equations that say so are nearly all independent. -/

noncomputable section
namespace FeistelBeyondBirthday.Contracting
open Equiv Finset Function Real

variable {G : Type} [AddCommGroup G] [DecidableEq G] {n r ℓ D s : ℕ} {key : Fin r → Table G n} {T : Finset (Block G n)}
  {position last : Block G n → ℕ}

/-- In round `j`, the plaintext `x` reads the same entry as an earlier member of `T`. -/
def Old (key : Fin r → Table G n) (T : Finset (Block G n)) (position : Block G n → ℕ) (x : Block G n) (j : ℕ) : Prop :=
  ∃ x' ∈ T, position x' < position x ∧ input key j x' = input key j x

/-- Every member of `T` is new for a run of `n` rounds among the first `ℓ`. -/
structure IsPeelingOrder (key : Fin r → Table G n) (ℓ : ℕ) (T : Finset (Block G n)) (position : Block G n → ℕ) : Prop where
  injective : Set.InjOn position T
  run : ∀ x ∈ T, ∃ h, h + n ≤ ℓ ∧ ∀ j ∈ Ico h (h + n), ¬Old key T position x j

theorem Peels.exists_order (peels : Peels ℓ D key) (hD : #T ≤ D) : ∃ position, IsPeelingOrder key ℓ T position := by
  induction T using Finset.strongInduction with | H T ih =>
  rcases T.eq_empty_or_nonempty with rfl | hT
  · exact ⟨0, by simp, by simp⟩
  obtain ⟨y, hy, h, hℓ, alone⟩ := peels T hT hD
  obtain ⟨position, injective, run⟩ := ih _ (erase_ssubset hy) (card_erase_le.trans hD)
  have le (x) (hx : x ∈ T) := le_sup (f := position) hx
  refine ⟨fun x => if x = y then T.sup position + 1 else position x, fun x hx x' hx' eq => ?_, fun x hx => ?_⟩
  · have := le x hx
    have := le x' hx'
    split_ifs at eq with h₁ h₂ h₂
    · rw [h₁, h₂]
    · omega
    · omega
    · exact injective (mem_erase.2 ⟨h₁, hx⟩) (mem_erase.2 ⟨h₂, hx'⟩) eq
  rcases eq_or_ne x y with rfl | ne
  · exact ⟨h, hℓ, fun j hj ⟨x', hx', lt, eq⟩ => alone j hj x' hx' (by rintro rfl; exact lt_irrefl _ lt) eq⟩
  obtain ⟨h, hℓ, new⟩ := run x (mem_erase.2 ⟨ne, hx⟩)
  refine ⟨h, hℓ, fun j hj ⟨x', hx', lt, eq⟩ => ?_⟩
  have := le x hx
  simp only [ite_eq_right ne] at lt
  split_ifs at lt with h₁
  · omega
  · exact new j hj ⟨x', mem_erase.2 ⟨h₁, hx'⟩, lt, eq⟩

open Classical in
/-- The members of `T` that are old in round `ℓ - n` or later. -/
def late (key : Fin r → Table G n) (ℓ : ℕ) (T : Finset (Block G n)) (position : Block G n → ℕ) : Finset (Block G n) :=
  {x ∈ T | ∃ j, ℓ ≤ j + n ∧ j < r ∧ Old key T position x j}

omit [DecidableEq G] in
theorem mem_late {x : Block G n} : x ∈ late key ℓ T position ↔ x ∈ T ∧ ∃ j, ℓ ≤ j + n ∧ j < r ∧ Old key T position x j := by
  simp [late]

omit [DecidableEq G] in
/-- Of two plaintexts that collide near the end, the later one is late. -/
theorem IsPeelingOrder.late_of_collide (order : IsPeelingOrder key ℓ T position) {x x' : Block G n} {j : ℕ}
    (hx : x ∈ T) (early : x ∉ late key ℓ T position) (hx' : x' ∈ T) (ne : x' ≠ x) (lo : ℓ ≤ j + n) (hi : j < r)
    (collide : input key j x' = input key j x) : x' ∈ late key ℓ T position := by
  rcases lt_or_gt_of_ne (order.injective.ne hx' hx ne) with lt | lt
  · exact (early (mem_late.2 ⟨hx, j, lo, hi, x', hx', lt, collide⟩)).elim
  · exact mem_late.2 ⟨hx', j, lo, hi, x, hx, lt, collide.symm⟩

/-- Step 3: many late plaintexts make as many separate coincidences. -/
theorem IsPeelingOrder.costs_of_many (order : IsPeelingOrder key ℓ T position) (hD : #T ≤ D) (many : s ≤ #(late key ℓ T position)) :
    ∃ C ∈ powersetCard s (candidates T fun _ => Ico n r), Costs key 0 D C (n * s) := by
  classical
  obtain ⟨S, hS, rfl⟩ := exists_subset_card_eq many
  have coincidence (x) (hx : x ∈ S) :
      ∃ h ∈ Ico n r, (∀ j ∈ tablesUsed n 0 h, ¬Old key T position x j) ∧ Old key T position x h := by
    obtain ⟨hx, j, lo, hi, old⟩ := mem_late.1 (hS hx)
    obtain ⟨start, hℓ, new⟩ := order.run x hx
    have ex : ∃ j, start ≤ j ∧ Old key T position x j := ⟨j, by omega, old⟩
    obtain ⟨after, first⟩ := Nat.find_spec ex
    have := Nat.find_min' ex (m := j) ⟨by omega, old⟩
    have : start + n ≤ Nat.find ex := not_lt.1 fun lt => new _ (mem_Ico.2 ⟨after, lt⟩) first
    refine ⟨Nat.find ex, mem_Ico.2 (by omega), fun j hj old => ?_, first⟩
    rw [mem_tablesUsed] at hj
    exact Nat.find_min ex (m := j) (by omega) ⟨by omega, old⟩
  choose! round range new partner mem earlier collide using coincidence
  have card : #(S.image fun x => Collision.mk x (partner x) (round x)) = #S := card_image_of_injective _ fun _ _ => congrArg Collision.x
  have inT (x) (hx : x ∈ S) : x ∈ T := (mem_late.1 (hS hx)).1
  refine ⟨_, mem_powersetCard.2 ⟨image_subset_iff.2 fun x hx => mem_candidates.2 ⟨inT x hx, mem x hx, range x hx⟩, card⟩, ?_⟩
  rw [← card]
  refine costs_of_separate (i' := 0) hD
    (forall_mem_image.2 fun x hx => ⟨inT x hx, mem x hx, mt (congrArg position) (earlier x hx).ne, collide x hx⟩)
    (forall_mem_image.2 fun x hx => by simpa [Outside, and_comm] using range x hx) (position ·.x)
    (forall_mem_image.2 fun x hx => forall_mem_image.2 fun x' hx' ne le j hj _ => ?_)
  have lt : position x' < position x := le.lt_of_ne fun eq => ne (by rw [order.injective (inT x' hx') (inT x hx) eq])
  exact ⟨fun eq => new x hx j hj ⟨x', inT x' hx', lt, eq⟩, fun eq => new x hx j hj ⟨_, mem x' hx', (earlier x' hx').trans lt, eq⟩⟩

/-- Every member `x` of `T` collides with another in round `last x`. -/
def AllCollide (key : Fin r → Table G n) (T : Finset (Block G n)) (last : Block G n → ℕ) : Prop :=
  ∀ x ∈ T, ∃ x' ∈ T, x' ≠ x ∧ input key (last x) x' = input key (last x) x

/-- Step 2: if everybody collides, then many are late, because a late plaintext is the partner of at most one other in each round. -/
theorem IsPeelingOrder.card_le_late (order : IsPeelingOrder key ℓ T position) (hr : ℓ + n < r)
    (range : ∀ x, ℓ ≤ last x ∧ last x ≤ ℓ + n) (all : AllCollide key T last) : #T ≤ (n + 2) * #(late key ℓ T position) := by
  set S := late key ℓ T position
  choose! partner mem ne collide using all
  have others : #(T \ S) ≤ #(Icc ℓ (ℓ + n) ×ˢ S) := by
    refine card_le_card_of_injOn (fun x => (last x, partner x)) (fun x hx => ?_) fun x hx x' hx' eq => ?_
    all_goals obtain ⟨hx, early⟩ := mem_sdiff.1 hx
    all_goals have := range x
    · exact mem_product.2 ⟨mem_Icc.2 this, order.late_of_collide hx early (mem x hx) (ne x hx) (by omega) (by omega) (collide x hx)⟩
    · obtain ⟨hx', early'⟩ := mem_sdiff.1 hx'
      obtain ⟨round, same⟩ := Prod.mk.inj eq
      refine by_contra fun ne => early' (order.late_of_collide (j := last x) hx early hx' (Ne.symm ne) (by omega) (by omega) ?_)
      rw [← collide x hx, round, same, collide x' hx']
  rw [card_product, Nat.card_Icc, show ℓ + n + 1 - ℓ = n + 1 by omega] at others
  have := le_card_sdiff S T
  rw [Nat.succ_mul]
  omega

variable [Fintype G]

/-- Step 4: if few plaintexts are late, the collisions of the others have nearly full rank, because every vertex on a cycle is an entry
that a late plaintext reads. -/
theorem IsPeelingOrder.costs_of_few (order : IsPeelingOrder key ℓ T position) (hD : #T ≤ D) (hℓ : n ≤ ℓ) (hr : ℓ + n < r)
    (range : ∀ x, ℓ ≤ last x ∧ last x ≤ ℓ + n) (all : AllCollide key T last) (few : #(late key ℓ T position) ≤ s) :
    ∃ C ∈ powersetCard (#T - s) (candidates T fun x => {last x}), Costs key 0 D C (n * (#T - 2 * s)) := by
  set S := late key ℓ T position
  obtain ⟨A, hA, size⟩ := exists_subset_card_eq (s := T \ S) (n := #T - s) (le_trans (by omega) (le_card_sdiff S T))
  replace hA (x) (hx : x ∈ A) := mem_sdiff.1 (hA hx)
  choose! partner mem ne collide using fun x hx => all x (hA x hx).1
  let C := A.image fun x => Collision.mk x (partner x) (last x)
  have card : #C = #T - s := (card_image_of_injective _ fun _ _ => congrArg Collision.x).trans size
  have occurs : ∀ c ∈ C, c.Occurs (inputFrom key 0) T := forall_mem_image.2 fun x hx => ⟨(hA x hx).1, mem x hx, ne x hx, collide x hx⟩
  have outside : ∀ c ∈ C, Outside n r 0 0 c.round := forall_mem_image.2 fun x _ => by have := range x; simp only [Outside]; omega
  refine ⟨C, mem_powersetCard.2 ⟨image_subset_iff.2 fun x hx => mem_candidates.2 ⟨(hA x hx).1, mem x hx, by simp⟩, card⟩,
    ⟨T, hD, occurs⟩, ?_⟩
  have edge (e) (he : e ∈ system r 0 C) : ∃ x ∈ A, e.1 = ⟨x, partner x, last x⟩ ∧ ℓ ≤ e.2 + n ∧ e.2 < ℓ + n := by
    obtain ⟨hc, hj⟩ := mem_system.1 he
    obtain ⟨x, hx, eq⟩ := mem_image.1 hc
    have := range x
    simp only [← eq, mem_tablesUsed] at hj
    exact ⟨x, hx, eq.symm, by omega⟩
  have distinct (e) (he : e ∈ system r 0 C) (e') (he' : e' ∈ system r 0 C) (same : e'.2 = e.2)
      (eq : input key e'.2 e'.1.x = input key e.2 e.1.x) : e' = e := by
    obtain ⟨x, hx, hc, lo, -⟩ := edge e he
    obtain ⟨x', hx', hc', -⟩ := edge e' he'
    rw [same, hc, hc'] at eq
    obtain rfl : x' = x := by_contra fun ne => (hA x' hx').2 (order.late_of_collide (hA x hx).1 (hA x hx).2 (hA x' hx').1 ne lo e.2.2 eq)
    exact Prod.ext (hc'.trans hc.symm) same
  let cyclic := {e ∈ system r 0 C | ∃ y ∈ S, input key e.2 y = input key e.2 e.1.x}
  have small : #cyclic ≤ 2 * n * s :=
    calc #cyclic ≤ #((Ico (ℓ - n) (ℓ + n) ×ˢ S).image fun p => (p.1, input key p.1 p.2)) := by
          refine card_le_card_of_injOn (fun e => (e.2.val, input key e.2 e.1.x)) (fun e he => ?_) fun e he e' he' eq => ?_
          · obtain ⟨he, y, hy, eq⟩ := mem_filter.1 he
            obtain ⟨_, -, -, lo, hi⟩ := edge e he
            exact mem_image.2 ⟨(e.2, y), mem_product.2 ⟨mem_Ico.2 (by omega), hy⟩, by rw [eq]⟩
          · exact distinct e' (mem_filter.1 he').1 e (mem_filter.1 he).1 (Fin.ext (Prod.ext_iff.1 eq).1) (Prod.ext_iff.1 eq).2
      _ ≤ 2 * n * s := card_image_le.trans (by rw [card_product, Nat.card_Ico]; exact Nat.mul_le_mul (by omega) few)
  refine (Equations.hasRank_of_distinct_sources (Q := equations G n r 0) cyclic
    (fun e he => (occurs _ (mem_system.1 he).1).no_loop (outside _ (mem_system.1 he).1) (mem_system.1 he).2) distinct
    fun e he e' he' (same : e'.2 = e.2) (eq : input key e'.2 e'.1.partner = _) => ?_).mono subset_rfl ?_
  · obtain ⟨x, hx, hc, -⟩ := edge e' he'
    have := range x
    rw [same, hc] at eq
    exact mem_filter.2 ⟨he, _, order.late_of_collide (hA x hx).1 (hA x hx).2 (mem x hx) (ne x hx) (by omega) (by omega) (collide x hx), eq⟩
  · rw [card_system outside, card, two_mul, Nat.sub_add_eq, Nat.mul_sub n (#T - s)]
    rw [mul_assoc] at small
    omega

variable {tables : Fin r → Law (Table G n)}

/-- The union bound over sets of `k` collisions in `T`, when each plaintext has `m` rounds to choose from. -/
theorem pr_exists_costs_le (indep : ∀ j, (tables j).KWiseUniform D) (R : Block G n → Finset ℕ) (m k ρ : ℕ)
    (hR : ∀ x, R x ⊆ Ico n r) (hm : ∀ x, #(R x) ≤ m) :
    ((Law.pi tables).pr fun key => ∃ C ∈ powersetCard k (candidates T R), Costs key 0 D C ρ) ≤
      exp #T * (#T * m) ^ k / (Fintype.card G : ℝ) ^ ρ := by
  refine pr_costs_le (i' := 0) indep _ (fun _ _ _ => rfl) (fun _ C hC c hc => ?_) fun _ => ?_
  · simpa [Outside, and_comm] using hR _ (mem_candidates.1 ((mem_powersetCard.1 hC).1 hc)).2.2
  calc (#(powersetCard k (candidates T R)) : ℝ) ≤ (#T * #T * m).choose k := by
        rw [card_powersetCard]; exact Nat.cast_le.2 (Nat.choose_le_choose k (card_candidates_le T hm))
    _ ≤ #T ^ k / k.factorial * (#T * m) ^ k := (Nat.choose_le_pow_div k _).trans_eq (by push_cast; ring)
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_div_factorial_le_exp _ (by positivity) k) (by positivity)

/-- **Under a good key, it is very unlikely that everybody collides.** It takes a separate coincidence for one plaintext in `n + 2`,
which is one in three for a balanced network. -/
theorem pr_allCollide_le_pow (indep : ∀ j, (tables j).KWiseUniform D) (hD : #T ≤ D) (hr : ℓ + n < r)
    (range : ∀ x, ℓ ≤ last x ∧ last x ≤ ℓ + n) :
    ((Law.pi tables).pr fun key => Peels ℓ D key ∧ AllCollide key T last) ≤
      exp #T * (#T * r / (Fintype.card G : ℝ) ^ n) ^ ⌈(#T / (n + 2) : ℝ)⌉₊ := by
  rw [div_pow, ← pow_mul, ← mul_div_assoc]
  refine le_trans (Law.pr_mono _ fun key ⟨peels, all⟩ => ?_)
    (pr_exists_costs_le indep (fun _ => Ico n r) r _ _ (fun _ => subset_rfl) (by simp))
  obtain ⟨position, order⟩ := peels.exists_order hD
  exact order.costs_of_many hD (Nat.ceil_le.2 ((div_le_iff₀' (by positivity)).2 (mod_cast order.card_le_late hr range all)))

/-- A sharper bound for many words. The two terms are (9.1) and (9.2), for more than `s` late plaintexts and for at most `s`. -/
theorem pr_allCollide_le (indep : ∀ j, (tables j).KWiseUniform D) (hD : #T ≤ D) (hℓ : n ≤ ℓ)
    (hr : ℓ + n < r) (range : ∀ x, ℓ ≤ last x ∧ last x ≤ ℓ + n) (s : ℕ) :
    ((Law.pi tables).pr fun key => Peels ℓ D key ∧ AllCollide key T last) ≤
      exp #T * ((#T * r / (Fintype.card G : ℝ) ^ n) ^ (s + 1) + #T ^ (#T - s) / ((Fintype.card G : ℝ) ^ n) ^ (#T - 2 * s)) := by
  have many := pr_exists_costs_le (T := T) indep (fun _ => Ico n r) r (s + 1) (n * (s + 1)) (fun _ => subset_rfl) (by simp)
  have few := pr_exists_costs_le (T := T) indep (fun x => {last x}) 1 (#T - s) (n * (#T - 2 * s))
    (fun x => by have := range x; simp; omega) (by simp)
  refine (Law.pr_le_add _ ?_).trans
    ((add_le_add many few).trans_eq (by simp only [pow_mul, div_pow, Nat.cast_one, mul_one]; ring))
  rintro key ⟨peels, all⟩
  obtain ⟨position, order⟩ := peels.exists_order hD
  exact (lt_or_ge s #(late key ℓ T position)).imp (order.costs_of_many hD) (order.costs_of_few hD hℓ hr range all)

end FeistelBeyondBirthday.Contracting
