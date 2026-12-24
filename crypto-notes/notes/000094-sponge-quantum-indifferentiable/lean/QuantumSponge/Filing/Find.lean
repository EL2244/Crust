import QuantumSponge.Filing.Map
import QuantumSponge.Search

/-! # The search finds the right path (Lemma 9.5)

The simulator searches compressed registers. Each of them shows a wrong inner part, or hides the right one, with an amplitude
of about 2^(-c/2). -/

noncomputable section
namespace QuantumSponge
open Matrix Finset Shared.Quantum Iteration

open Classical in
/-- The three ways in which a search goes wrong, at one basis state. The path `p` shows the sought value if `A p`, it is the right
one with the amplitude `g p`, and no path is right with the amplitude `g₀`. -/
theorem wrong_search_le {P : Type} (T : Finset P) (A : P → Prop) (found : Option P) (g : P → ℂ) (g₀ : ℂ)
    (sound : ∀ p, found = some p → A p) (complete : ∀ p, A p → (∀ p', A p' → p' = p) → found = some p) (inside : ∀ p, A p → p ∈ T) :
    ‖(if found = none then 0 else g₀) + ∑ p ∈ T, if found = some p then 0 else g p‖ ^ 2 ≤
      9 * (∑ p' ∈ T, if A p' then ‖g₀‖ ^ 2 else 0) + ∑ p ∈ T,
        (9 / 4 * #T * (if A p then 0 else ‖g p‖ ^ 2) + 9 / 2 * ∑ p' ∈ T, if p' ≠ p ∧ A p' then ‖g p‖ ^ 2 else 0) := by
  have pos (E : Prop) [Decidable E] (a : ℂ) : 0 ≤ if E then ‖a‖ ^ 2 else 0 := by split_ifs <;> positivity
  -- A path is found where there is none.
  have phantom : ‖if found = none then 0 else g₀‖ ^ 2 ≤ ∑ p' ∈ T, if A p' then ‖g₀‖ ^ 2 else 0 := by
    cases found with
    | none => exact le_trans (by simp) (sum_nonneg fun p _ => pos (A p) g₀)
    | some p => exact le_trans (by simp [sound p rfl]) (single_le_sum (fun p _ => pos (A p) g₀) (inside p (sound p rfl)))
  -- The right path does not show the value.
  have hidden : (∑ p ∈ T, if A p then 0 else ‖g p‖) ^ 2 ≤ #T * ∑ p ∈ T, if A p then 0 else ‖g p‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq.trans_eq (congrArg _ (sum_congr rfl fun p _ => by split_ifs <;> simp))
  -- It does, but so does another.
  obtain ⟨B, hB⟩ : ∃ B, B = T.filter fun p => A p ∧ found ≠ some p := ⟨_, rfl⟩
  have rival : (∑ p ∈ B, ‖g p‖) ^ 2 ≤ 2 * ∑ p ∈ T, ∑ p' ∈ T, if p' ≠ p ∧ A p' then ‖g p‖ ^ 2 else 0 := by
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    rw [mul_sum, mul_sum]
    refine (sum_le_sum fun p hp => ?_).trans (sum_le_sum_of_subset_of_nonneg (hB ▸ filter_subset _ _) fun p _ _ =>
      mul_nonneg zero_le_two (sum_nonneg fun _ _ => pos _ _))
    obtain ⟨-, shows, missed⟩ := mem_filter.1 (hB ▸ hp)
    obtain ⟨p', shows', ne⟩ : ∃ p', A p' ∧ p' ≠ p := by simpa using mt (complete p shows) missed
    have one : 0 < #(T.filter fun p' => p' ≠ p ∧ A p') := card_pos.2 ⟨p', mem_filter.2 ⟨inside p' shows', ne, shows'⟩⟩
    have most : #B ≤ #(T.filter fun p' => p' ≠ p ∧ A p') + 1 := (card_le_card fun q hq => by
      rw [hB, mem_filter] at hq
      exact mem_insert.2 ((eq_or_ne q p).imp_right fun ne => mem_filter.2 ⟨hq.1, ne, hq.2.1⟩)).trans (card_insert_le p _)
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc]
    generalize #(T.filter fun p' => p' ≠ p ∧ A p') = rivals at one most ⊢
    exact mul_le_mul_of_nonneg_right (by norm_cast; omega) (sq_nonneg _)
  have split : ‖∑ p ∈ T, if found = some p then 0 else g p‖ ≤ (∑ p ∈ T, if A p then 0 else ‖g p‖) + ∑ p ∈ B, ‖g p‖ := by
    rw [hB, sum_filter, ← sum_add_distrib]
    exact (norm_sum_le _ _).trans (sum_le_sum fun p _ => by by_cases h : A p <;> by_cases h' : found = some p <;> simp [h, h'])
  have total := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le (if found = none then 0 else g₀) _).trans (add_le_add le_rfl split)) 2
  have three (a b c : ℝ) : (a + (b + c)) ^ 2 ≤ 9 * a ^ 2 + 9 / 4 * b ^ 2 + 9 / 4 * c ^ 2 := by
    linarith [sq_nonneg (b - c), sq_nonneg (4 * a - b), sq_nonneg (4 * a - c)]
  replace total := total.trans (three _ _ _)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  linarith

namespace Setting
variable {Φ Z M Ω X G : Type} (S : Setting Φ Z M Ω X G) [DecidableEq M] [Fintype Ω] [DecidableEq Ω] [Fintype X] [DecidableEq X]
  [Nonempty X] [Fintype G] [DecidableEq G] [Inhabited G]

/-- The inner parts that a table gives to the paths. -/
def labels (σ : S.paths → Option X) (p : List M) : Option G := (S.extend none σ p).bind (S.label p)

/-- The part of `write o` in which the simulator's search gives the same result as a search of the table. -/
def writeFound (z : Ω ⊕ X) (o : List M) : Matrix S.Ideal S.Table ℂ :=
  pinch (fun k => S.search z (S.extend none k.2.1)) (fun x => S.search z (S.labels x.1)) (S.write o)

variable {S} {y : Ket S.Table} {T : List M → Prop} {p : List M} {v : G} {z : Ω ⊕ X}

theorem labels_eq_some {σ : S.paths → Option X} :
    S.labels σ p = some v ↔ ∃ (hp : p ∈ S.paths) (s : X), σ ⟨p, hp⟩ = some s ∧ ¬S.Terminal p ∧ S.inner s = v := by
  by_cases hp : p ∈ S.paths <;> simp [labels, Option.bind_eq_some_iff, extend, label, hp]

theorem prob_shows_le (tree : ∀ x, y x ≠ 0 → S.Has x.1 = T) (h : ∀ x, y x ≠ 0 → S.labels x.1 p ≠ some v) :
    outcomeProb (S.write [] *ᵥ y) (fun k => S.extend none k.2.1 p = some v) ≤ (Fintype.card G : ℝ)⁻¹ * normSq y := by
  by_cases hp : p ∈ S.paths
  · simp only [extend, dite_eq_left hp]
    refine prob_write_le tree ⟨p, hp⟩ (·.2 = some v) (by positivity) fun leaf ζ from_y =>
      S.prob_false_label_le (ne_nil_of_mem hp) leaf fun s hs => ?_
    obtain ⟨x, hx, e⟩ := from_y _ hs
    simpa only [labels, extend, dite_eq_left hp, e, Option.bind_some] using h x hx
  · exact le_trans (by simp [extend, hp]) (mul_nonneg (by positivity) (normSq_nonneg y))

theorem prob_hides_le (tree : ∀ x, y x ≠ 0 → S.Has x.1 = T) (h : ∀ x, y x ≠ 0 → S.labels x.1 p = some v) :
    outcomeProb (S.write [] *ᵥ y) (fun k => ¬S.extend none k.2.1 p = some v) ≤ 2 * (Fintype.card G : ℝ)⁻¹ * normSq y := by
  by_cases zero : y = 0
  · exact (outcomeProb_le_normSq _ _).trans (by simp [zero])
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 zero
  obtain ⟨hp, _, -, terminal, -⟩ := labels_eq_some.1 (h x₀ hx₀)
  simp only [extend, dite_eq_left hp]
  refine prob_write_le tree ⟨p, hp⟩ (¬·.2 = some v) (by positivity) fun leaf ζ from_y => ?_
  have holds (o) (ho : ζ o ≠ 0) : ∃ s, o = some s ∧ S.inner s = v := by
    obtain ⟨x, hx, rfl⟩ := from_y _ ho
    obtain ⟨_, s, e, -, hs⟩ := labels_eq_some.1 (h x hx)
    exact ⟨s, e, hs⟩
  exact S.prob_missing_label_le (ne_nil_of_mem hp) leaf (by_contra fun ne => by simpa using holds _ ne)
    (fun s hs => by simpa using holds _ hs) terminal

/-- No two paths of the table have the same inner part. -/
def Distinct (σ : S.paths → Option X) : Prop := ∀ v p p', S.labels σ p = some v → S.labels σ p' = some v → p' = p

theorem search_error_on_tree (late : ¬S.Initial z) (tree : ∀ x, y x ≠ 0 → S.Has x.1 = T) (distinct : ∀ x, y x ≠ 0 → Distinct x.1) :
    normSq ((S.write [] - S.writeFound z []) *ᵥ y) ≤ 9 * S.count T * (Fintype.card G : ℝ)⁻¹ * normSq y := by
  have sound {g p} (h : S.search z g = some p) : g p = some (S.sought z) := ((ite_eq_right late).mp (search_eq_some.1 h)).1
  have complete {g : List M → Option G} {p} (h : g p = some (S.sought z)) (only : ∀ p', g p' = some (S.sought z) → p' = p) :
      S.search z g = some p := search_eq_some.2 ((ite_eq_right late).mpr ⟨h, fun p' h => .inl (only p' h)⟩)
  -- Split the tables by the path that ought to be found.
  let part (r : Option (List M)) : Ket S.Table := mask (fun x => S.search z (S.labels x.1) = r) y
  have tree' (r x) (hx : part r x ≠ 0) := tree x (mask_ne_zero.1 hx).2
  obtain ⟨P, hP, size⟩ : ∃ P : Finset (List M), (∀ p, p ∈ P ↔ p ∈ S.paths ∧ T p) ∧ S.count T = #P := by
    classical exact ⟨S.paths.filter T, fun _ => mem_filter, rfl⟩
  have parts {R : Type} [AddCommMonoid R] (F : ℂ → R) (hF : F 0 = 0) (x) : F (y x) = F (part none x) + ∑ p ∈ P, F (part (some p) x) := by
    by_cases hx : y x = 0
    · simp [part, mask, Set.indicator, hx, hF]
    cases found : S.search z (S.labels x.1) with
    | none => simp [part, mask, found, hF]
    | some p =>
      obtain ⟨hp, s, e, -⟩ := labels_eq_some.1 (sound found)
      have : p ∈ P := (hP p).2 ⟨hp, tree x hx ▸ (has_coe (p := ⟨p, hp⟩)).2 (by simp [e])⟩
      simp [part, mask, Set.indicator, found, hF, apply_ite F, this]
  have error (r k) : ((S.write [] - S.writeFound z []) *ᵥ part r) k =
      if S.search z (S.extend none k.2.1) = r then 0 else (S.write [] *ᵥ part r) k := by
    rw [sub_mulVec, Pi.sub_apply, writeFound, pinch_mulVec]
    split_ifs with same
    · rw [mask_eq_self (ψ := part r) fun x hx => (mask_ne_zero.1 hx).1.trans same.symm, sub_self]
    · rw [mask_eq_zero (ψ := part r) fun x hx e => same (e.symm.trans (mask_ne_zero.1 hx).1), mulVec_zero, Pi.zero_apply, sub_zero]
  let A (p : List M) (k : S.Ideal) : Prop := S.extend none k.2.1 p = some (S.sought z)
  have inside {r k p} (h : (S.write [] *ᵥ part r) k ≠ 0) (shows : A p k) : p ∈ P := by
    obtain ⟨x, entry, hx⟩ := exists_ne_zero_of_mulVec_ne_zero h
    obtain ⟨hp, e⟩ := extend_eq_some.1 shows
    refine (hP p).2 ⟨hp, tree' r x hx ▸ (has_coe (p := ⟨p, hp⟩)).2 fun absent => ?_⟩
    cases e.symm.trans ((blank_write (o := []) absent fun _ => 1).empty k (by rwa [one_mul]))
  have bound : normSq ((S.write [] - S.writeFound z []) *ᵥ y) ≤ 9 * (∑ p' ∈ P, outcomeProb (S.write [] *ᵥ part none) (A p')) + ∑ p ∈ P,
      (9 / 4 * #P * outcomeProb (S.write [] *ᵥ part (some p)) (¬A p ·) +
        9 / 2 * ∑ p' ∈ P, outcomeProb (S.write [] *ᵥ part (some p)) (p' ≠ p ∧ A p' ·)) := by
    have whole : y = part none + ∑ p ∈ P, part (some p) := funext fun x => by
      rw [Pi.add_apply, Finset.sum_apply]; exact parts id rfl x
    rw [congrArg ((S.write [] - S.writeFound z []) *ᵥ ·) whole]
    simp only [outcomeProb, normSq, mul_sum (univ : Finset S.Ideal), sum_comm (s := P) (t := (univ : Finset S.Ideal)),
      ← sum_add_distrib (s := (univ : Finset S.Ideal)), mulVec_add, mulVec_sum, Pi.add_apply, Finset.sum_apply, error]
    refine sum_le_sum fun k _ => ?_
    by_cases all : ∀ p, A p k → p ∈ P
    · simp only [Classical.ite_not]
      convert! wrong_search_le P (A · k) (S.search z (S.extend none k.2.1)) (fun p => (S.write [] *ᵥ part (some p)) k)
        ((S.write [] *ᵥ part none) k) (fun _ => sound) (fun _ => complete) all
    · have zero (r) : (S.write [] *ᵥ part r) k = 0 := by_contra fun ne => all fun _ => inside ne
      simp [zero]
  have weights : normSq y = normSq (part none) + ∑ p ∈ P, normSq (part (some p)) := by
    simp only [normSq]
    rw [sum_comm, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => parts (‖·‖ ^ 2) (by simp) x
  have shows (r p) (ne : some p ≠ r) := prob_shows_le (p := p) (v := S.sought z) (tree' r) fun x hx h =>
    ne ((complete h fun p' => distinct x (mask_ne_zero.1 hx).2 _ p p' h).symm.trans (mask_ne_zero.1 hx).1)
  rw [weights, size, mul_add, mul_sum]
  refine bound.trans (add_le_add ?_ (sum_le_sum fun p _ => ?_))
  · have := sum_le_card_nsmul P (fun p' => outcomeProb (S.write [] *ᵥ part none) (A p')) _ fun p _ => shows none p (by simp)
    rw [nsmul_eq_mul] at this
    linarith
  · have hides : outcomeProb (S.write [] *ᵥ part (some p)) (¬A p ·) ≤ _ :=
      prob_hides_le (tree' (some p)) fun x hx => sound (mask_ne_zero.1 hx).1
    have rivals := sum_le_card_nsmul P (fun p' => outcomeProb (S.write [] *ᵥ part (some p)) (p' ≠ p ∧ A p' ·))
      ((Fintype.card G : ℝ)⁻¹ * normSq (part (some p))) fun p' _ => by
        by_cases e : p' = p
        · exact le_trans (by simp [e]) (mul_nonneg (by positivity) (normSq_nonneg _))
        · exact (outcomeProb_mono _ fun _ h => h.2).trans (shows (some p) p' (by simpa using e))
    rw [nsmul_eq_mul] at rivals
    linarith [mul_le_mul_of_nonneg_left hides (Nat.cast_nonneg (α := ℝ) #P)]

/-- **Lemma 9.5.** On a tree of at most `t` paths, the search goes wrong with an amplitude of at most 3√(t / 2^c). -/
theorem search_error {t : ℕ} (z : Ω ⊕ X) (h : ∀ x, y x ≠ 0 → S.Fits [] x ∧ Distinct x.1 ∧ S.count (S.Has x.1) ≤ t) :
    ‖(S.write [] - S.writeFound z []) *ᵥ y‖₂ ≤ 3 * √(t / Fintype.card G) * ‖y‖₂ := by
  by_cases initial : S.Initial z
  · have root (g) : S.search z g = some [] := search_eq_some.2 ((ite_eq_left initial).mpr rfl)
    rw [writeFound, pinch_eq_self fun _ _ _ => (root _).trans (root _).symm, sub_self, zero_mulVec, norm₂_zero]
    positivity
  refine norm_le_of_trees (o := []) (fun g x => if S.search z (S.extend none g) = S.search z (S.labels x.1) then 0 else 1)
    (fun k x => by simp only [writeFound, pinch, Matrix.sub_apply, of_apply]; split_ifs <;> simp) (fun x hx => (h x hx).1) (by positivity)
      fun T => ?_
  by_cases small : S.count T ≤ t
  · rw [norm_le_iff_normSq_le (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    have part (x) (hx : mask (S.Has ·.1 = T) y x ≠ 0) : S.Has x.1 = T ∧ y x ≠ 0 := mask_ne_zero.1 hx
    generalize mask (S.Has ·.1 = T) y = y' at part ⊢
    refine (search_error_on_tree (y := y') (T := T) initial (fun x hx => (part x hx).1) fun x hx => (h x (part x hx).2).2.1).trans
      (mul_le_mul_of_nonneg_right ?_ (normSq_nonneg _))
    rw [div_eq_mul_inv, ← mul_assoc]
    gcongr
    norm_num
  · rw [mask_eq_zero fun x hx (e : S.Has x.1 = T) => small (e ▸ (h x hx).2.2)]
    simp

theorem norm_writeFound_le {o : List M} (fits : ∀ x, y x ≠ 0 → S.Fits o x) : ‖S.writeFound z o *ᵥ y‖₂ ≤ ‖y‖₂ :=
  (norm_pinch_le zero_le_one fun _ => (norm_write_le fun x hx => fits x (mask_ne_zero.1 hx).2).trans_eq (one_mul _).symm).trans_eq
    (one_mul _)

end Setting

end QuantumSponge
