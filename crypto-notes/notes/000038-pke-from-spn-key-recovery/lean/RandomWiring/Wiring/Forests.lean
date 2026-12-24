import RandomWiring.Wiring.Searches

/-!
# A search rarely runs into itself

A small search reaches distinct columns. A larger one, which may cover a small fraction of all columns, does not, but
each of its addresses is still likely to be isolated. This is the counterpart of Lemma 12.5. The last result says that
such a search is very unlikely to use up much of a given set of free ports.
-/

namespace RandomWiring.Exploration.Seed
open Finset Address

variable {a h : ℕ} {B : Seed a h} {S : Finset (Address a h)} {W W₀ : Wiring a h} {α : Address a h}

/-- As long as a search is a forest, it continues at a free port. -/
theorem IsForest.departure_free (forest : B.IsForest S W) (search : B.IsSearch S) (next : B.IsSearch (insert α S))
    (new : α ∉ S) : α.departure W ∉ B.ports ∪ known W S := by
  cases α with
  | step α s => exact search.departure_free (forest α next.parent_of_insert) new
  | root x =>
    obtain ⟨initial, free⟩ : x.1 ∈ B.columns ∧ x ∉ B.ports := next.starts _ (mem_insert_self _ _)
    rw [mem_union, mem_known, departure]
    rintro (mem | ⟨β, mem, rfl | rfl⟩)
    · exact free mem
    · cases β with
      | root x => exact new mem
      | step β s => exact (forest β (search.parent β s mem)).1 initial
    · exact (forest β mem).1 initial

theorem IsForest.add (forest : B.IsForest S W) (new : α.column W ∉ B.columns ∪ S.image (column W)) :
    B.IsForest (insert α S) W := by
  have differs (β) (mem : β ∈ S) : β.column W ≠ α.column W := fun same =>
    new (mem_union_right _ (mem_image.2 ⟨β, mem, same⟩))
  intro β mem
  obtain rfl | old := mem_insert.1 mem
  · exact ⟨fun initial => new (mem_union_left _ initial), fun γ mem same =>
      (mem_insert.1 mem).resolve_right fun mem => differs γ mem same⟩
  · refine ⟨(forest β old).1, fun γ mem' same => (forest β old).2 γ ((mem_insert.1 mem').resolve_left ?_) same⟩
    rintro rfl
    exact differs β old same.symm

/-- A search of much fewer than `√m` addresses is likely to be a forest. -/
theorem pr_not_forest (closed : MateClosed W₀ B.ports) (search : B.IsSearch S) :
    ((given B.ports W₀).pr fun W => ¬B.IsForest S W) ≤ (4 * a * (#B.columns + #S) ^ 2 : ℕ) / (h * a : ℕ) := by
  refine search.induction ?_ fun S α search next new ih => ?_
  · rw [Law.pr_eq_zero _ fun W => by simp [IsForest]]
    positivity
  have one_more (W₁ : Wiring a h) (agree : Agree B.ports W₀ W₁) (forest : B.IsForest S W₁) :
      ((given (B.ports ∪ known W₁ S) W₁).pr fun W => ¬B.IsForest (insert α S) W) ≤
        2 * ((#B.columns + #S) * (a + a) : ℕ) / (h * a : ℕ) := by
    let occupied : Finset (Socket a h) := (B.columns ∪ S.image (column W₁)) ×ˢ univ
    have few : #occupied ≤ (#B.columns + #S) * (a + a) := (card_product _ _).trans_le
      (Nat.mul_le_mul ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) (by simp))
    have revealed : B.ports ∪ known W₁ S ⊆ occupied := fun x mem => mem_product.2 ⟨search.column_mem mem, mem_univ _⟩
    refine le_trans (Law.pr_mono_support _ fun W mem fails => ?_) (pr_mate_mem_le
      (closed.reveal agree (mateClosed_known W₁ S)) (forest.departure_free search next new) occupied few
      (.inl ((card_le_card revealed).trans few)))
    have same := search.sameOn (agree_of_mem_given mem)
    have forest' : B.IsForest S W := fun β mem => (forest β mem).of_sameOn same subset_rfl mem
    rw [← next.next_departure_eq same]
    refine mem_product.2 ⟨not_not.1 fun new => fails (forest'.add ?_), mem_univ _⟩
    rwa [image_congr (g := column W₁) fun β mem => same.column_eq mem]
  refine (search.pr_le (B.IsForest S) (by positivity) one_more).trans ((add_le_add le_rfl ih).trans ?_)
  rw [← add_div, card_insert_of_notMem new, ← add_assoc]
  gcongr ?_ / _
  generalize #B.columns + #S = n
  norm_cast
  linarith [Nat.zero_le (a * n), Nat.zero_le a]

/-- A short address is likely to be isolated among much fewer than `m` short addresses. -/
theorem pr_not_isolated (closed : MateClosed W₀ B.ports) {n : ℕ} (short : insert α S ⊆ B.ball n) :
    ((given B.ports W₀).pr fun W => ¬B.Isolated S W α) ≤
      (#(insert α S) * (4 * a * (#B.columns + 2 * (n + 1)) ^ 2) : ℕ) / (h * a : ℕ) := by
  -- The walks to two addresses form a small search.
  have two_walks (β) (mem : β ∈ insert α S) : ((given B.ports W₀).pr fun W => ¬B.Isolated {β} W α) ≤
      (4 * a * (#B.columns + 2 * (n + 1)) ^ 2 : ℕ) / (h * a : ℕ) := by
    obtain ⟨starts, length⟩ := mem_ball.1 (short (mem_insert_self α S))
    obtain ⟨starts', length'⟩ := mem_ball.1 (short mem)
    obtain ⟨T, search, mem, few⟩ := starts.exists_search
    obtain ⟨T', search', mem', few'⟩ := starts'.exists_search
    have size : #(T ∪ T') ≤ 2 * (n + 1) := (card_union_le T T').trans (by omega)
    refine le_trans (Law.pr_mono _ fun W => mt fun forest => ?_)
      ((pr_not_forest closed (search.union search')).trans (by gcongr))
    exact (forest α (mem_union_left _ mem)).mono (singleton_subset_iff.2 (mem_union_right _ mem'))
  rw [Nat.cast_mul #(insert α S), mul_div_assoc]
  refine le_trans (Law.pr_mono _ fun W fails => ?_) (Law.pr_exists_mem_le_card_mul _ _ two_walks)
  by_contra none
  have all (β) (mem : β ∈ insert α S) : B.Isolated {β} W α := not_not.1 fun fails => none ⟨β, mem, fails⟩
  exact fails ⟨(all α (mem_insert_self α S)).1, fun β mem => (all β (mem_insert_of_mem mem)).2 β (mem_singleton_self β)⟩

variable {K O : Finset (Socket a h)}

/-- One more address multiplies the mean of `exp (number of revealed ports in O)` by at most `exp (4 |O| / m)`, because
it reveals such a port with probability at most `2 |O| / m`. -/
theorem ex_exp_used_insert (closed : MateClosed W K) (search : B.IsSearch S) (next : B.IsSearch (insert α S))
    (free : ∀ x ∈ O, x ∉ K) (avoids : α.departure W ∉ O) (few : 2 * (#K + #S * 2) ≤ h * a) :
    ((given (K ∪ known W S) W).ex fun W' => Real.exp #(O ∩ known W' (insert α S))) ≤
      Real.exp #(O ∩ known W S) * Real.exp (4 * #O / (h * a : ℕ)) := by
  have closed' := closed.reveal (Set.eqOn_refl _ _) (mateClosed_known W S)
  let hit (W' : Wiring a h) : Prop := W'.mate (α.departure W) ∈ O \ known W S
  have unlikely : (given (K ∪ known W S) W).pr hit ≤ 2 * #O / (h * a : ℕ) := by
    by_cases revealed : α.departure W ∈ K ∪ known W S
    · rw [Law.pr_eq_zero_iff.2 fun W' mem (hits : hit W') => ?_]
      · positivity
      have := closed'.congr (mem_support_given.1 mem).symm revealed
      exact (mem_union.1 this).elim (free _ (mem_sdiff.1 hits).1) (mem_sdiff.1 hits).2
    · have := (card_union_le K _).trans (Nat.add_le_add_left (card_known_le W S) _)
      exact pr_mate_mem_le closed' revealed _ (card_le_card sdiff_subset) (.inr (by omega))
  have factor (W' : Wiring a h) (agree : Agree (known W S) W W') :
      Real.exp #(O ∩ known W' (insert α S)) ≤ Real.exp #(O ∩ known W S) * if hit W' then 3 else 1 := by
    have new_ports (x) (mem : x ∈ O ∩ known W' (insert α S)) :
        x = W'.mate (α.departure W) ∧ hit W' ∨ x ∈ O ∩ known W S := by
      rw [known_insert, search.known_eq agree, arrival, next.next_departure_eq (search.sameOn agree)] at mem
      simp only [hit, mem_inter, mem_union, mem_insert, mem_singleton, mem_sdiff] at mem ⊢
      obtain ⟨inO, (rfl | rfl) | old⟩ := mem <;> tauto
    split_ifs with hits
    · have one_more : (#(O ∩ known W' (insert α S)) : ℝ) ≤ #(O ∩ known W S) + 1 := by
        exact_mod_cast (card_le_card fun x mem => mem_insert.2 ((new_ports x mem).imp_left And.left)).trans
          (card_insert_le _ _)
      grw [one_more, Real.exp_add, Real.exp_one_lt_three]
    · rw [mul_one]
      exact Real.exp_le_exp.2 (Nat.cast_le.2 (card_le_card fun x mem =>
        (new_ports x mem).resolve_left fun both => hits both.2))
  refine (Law.ex_mono_support _ fun W' mem => factor W' (agree_of_mem_given mem)).trans ?_
  rw [Law.ex_const_mul, Law.ex_ite]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (Real.add_one_le_exp _)) (Real.exp_pos _).le
  rw [mul_div_assoc] at unlikely ⊢
  linarith

/-- The exponential moment of the number of ports in `O` that a search uses, if it can only arrive at them. -/
theorem ex_exp_used (closed : MateClosed W₀ K) (search : B.IsSearch S) (free : ∀ x ∈ O, x ∉ K)
    (avoids : ∀ W, Agree K W₀ W → ∀ α ∈ S, α.departure W ∉ O) (few : 2 * (#K + #S * 2) ≤ h * a) :
    ((given K W₀).ex fun W => Real.exp #(O ∩ known W S)) ≤ Real.exp (4 * #O / (h * a : ℕ)) ^ #S := by
  revert avoids few
  refine search.induction (by simp [known]) fun S α search next new ih avoids few => ?_
  rw [card_insert_of_notMem new] at few ⊢
  rw [ex_reveal (known · S) fun _ _ => search.known_eq, pow_succ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (ih (fun W agree β mem => avoids W agree β (mem_insert_of_mem mem)) (by omega)) (Real.exp_pos _).le)
  rw [← Law.ex_mul_const]
  refine Law.ex_mono_support _ fun W mem => ?_
  rw [mem_support_given] at mem
  exact ex_exp_used_insert (closed.congr mem.symm) search next free (avoids W mem α (mem_insert_self α S)) (by omega)

end RandomWiring.Exploration.Seed
