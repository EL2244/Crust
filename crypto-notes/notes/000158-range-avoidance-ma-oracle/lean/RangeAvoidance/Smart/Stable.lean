import RangeAvoidance.Definitions
import Shared.Probability.Uniform

/-!
# A smart algorithm can be pinned down

Suppose that an algorithm asks no borderline question about any function in a family. Pass to the functions for which
its first question has the answer yes, if there are any, then do the same for the second question, and so on. Now
change one of the remaining functions where Arthur rarely looks. A no stays a no, since we would have preferred a yes.
A witness for a yes is still accepted with probability above 1/3, and inside the promise that means yes (Lemma 12.2).

The paper finds a place where Arthur rarely looks by weighing the points. We colour the points, and count the colours
that he often looks at.
-/

noncomputable section

namespace RangeAvoidance.Smart

open Finset

variable {X Y Z Z' : Type} {n n' : ℕ} {𝒢 𝒢₀ 𝒢₁ : Set (X → Y)} {Out : (X → Y) → Z → Prop}

/-- However the points are coloured, for all but `n` colours a function of `𝒢₀` cannot be moved to the rest of `𝒢` by
changing it on that colour. -/
def Robust (n : ℕ) (𝒢 𝒢₀ : Set (X → Y)) : Prop :=
  ∀ G ∈ 𝒢₀, ∀ (C : Type) (colour : X → C), ∃ bad : Finset C, #bad ≤ n ∧
    ∀ c ∉ bad, ∀ G' ∈ 𝒢, (∀ x, colour x ≠ c → G' x = G x) → G' ∈ 𝒢₀

theorem Robust.refl : Robust n 𝒢 𝒢 := fun _ _ _ _ => ⟨∅, Nat.zero_le _, fun _ _ _ mem _ => mem⟩

theorem Robust.trans (h : Robust n 𝒢 𝒢₀) (h' : Robust n' 𝒢₀ 𝒢₁) (sub : 𝒢₁ ⊆ 𝒢₀) : Robust (n + n') 𝒢 𝒢₁ := by
  classical
  intro G mem C colour
  obtain ⟨bad, few, stays⟩ := h G (sub mem) C colour
  obtain ⟨bad', few', stays'⟩ := h' G mem C colour
  refine ⟨bad ∪ bad', (card_union_le _ _).trans (by omega), fun c hc G' mem' same => ?_⟩
  rw [mem_union, not_or] at hc
  exact stays' c hc.2 G' (stays c hc.1 G' mem' same) same

/-- `Out G z` says that a procedure is smart on `G` and has the result `z`. It is stable if every family on which it is smart
has a robust part on which the result is constant. -/
def Stable (n : ℕ) (Out : (X → Y) → Z → Prop) : Prop :=
  ∀ 𝒢 : Set (X → Y), 𝒢.Nonempty → (∀ G ∈ 𝒢, ∃ z, Out G z) →
    ∃ 𝒢₀ ⊆ 𝒢, 𝒢₀.Nonempty ∧ Robust n 𝒢 𝒢₀ ∧ ∃ z, ∀ G ∈ 𝒢₀, ∀ z', Out G z' → z' = z

/-- `V` is decided by looking at `q` points. -/
def Local (q : ℕ) (V : (X → Y) → Z) : Prop :=
  ∀ G, ∃ seen : List X, seen.length ≤ q ∧ ∀ G', (∀ x ∈ seen, G' x = G x) → V G' = V G

/-- The promise holds for the acceptance probabilities `accept`, and the answer is `b`. -/
def Answer {T : Type} (accept : T → ℝ) : Bool → Prop
  | true => ∃ τ, 2 / 3 ≤ accept τ
  | false => ∀ τ, accept τ ≤ 1 / 3

/-- Arthur looks at `q` points, so there are at most `3 q` colours that he sees a third of the time. A change on any other
colour lowers his probability of accepting by less than that. -/
theorem exists_rarely_seen {R C : Type} [Finite R] [Nonempty R] {q : ℕ} {V : R → (X → Y) → Bool} (hV : ∀ r, Local q (V r))
    (G : X → Y) (colour : X → C) : ∃ bad : Finset C, #bad ≤ 3 * q ∧ ∀ c ∉ bad, ∀ G', (∀ x, colour x ≠ c → G' x = G x) →
      (unif R).pr (V · G = true) < (unif R).pr (V · G' = true) + 1 / 3 := by
  classical
  have := Fintype.ofFinite R
  choose seen short decides using fun r => hV r G
  let colours (r : R) : Finset C := ((seen r).map colour).toFinset
  obtain ⟨bad, often⟩ : ∃ bad : Finset C, ∀ c, c ∈ bad ↔ 1 / 3 ≤ (unif R).pr (c ∈ colours ·) := by
    refine ⟨{c ∈ univ.biUnion colours | 1 / 3 ≤ (unif R).pr (c ∈ colours ·)}, fun c => ?_⟩
    rw [mem_filter, and_iff_right_iff_imp]
    intro le
    obtain ⟨r, hr⟩ := (unif R).exists_of_pr_pos (lt_of_lt_of_le (by norm_num) le)
    exact mem_biUnion.2 ⟨r, mem_univ _, hr⟩
  refine ⟨bad, ?_, fun c hc G' same => ?_⟩
  · have : (#bad * (1 / 3) : ℝ) ≤ q := calc
      _ = ∑ _c ∈ bad, (1 / 3 : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ bad, (unif R).pr (c ∈ colours ·) := sum_le_sum fun c => (often c).1
      _ = (unif R).ex fun r => (#{c ∈ bad | c ∈ colours r} : ℝ) := (Law.ex_card_filter _ _ _).symm
      _ ≤ q := Law.ex_le_const _ fun r => Nat.cast_le.2 <| (card_le_card fun c hc => (mem_filter.1 hc).2).trans <|
        (List.toFinset_card_le _).trans (by simpa using short r)
    exact_mod_cast (by linarith : (#bad : ℝ) ≤ 3 * q)
  · have := (unif R).pr_le_add (E := (V · G = true)) (F := (V · G' = true)) (G := (c ∈ colours ·)) fun r accepts =>
      or_iff_not_imp_right.2 fun unseen => (decides r G' fun x hx => same x fun eq =>
        unseen (List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, eq⟩))).trans accepts
    linarith [not_le.1 ((often c).not.1 hc)]

namespace Stable

theorem const (z : Z) : Stable n fun (_ : X → Y) z' => z' = z :=
  fun 𝒢 some _ => ⟨𝒢, subset_rfl, some, .refl, z, fun _ _ _ eq => eq⟩

theorem mono {Out' : (X → Y) → Z → Prop} (h : Stable n Out) (le : n ≤ n') (imp : ∀ G z, Out' G z → Out G z) :
    Stable n' Out' := fun 𝒢 some smart =>
  let ⟨𝒢₀, sub, some₀, robust, z, const⟩ := h 𝒢 some fun G mem => (smart G mem).imp (imp G)
  ⟨𝒢₀, sub, some₀, fun G mem C colour => (robust G mem C colour).imp fun _ h => ⟨h.1.trans le, h.2⟩,
    z, fun G mem z' out => const G mem z' (imp G z' out)⟩

/-- A probe rules out one colour. -/
theorem probe (x : X) : Stable 1 fun (G : X → Y) y => y = G x := fun 𝒢 ⟨G₀, mem₀⟩ _ =>
  ⟨{G | G ∈ 𝒢 ∧ G x = G₀ x}, fun _ h => h.1, ⟨G₀, mem₀, rfl⟩,
    fun _ mem _ colour => ⟨{colour x}, (card_singleton _).le, fun _ hc _ mem' same =>
      ⟨mem', (same x fun eq => hc (mem_singleton.2 eq.symm)).trans mem.2⟩⟩,
    G₀ x, fun _ mem _ eq => eq.trans mem.2⟩

/-- A question inside the promise rules out `3 q` colours. -/
theorem question {T R : Type} [Finite R] [Nonempty R] {q : ℕ} (V : T → R → (X → Y) → Bool) (hV : ∀ τ r, Local q (V τ r)) :
    Stable (3 * q) fun G => Answer fun τ => (unif R).pr (V τ · G = true) := by
  intro 𝒢 some smart
  by_cases yes : ∃ G ∈ 𝒢, Answer (fun τ => (unif R).pr (V τ · G = true)) true
  · refine ⟨{G | G ∈ 𝒢 ∧ Answer (fun τ => (unif R).pr (V τ · G = true)) true}, fun _ h => h.1, yes, ?_, true, ?_⟩
    · rintro G ⟨-, τ, accepted⟩ C colour
      obtain ⟨bad, few, close⟩ := exists_rarely_seen (hV τ) G colour
      refine ⟨bad, few, fun c hc G' mem same => ⟨mem, ?_⟩⟩
      obtain ⟨_ | _, answer⟩ := smart G' mem
      · have := answer τ
        have := close c hc G' same
        dsimp only at *
        linarith
      · exact answer
    · rintro G ⟨-, τ, accepted⟩ (_ | _) answer
      · exact absurd (accepted.trans (answer τ)) (by norm_num)
      · rfl
  · exact ⟨𝒢, subset_rfl, some, .refl, false, fun G mem b answer => Bool.eq_false_iff.2 fun eq => yes ⟨G, mem, eq ▸ answer⟩⟩

/-- One procedure after another. -/
theorem bind {Next : Z → (X → Y) → Z' → Prop} (h : Stable n Out) (next : ∀ G z, Out G z → Stable n' (Next z)) :
    Stable (n + n') fun G z' => ∃ z, Out G z ∧ Next z G z' := by
  intro 𝒢 some smart
  obtain ⟨𝒢₀, sub, ⟨G₀, mem₀⟩, robust, z, const⟩ := h 𝒢 some fun G mem => let ⟨_, z, out, _⟩ := smart G mem; ⟨z, out⟩
  have through (G) (mem : G ∈ 𝒢₀) : Out G z ∧ ∃ z', Next z G z' := by
    obtain ⟨z', z₁, out, next⟩ := smart G (sub mem)
    obtain rfl := const G mem z₁ out
    exact ⟨out, z', next⟩
  obtain ⟨𝒢₁, sub', some₁, robust', z', const'⟩ := next G₀ z (through G₀ mem₀).1 𝒢₀ ⟨G₀, mem₀⟩ fun G mem => (through G mem).2
  exact ⟨𝒢₁, sub'.trans sub, some₁, robust.trans robust' sub', z',
    fun G mem z'' ⟨z₁, out, next⟩ => const' G mem z'' (const G (sub' mem) z₁ out ▸ next)⟩

/-- Several procedures side by side. -/
theorem pi {I : Type} [Fintype I] {Out : I → (X → Y) → Z → Prop} (h : ∀ i, Stable n (Out i)) :
    Stable (Fintype.card I * n) fun G (z : I → Z) => ∀ i, Out i G (z i) := by
  classical
  intro 𝒢 some smart
  have part (s : Finset I) : ∃ 𝒢₀ ⊆ 𝒢, 𝒢₀.Nonempty ∧ Robust (#s * n) 𝒢 𝒢₀ ∧
      ∀ i ∈ s, ∃ z, ∀ G ∈ 𝒢₀, ∀ z', Out i G z' → z' = z := by
    induction s using Finset.induction_on with
    | empty => exact ⟨𝒢, subset_rfl, some, .refl, by simp⟩
    | insert i s new ih =>
      obtain ⟨𝒢₀, sub, some₀, robust, const⟩ := ih
      obtain ⟨𝒢₁, sub', some₁, robust', const'⟩ := h i 𝒢₀ some₀ fun G mem => let ⟨z, out⟩ := smart G (sub mem); ⟨z i, out i⟩
      rw [card_insert_of_notMem new, Nat.succ_mul]
      exact ⟨𝒢₁, sub'.trans sub, some₁, robust.trans robust' sub', fun k hk => (mem_insert.1 hk).elim (· ▸ const')
        fun hk => (const k hk).imp fun _ h G mem => h G (sub' mem)⟩
  obtain ⟨𝒢₀, sub, some₀, robust, const⟩ := part univ
  choose z hz using fun i => const i (mem_univ i)
  exact ⟨𝒢₀, sub, some₀, robust, z, fun G mem z' out => funext fun i => hz i G mem _ (out i)⟩

/-- **Lemma 12.2.** With more than `n` colours, one can fix a function outside one colour so that the result is `z` however
that colour is filled in, as long as the procedure stays smart. -/
theorem force [Nonempty Z] {C : Type} [Fintype C] (h : Stable n Out) (colour : X → C) (many : n < Fintype.card C)
    (some : 𝒢.Nonempty) :
    ∃ G ∈ 𝒢, ∃ c z, ∀ G' ∈ 𝒢, (∀ x, colour x ≠ c → G' x = G x) → ∀ z', Out G' z' → z' = z := by
  by_cases smart : ∃ G ∈ 𝒢, ∃ z, Out G z
  · obtain ⟨𝒢₀, sub, ⟨G, mem⟩, robust, z, const⟩ := h {G | G ∈ 𝒢 ∧ ∃ z, Out G z} smart fun _ mem => mem.2
    obtain ⟨bad, few, stays⟩ := robust G mem C colour
    obtain ⟨c, -, hc⟩ := exists_mem_notMem_of_card_lt_card (t := univ) (few.trans_lt many)
    exact ⟨G, (sub mem).1, c, z, fun G' mem' same z' out => const G' (stays c hc G' ⟨mem', z', out⟩ same) z' out⟩
  · obtain ⟨G, mem⟩ := some
    obtain ⟨c⟩ : Nonempty C := Fintype.card_pos_iff.1 (by omega)
    exact ⟨G, mem, c, Classical.ofNonempty, fun G' mem' _ z' out => (smart ⟨G', mem', z', out⟩).elim⟩

end Stable

end RangeAvoidance.Smart
