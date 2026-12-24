import SixRounds.Birthday.Worlds.Gaps
import SixRounds.Birthday.Worlds.States

/-!
# Random primitives are likely to explain a state

Each entry of the table has probability at least `1 / |W|`. A cipher query whose chain is not complete has probability nearly
`1 / |W| ^ w` as well, because its gap can be closed for nearly all values of the entries that are drawn into it.
This is the paper's Lemma 19.6.
-/

noncomputable section
namespace SixRounds.Birthday
open Classical Network Cryptography Finset

variable {r : ℕ} {K Tag W X : Type} {net : Network r K Tag W X} {C : (Point r Tag W → W) → K × Bool × X → X}
  {primitive : Law (Point r Tag W → W)} {T : List (Entry r Tag W)} {L : Finset (Link r K X)} {ends : Link r K X → Link r K X}

/-- The number of random words that the state fixes in the real world: one for each entry, and `w` for each cipher query whose
chain is not complete. -/
def State.fixedWords (s : State net) : ℕ := s.table.length + net.w * (s.links.filter (¬net.Joins s.table ·)).card

variable [Finite W] [Nonempty W]

/-- Gaps of `n` rounds in all can be closed, with a loss of `2 b / |W|` for each round, if `b` bounds the number of points of a
round that have to be avoided. -/
theorem Network.Gaps.pr_closed (G : net.Gaps T L ends) (h : net.Describes C primitive) {n b : ℕ}
    (total : ∑ l ∈ L, gap (ends l) ≤ n) (size : ∀ i, count T i + n + 2 * L.card ≤ b) :
    1 - 2 * n * (b / Nat.card W : ℝ) ≤ Nat.card W ^ (T.length + net.w * L.card) *
      primitive.pr fun F => Agrees F T ∧ ∀ l ∈ L, ∀ d, net.run F d r (l d) = l !d := by
  induction n using Nat.strong_induction_on generalizing T L ends with | _ n ih =>
  have w := net.width
  have small : (0 : ℝ) ≤ b / Nat.card W := by positivity
  have more (B : List (Entry r Tag W)) (i) : count (T ++ B) i ≤ count T i + B.length :=
    (count_append i).trans_le (Nat.add_le_add_left List.countP_le_length _)
  obtain rfl | ⟨l, hl⟩ := L.eq_empty_or_nonempty
  · exact (sub_le_self _ (by positivity)).trans (by simpa using h.pr_agrees G.valid)
  by_cases tight : gap (ends l) = net.w
  · -- The gap of `l` can be closed at once.
    obtain ⟨B, len, joins, G'⟩ := G.close hl tight
    rw [← add_sum_erase L _ hl] at total
    have card := card_erase_add_one hl
    have rest := ih (n - net.w) (by omega) G' (by omega) fun i => by have := size i; have := more B i; omega
    rw [show (T ++ B).length + net.w * (L.erase l).card = T.length + net.w * L.card by
      rw [List.length_append, len, ← card]; ring] at rest
    refine le_trans (by gcongr; omega)
      (rest.trans (mul_le_mul_of_nonneg_left (Law.pr_mono_support _ fun F hF k => ?_) (by positivity)))
    exact ⟨(agrees_append.1 k.1).1, fun l' hl' => if e : l' = l then e ▸ h.run_of_joins hF k.1 (G.start l hl) joins
      else k.2 l' (mem_erase.2 ⟨e, hl'⟩)⟩
  -- Otherwise we draw at one of its endpoints, `z`, which narrows every gap that is `hit`.
  obtain ⟨d, spare⟩ := G.exists_spare hl tight
  have hz := G.stop l hl d
  generalize first : net.point d (ends l d) = z at spare hz
  have two (l) (hl : l ∈ L) (d) (hit : net.point d (ends l d) = z) : 2 ≤ ahead d (ends l d) := by
    have := spare l hl
    rw [sides_eq _ d, ite_eq_left (.inr hit)] at this
    have := ahead_le true (ends l true)
    have := ahead_le false (ends l false)
    cases d <;> omega
  let hit := (L ×ˢ (univ : Finset Bool)).filter fun p => net.point p.2 (ends p.1 p.2) = z
  have mem_hit {p} : p ∈ hit ↔ p.1 ∈ L ∧ net.point p.2 (ends p.1 p.2) = z := by
    simp only [hit, mem_filter, mem_product, mem_univ, and_true]
  have one : 1 ≤ hit.card := card_pos.2 ⟨(l, d), mem_hit.2 ⟨hl, first⟩⟩
  have total' (y) : ∑ l ∈ L, gap (net.shift ends z y l) + hit.card ≤ n := by
    rw [card_filter, sum_product, ← sum_add_distrib]
    refine (sum_le_sum fun l hl => ?_).trans total
    have step (d) : ahead d (net.shift ends z y l d) + (if net.point d (ends l d) = z then 1 else 0) = ahead d (ends l d) := by
      rw [shift]; split_ifs with k
      exacts [net.ahead_next (Nat.two_pos.trans_le (two l hl d k)) y, rfl]
    have := (Nat.add_le_add_left (sides_mono fun _ => .inr) _).trans (spare l hl)
    rw [← card_sides, card_filter, Fintype.sum_bool] at this
    have := step true
    have := step false
    simp only [gap, Fintype.sum_bool]
    omega
  -- The draw at `z` is bad if one of the points that it creates is not free.
  let Bad (y : W) := (net.w = 1 ∧ ¬net.Free T L ends (net.flip (z, y)).1) ∨
    ∃ p ∈ hit, ¬net.Free T L ends (net.point p.2 (net.next p.2 (ends p.1 p.2) y))
  have size' (i) : count T i + 2 * L.card ≤ b := by have := size i; omega
  have rare : (unif W).pr Bad ≤ b / Nat.card W + hit.card * (b / Nat.card W) := by
    refine (Law.pr_or_le ..).trans (add_le_add ?_ (Law.pr_exists_mem_le_card_mul _ _ fun p hp => ?_))
    · by_cases w : net.w = 1
      · exact (Law.pr_mono _ fun _ => And.right).trans (pr_not_free size' (net.flip_injective w z)
          (fun _ _ => by simp only [net.round_flip]) fun _ _ _ => by simp only [net.sign_flip w])
      · simpa [w] using small
    · have two := two _ (mem_hit.1 hp).1 _ (mem_hit.1 hp).2
      exact pr_not_free size' (fun _ _ e => net.word_next_injective two (congrArg (·.2.2) e))
        (fun _ _ => before_injective ((round_next two _).trans (round_next two _).symm))
          fun w _ _ => by simp only [net.sign_point w]
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + hit.card := ⟨n - hit.card, by have := total' (Classical.arbitrary W); omega⟩
  have cases := ex_pr_le primitive (P := fun y F => Agrees F (T ++ [(z, y)]) ∧ ∀ l ∈ L, ∀ d, net.run F d r (l d) = l !d)
    (Q := fun F => Agrees F T ∧ ∀ l ∈ L, ∀ d, net.run F d r (l d) = l !d) (fun _ _ k => ⟨(agrees_append.1 k.1).1, k.2⟩)
    fun y y' F k k' => (k.1 (z, y) (by simp)).symm.trans (k'.1 (z, y') (by simp))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cases (by positivity))
  rw [← Law.ex_const_mul]
  calc _ ≤ (unif W).ex fun y => 1 - 2 * n * (b / Nat.card W : ℝ) - if Bad y then 1 else 0 := by
        rw [Law.ex_sub, Law.ex_const, ← Law.pr_eq]
        have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ hit.card by exact_mod_cast one) small
        push_cast
        linarith
    _ ≤ _ := Law.ex_mono _ fun y => by
        split_ifs with bad
        · refine le_trans (b := 0) ?_ (by positivity)
          linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) small]
        have G' := G.draw spare two hz (fun w => not_not.1 fun k => bad (.inl ⟨w, k⟩))
          fun l hl d e => not_not.1 fun k => bad (.inr ⟨(l, d), mem_hit.2 ⟨hl, e⟩, k⟩)
        rw [sub_zero]
        refine (ih n (by omega) G' (by have := total' y; omega) fun i => ?_).trans_eq ?_
        · have := size i; have : _ ≤ _ + 1 := more [(z, y)] i; omega
        · rw [List.length_append, List.length_singleton]; ring

/-- **The probability that random primitives explain a state at rest.** -/
theorem State.AtRest.pr_explains [Fintype K] [Fintype X] {s : State net} (rest : s.AtRest) (hs : s.Sound)
    (h : net.Describes C primitive) {m q : ℕ} (size : ∀ i, count s.table i ≤ m) (links : s.links.card ≤ q) :
    1 - 2 * (r * q : ℕ) * ((m + r * q + 2 * q : ℕ) / Nat.card W : ℝ) ≤ Nat.card W ^ s.fixedWords * primitive.pr s.Explains := by
  let L := s.links.filter (¬net.Joins s.table ·)
  have sub {l} (hl : l ∈ L) := (mem_filter.1 hl).1
  have few : L.card ≤ q := (card_filter_le ..).trans links
  have := net.rounds
  have := net.width
  have add {l} (hl : l ∈ L) := hs.link_reach (sub hl)
  have short {l} (hl : l ∈ L) := rest.short hs (sub hl) (mem_filter.1 hl).2
  have G : net.Gaps s.table L fun l d => net.tip s.table d (l d) := by
    refine ⟨hs.valid, fun l hl => hs.link_start l (sub hl), fun l hl => hs.link_key l (sub hl) true,
      fun l hl l' hl' => hs.link_unique l (sub hl) l' (sub hl'),
      fun l hl d => (hs.valid.tip_tip ..).trans (tip_start (hs.link_start l (sub hl) d)),
      fun l hl d k => not_open_tip _ _ _ ⟨by have := add hl d; have := short hl d; omega, k⟩, fun l hl => ?_⟩
    have := add hl true
    have := add hl false
    have : _ + net.reach s.table false (l false) ≤ 5 := short hl true
    exact (Nat.add_le_add_left (sides_le_two _) _).trans (by omega)
  refine (G.pr_closed h (n := r * q) (b := m + r * q + 2 * q) ?_ fun i => by have := size i; omega).trans
    (mul_le_mul_of_nonneg_left (Law.pr_mono_support _ fun F hF k => ⟨k.1, fun l hl => ?_⟩) (by positivity))
  · refine (sum_le_card_nsmul L _ r fun l _ => ?_).trans (by rw [smul_eq_mul, mul_comm]; gcongr)
    have := ahead_le true (net.tip s.table true (l true))
    have := ahead_le false (net.tip s.table false (l false))
    simp only [gap]; omega
  · exact if joins : net.Joins s.table l then h.run_of_joins hF k.1 (hs.link_start l hl) joins
      else k.2 l (mem_filter.2 ⟨hl, joins⟩)

end SixRounds.Birthday
