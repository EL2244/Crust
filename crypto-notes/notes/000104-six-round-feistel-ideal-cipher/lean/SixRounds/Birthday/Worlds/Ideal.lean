import SixRounds.Birthday.Worlds.States

/-!
# An ideal cipher is likely to fit a state

An ideal cipher gives each of the known values with probability at least `1 / |X|`, and a check then meets the table by
accident with probability about `m / |W|`. This is the first step of the paper's Lemma 19.7.
-/

noncomputable section
namespace SixRounds.Birthday
open Classical Network Cryptography Finset

variable {r : ℕ} {K Tag W X : Type} {net : Network r K Tag W X} {s : State net} {l : Link r K X}

/-- The cipher has these values. -/
def HasValues (E : K × Bool × X → X) (A : Finset (Link r K X)) : Prop := ∀ l ∈ A, ∀ d, E (queryAt d (l d)) = (l !d).2.2

variable [Fintype K] [Fintype X]

theorem idealCipher_inverse {E} (hE : E ∈ (idealCipher K X).support) {k : K} {d : Bool} {x y : X} (h : E (k, d, x) = y) :
    E (k, !d, y) = x := by
  obtain ⟨E, rfl⟩ := mem_support_law.1 hE
  subst h
  cases d <;> simp [bothWays]

/-- Given some values of an ideal cipher, an answer that is still possible is at least as likely as any other. -/
theorem idealCipher_le (R : K → X → X → Prop) {k : K} (d : Bool) {x y : X} (hx : ∀ y, ¬R k x y) (hy : ∀ x, ¬R k x y) (y' : X) :
    ((idealCipher K X).pr fun E => E (k, d, x) = y' ∧ ∀ k x y, R k x y → E (k, d, x) = y) ≤
      (idealCipher K X).pr fun E => E (k, d, x) = y ∧ ∀ k x y, R k x y → E (k, d, x) = y := by
  let swap (E : K → Equiv.Perm X) (k' : K) : Equiv.Perm X :=
    if k' = k then if d then (E k').trans (.swap y y') else (Equiv.swap y y').trans (E k') else E k'
  have twice (E) : swap (swap E) = E := by
    ext k' x
    by_cases h : k' = k <;> cases d <;> simp [swap, h]
  have value (E k' x) : bothWays (swap E k') (d, x) =
      if k' = k then Equiv.swap y y' (bothWays (E k') (d, x)) else bothWays (E k') (d, x) := by
    by_cases h : k' = k <;> cases d <;> simp [swap, h, bothWays]
  rw [idealCipher, pr_law, pr_law]
  refine (Law.pr_mono _ fun E h => ?_).trans_eq (pr_unif_equiv ⟨swap, swap, twice, twice⟩ _)
  obtain ⟨here, rest⟩ := h
  dsimp only at here rest
  simp only [Equiv.coe_fn_mk, value]
  refine ⟨by simp [here], fun k' a b h => ?_⟩
  rw [rest _ _ _ h]
  split_ifs with e
  · subst e
    refine Equiv.swap_apply_of_ne_of_ne (fun e => hy a (e ▸ h)) fun e => hx b ?_
    have := (rest _ _ _ h).trans (e.trans here.symm)
    obtain rfl : a = x := by cases d <;> simpa [bothWays] using this
    exact h
  · rfl

/-- The values of the cipher that the state fixes. -/
def State.known (s : State net) : Finset (Link r K X) := univ.filter s.Known

@[simp] theorem State.mem_known : l ∈ s.known ↔ s.Known l := by simp only [known, mem_filter, mem_univ, true_and]

theorem State.known_initial : ({} : State net).known = ∅ := eq_empty_of_forall_notMem fun l hl => by
  obtain ⟨start, joins⟩ := (mem_known.1 hl).resolve_left (notMem_empty _)
  have := ahead_not true (l true)
  have := start true
  have := (tip_nil.symm.trans (joins true)) ▸ start !true
  have := net.rounds
  omega

namespace State.Sound
variable (hs : s.Sound) {A : Finset (Link r K X)}
include hs

/-- A cipher that has the values in one direction has them in both. -/
theorem hasValues_iff (hA : A ⊆ s.known) {E} (hE : E ∈ (idealCipher K X).support) (d : Bool) :
    HasValues E A ↔ ∀ l ∈ A, E (queryAt d (l d)) = (l !d).2.2 :=
  ⟨fun h l hl => h l hl d, fun h l hl => forall_dir d (h l hl) (by
    rw [queryAt, hs.known_key (mem_known.1 (hA hl)), Bool.not_not]; exact idealCipher_inverse hE (h l hl))⟩

/-- A value that conflicts with none of `A` has conditional probability at least `1 / |X|`. -/
theorem likely (hA : A ⊆ s.known) {k : K} {d : Bool} {x y : X} (hx : ∀ l ∈ A, l d ≠ start r k d x)
    (hy : ∀ l ∈ A, l (!d) ≠ start r k (!d) y) :
    (idealCipher K X).pr (HasValues · A) ≤ Nat.card X * (idealCipher K X).pr fun E => E (k, d, x) = y ∧ HasValues E A := by
  let R (k : K) (x y : X) := ∃ l ∈ A, l d = start r k d x ∧ l (!d) = start r k (!d) y
  have same (y) : ((idealCipher K X).pr fun E => E (k, d, x) = y ∧ HasValues E A) =
      (idealCipher K X).pr fun E => E (k, d, x) = y ∧ ∀ k x y, R k x y → E (k, d, x) = y := by
    refine Law.pr_congr_support _ fun E hE => and_congr_right fun _ => (hs.hasValues_iff hA hE d).trans ⟨?_, fun h l hl => ?_⟩
    · rintro h k x y ⟨l, hl, e, e'⟩
      simpa [queryAt, e, e'] using h l hl
    · have known := mem_known.1 (hA hl)
      exact h _ _ _ ⟨l, hl, (start_eq (hs.known_start known _)).symm, by
        rw [← hs.known_key known, start_eq (hs.known_start known _)]⟩
  rw [Law.pr_eq_sum_fiber _ _ fun E => E (k, d, x)]
  simp only [same]
  exact (sum_le_sum fun y' _ => idealCipher_le R d (y := y) (fun _ ⟨l, hl, e, _⟩ => hx l hl e)
    (fun _ ⟨l, hl, _, e⟩ => hy l hl e) y').trans_eq (by simp)

/-- So `n` known values have probability at least `1 / |X| ^ n` together. -/
theorem pr_hasValues (hA : A ⊆ s.known) : 1 ≤ Nat.card X ^ A.card * (idealCipher K X).pr (HasValues · A) := by
  induction A using Finset.induction with
  | empty => simp [HasValues]
  | insert l A new ih =>
    obtain ⟨known, sub⟩ := insert_subset_iff.1 hA
    rw [mem_known] at known
    have apart (d) (l') (hl : l' ∈ A) : l' d ≠ start r (l d).2.1 d (l d).2.2 := fun e =>
      new (hs.known_unique (mem_known.1 (sub hl)) known (e.trans (start_eq (hs.known_start known _))) ▸ hl)
    rw [card_insert_of_notMem new, pow_succ, mul_assoc]
    refine (ih sub).trans (mul_le_mul_of_nonneg_left ((hs.likely sub (apart true) (hs.known_key known true ▸ apart !true)).trans
      (mul_le_mul_of_nonneg_left (Law.pr_mono_support _ fun E hE h => ?_) (by positivity))) (by positivity))
    exact (hs.hasValues_iff hA hE true).2 fun l' hl => (mem_insert.1 hl).elim (· ▸ h.1) (h.2 l' · true)

/-- A check at which the cipher is not known rarely meets the table. -/
theorem pr_accident [Nonempty X] {m q : ℕ} (size : ∀ i, count s.table i ≤ m) (links : s.links.card ≤ q) {d : Bool}
    {σ : Vertex r K X} (first : ahead d σ = r) (new : ¬∃ l, s.Known l ∧ l d = σ) :
    ((idealCipher K X).pr fun E => HasValues E s.known ∧ net.Open s.table (!d) (partner E d σ)) ≤
      (idealCipher K X).pr (HasValues · s.known) * ((m + q) / Nat.card W) := by
  let pt (y : X) := net.point (!d) (start r σ.2.1 (!d) y)
  have pos : 0 < r := by have := net.rounds; omega
  obtain ⟨S, card, cover⟩ := net.exists_cover s.table (pt (Classical.arbitrary X))
  let Hit (y : X) := ∃ z ∈ S ∪ s.links.image fun l => net.point (!d) (l !d), pt y = z
  have hit {y} (o : net.Open s.table (!d) (start r σ.2.1 (!d) y)) : Hit y := by
    have round (y) : before (!d) (pt y).1 = 0 := by simpa using net.round_point (d := !d) (σ := start r σ.2.1 (!d) y) (by simpa)
    exact ⟨_, mem_union_left _ (cover _ o.2 (before_injective ((round y).trans (round _).symm))
      fun w => by simp only [pt, net.sign_point w]), rfl⟩
  have rare : (unif X).pr Hit ≤ (m + q) / Nat.card W := by
    refine (Law.pr_exists_mem_le_card_mul _ _ fun z _ => net.pr_point_start ..).trans ?_
    rw [mul_one_div]
    gcongr
    exact_mod_cast (card_union_le ..).trans (add_le_add (card.trans (size _)) (card_image_le.trans links))
  -- Every other answer is possible, so it has its full share of the probability.
  have miss : (idealCipher K X).pr (HasValues · s.known) * (unif X).pr (¬Hit ·) ≤
      (idealCipher K X).pr fun E => HasValues E s.known ∧ ¬Hit (E (queryAt d σ)) := by
    rw [Law.pr_eq_sum_fiber _ (fun E => _ ∧ _) fun E => E (queryAt d σ), (unif X).pr_eq, ex_unif, sum_div, mul_sum]
    refine sum_le_sum fun y _ => ?_
    split_ifs with h
    · simp [Law.pr_nonneg]
    rw [mul_one_div, div_le_iff₀' (by positivity), ← Nat.card_eq_fintype_card]
    refine (hs.likely (k := σ.2.1) (d := d) (x := σ.2.2) (y := y) subset_rfl
      (fun l hl e => new ⟨l, mem_known.1 hl, e.trans (start_eq first)⟩) fun l hl e => h ?_).trans
      (mul_le_mul_of_nonneg_left (Law.pr_mono _ fun E k => ⟨k.1, k.2, by rwa [queryAt, k.1]⟩) (by positivity))
    obtain hl | ⟨starts, joins⟩ := mem_known.1 hl
    · exact ⟨_, mem_union_right _ (mem_image_of_mem _ hl), by rw [e]⟩
    · refine hit (e ▸ open_of_tip_eq (τ := l d) (by rw [joins, tip_start (starts d), Bool.not_not]) ?_)
      have := starts d ▸ ahead_not d (l d)
      rw [starts]; omega
  have split := (idealCipher K X).pr_and_add_pr_and_not (HasValues · s.known) fun E => Hit (E (queryAt d σ))
  have := mul_le_mul_of_nonneg_left rare ((idealCipher K X).pr_nonneg (HasValues · s.known))
  rw [Law.pr_not] at miss
  exact (Law.pr_mono _ (E' := fun E => HasValues E s.known ∧ Hit (E (queryAt d σ))) fun E h => ⟨h.1, hit h.2⟩).trans (by linarith)

/-- **The probability that an ideal cipher fits a state.** -/
theorem pr_fits [Nonempty X] {m q qS : ℕ} (size : ∀ i, count s.table i ≤ m) (links : s.links.card ≤ q)
    (checks : (univ.filter fun p : Bool × Vertex r K X => s.Checked p.1 p.2).card ≤ qS) :
    1 - qS * ((m + q) / Nat.card W : ℝ) ≤ Nat.card X ^ s.known.card * (idealCipher K X).pr s.Fits := by
  let risky := (univ.filter fun p : Bool × Vertex r K X => s.Checked p.1 p.2).filter fun p => ¬∃ l, s.Known l ∧ l p.1 = p.2
  have accident := Law.pr_exists_mem_le_card_mul (idealCipher K X) risky fun p hp =>
    hs.pr_accident size links (mem_filter.1 (mem_filter.1 hp).1).2.1 (mem_filter.1 hp).2
  have cover := (idealCipher K X).pr_le_add (E := (HasValues · s.known)) (F := s.Fits)
    (G := fun E => ∃ p ∈ risky, HasValues E s.known ∧ net.Open s.table (!p.1) (partner E p.1 p.2)) fun E h =>
    or_iff_not_imp_right.2 fun n => ⟨fun l hl => h l (mem_known.2 hl), fun d σ check o =>
      by_contra fun k => n ⟨(d, σ), mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, check⟩, k⟩, h, o⟩⟩
  have few : risky.card ≤ qS := (card_filter_le ..).trans checks
  have all := hs.pr_hasValues subset_rfl
  grw [few] at accident
  set p := (idealCipher K X).pr (HasValues · s.known)
  rcases le_total (1 - qS * ((m + q) / Nat.card W : ℝ)) 0 with neg | pos
  · exact neg.trans (by positivity)
  calc _ ≤ Nat.card X ^ s.known.card * p * (1 - qS * ((m + q) / Nat.card W : ℝ)) := le_mul_of_one_le_left pos all
    _ ≤ _ := by rw [mul_assoc]; gcongr _ * ?_; linarith

end State.Sound
end SixRounds.Birthday
