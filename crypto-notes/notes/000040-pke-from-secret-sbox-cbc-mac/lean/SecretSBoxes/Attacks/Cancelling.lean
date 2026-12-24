import SecretSBoxes.Attacks.Deduction
import SecretSBoxes.Birthday
import SecretSBoxes.Mac.Equations

/-!
# Making the chain cancel

If two messages have the same tag and agree except in their first two words, then their chains met at the second lookup,
so `S x₁ + x₂ = S x₁' + x₂'`. This links two entries of the table. Among `N ^ ρ` samples it happens about
`N ^ (2ρ - (r - 1))` times, which links all the entries when `ρ > r/2`.
-/

noncomputable section
namespace SecretSBoxes.Attacks
open Filter Finset Mac
variable {n w : ℕ}

/-- Two messages that agree after the second word have the same tag exactly if they meet at the second lookup. -/
theorem chain_cancels (S : SBox w) {x x' : Message (n + 2) w} (agree : ∀ i : Fin n, x i.succ.succ = x' i.succ.succ) :
    tag S x = tag S x' ↔ S (x 0) + x 1 = S (x' 0) + x' 1 := by
  have backwards : S (x' 0) + x' 1 = _ := Word.add_eq_iff.2 ((tag_eq_iff S x' _).1 rfl)
  rw [backwards, tag_eq_iff, Word.add_eq_iff]
  simp only [point, agree]

/-- The rule that two such samples give: the entry at one first word determines the entry at the other. -/
structure Cancel (p p' : Message (n + 2) w × Word w) (e e' : Entry w) : Prop where
  sameTag : p.2 = p'.2
  agree : ∀ i : Fin n, p.1 i.succ.succ = p'.1 i.succ.succ
  first : e.1 = p.1 0
  first' : e'.1 = p'.1 0
  meet : e.2 + p.1 1 = e'.2 + p'.1 1

/-- The attack sets the entry at 0 to 0, and deduces the others. -/
def byCancelling {M : ℕ} (data : Data (n + 2) w M) : Table w :=
  deduce (fun e e' => ∃ i j, Cancel (data i) (data j) e e') (0, 0)

/-- Two of the messages start with `v` and `v'`, and have the same tag and the same words from the third on. -/
def Coincide {M : ℕ} (S : SBox w) (x : Fin M → Message (n + 2) w) (v v' : Word w) : Prop :=
  ∃ i j, v = x i 0 ∧ v' = x j 0 ∧ (point (x i) (tag S (x i))).2 = (point (x j) (tag S (x j))).2

/-- If the coincidences link all the entries, the attack finds the S-box up to the word `S 0`. -/
theorem byCancelling_eq {M : ℕ} {S : SBox w} {x : Fin M → Message (n + 2) w} (linked : Connected (Coincide S x)) :
    (byCancelling fun i => (x i, tag S (x i))) = fun v => S v + S 0 := by
  rw [byCancelling, show ((0, 0) : Entry w) = (0, S 0 + S 0) by simp]
  refine deduce_eq (T := fun v => S v + S 0) ?_ (linked.mono ?_)
  · rintro _ ⟨_, a⟩ ⟨i, j, sameTag, agree, rfl, rfl, meet⟩
    have met := (chain_cancels S agree).1 sameTag
    dsimp only at meet met ⊢
    linear_combination met - meet
  · rintro _ _ ⟨i, j, rfl, rfl, same⟩
    have sameTag : tag S (x i) = tag S (x j) := congrFun same 0
    have agree (k : Fin n) : x i k.succ.succ = x j k.succ.succ := by simpa [point] using congrFun same k.rev.succ
    exact ⟨i, j, sameTag, agree, rfl, rfl, by linear_combination (chain_cancels S agree).1 sameTag⟩

/-- The birthday bound, for a set `A` of first words: two of the points `(v, u)` probably have the same `u`, with one `v`
inside `A` and one outside. -/
theorem pr_no_coincidence_across {M : ℕ} {θ : ℝ} (many : ManyCollisions (N w ^ (n + 1)) M (N w * θ)) (A : Finset (Word w)) :
    (((unif (Point n w)).iid (Fin M)).pr fun p => ∀ i j, (p i).2 = (p j).2 → (p i).1 ∈ A → (p j).1 ∈ A) ≤
      Real.exp (-((min #A #Aᶜ : ℕ) * θ)) := by
  have N_pos := one_pos.trans_le (one_le_N w)
  rw [show N w ^ (n + 1) = Fintype.card (Message (n + 1) w) by rw [Fintype.card_fun, card_word, Fintype.card_fin]] at many
  have inClass (s : Finset (Word w)) (u : Message (n + 1) w) :
      ((unif (Point n w)).pr fun p => p.2 = u ∧ p.1 ∈ s) = #s / N w / Fintype.card (Message (n + 1) w) := by
    rw [Law.pr_congr _ (F := (· ∈ s ×ˢ {u})) fun p => by rw [mem_product, mem_singleton, and_comm], pr_unif_mem,
      card_product, card_singleton, mul_one, Fintype.card_prod, card_word, Nat.cast_mul, div_div]
  have uniform (u) : (unif (Point n w)).pr (·.2 = u) = 1 / Fintype.card (Message (n + 1) w) := by
    simpa only [mem_univ, and_true, card_univ, card_word, div_self N_pos.ne'] using inClass univ u
  have varies (u) (inside : Bool) : ((min #A #Aᶜ : ℕ) / N w / Fintype.card (Message (n + 1) w) : ℝ) ≤
      (unif (Point n w)).pr fun p => p.2 = u ∧ decide (p.1 ∈ A) ≠ inside := calc
    _ ≤ (#(if inside then Aᶜ else A) / N w / Fintype.card (Message (n + 1) w) : ℝ) := by
      have : min #A #Aᶜ ≤ #(if inside then Aᶜ else A) := by split_ifs <;> omega
      gcongr
    _ = _ := (inClass _ u).symm.trans (Law.pr_congr _ fun p => by cases inside <;> simp)
  refine (Law.pr_mono _ fun p closed i j same => ?_).trans
    ((many.pr_no_refutation uniform (div_nonneg (Nat.cast_nonneg _) N_pos.le) varies).trans_eq ?_)
  · exact decide_eq_decide.2 ⟨closed i j same, closed j i same.symm⟩
  · rw [← mul_assoc, div_mul_cancel₀ _ N_pos.ne']

/-- For `ρ > r/2`, the coincidences almost always link all the entries. -/
theorem coincidences_link_everything {ρ : ℝ} (many : (n + 2) / 2 < ρ) : ∀ᶠ w in atTop, ∀ S : SBox w,
    1 - 1 / N w ≤ (unif (Fin ⌊(N w : ℝ) ^ ρ⌋₊ → Message (n + 2) w)).pr fun x => Connected (Coincide S x) := by
  obtain ⟨ε, pos, collisions⟩ := many_collisions (k := n + 1) (ρ := ρ) n.succ_pos (by push_cast; linarith) 1
  filter_upwards [eventually_connected pos, collisions] with w connected collisions S
  rw [Nat.cast_one, one_mul] at collisions
  generalize ⌊(N w : ℝ) ^ ρ⌋₊ = M at *
  refine connected _ _ fun A => le_trans ?_ (pr_no_coincidence_across collisions A)
  -- The points of the samples are independent and uniform.
  rw [← point_uniform S, Law.iid, ← law_pi_eq_pi, pr_law]
  exact Law.pr_mono _ fun x closed i j same inside => closed _ inside _ ⟨i, j, rfl, rfl, same⟩

end SecretSBoxes.Attacks
