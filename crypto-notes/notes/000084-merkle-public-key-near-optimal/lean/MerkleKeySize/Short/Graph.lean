import MerkleKeySize.Short.Correctness

/-!
# The graph is a sealed box

An attacker opens some edges of Bob's graph, and then guesses masks of the last layer. As long as no two opened edges have
the same head, each label contains a new mask, so she might as well be looking at a uniformly random graph. And the mask
at a last node is uniform too, unless the path that she opened to it passes Bob's test.

In both cases the reason is that a linear map of Bob's secrets is onto.
-/

noncomputable section
namespace MerkleKeySize
open Cryptography Finset
open scoped Classical

/-- **The H-coefficient technique.** An algorithm runs either on the real oracle `G ω` or on an ideal one. If each good ideal
view is nearly as likely to occur in the real world without a hit, then hits are rare. -/
theorem pr_hit_le_of_views {Q R Ω α : Type} [Fintype Q] [Fintype R] (B : QueryAlg Q R α) {real : Law Ω} {G : Ω → Q → R}
    {ideal : Law (Q → R)} {good : (Q → R) → Prop} {hit : α → Ω → Prop} {δ : ℝ} (nonneg : 0 ≤ δ)
    (h : ∀ g₀, good g₀ → (1 - δ) * (ideal.pr fun g => ∀ e ∈ B.asked g₀, g e = g₀ e) ≤
      real.pr fun ω => (∀ e ∈ B.asked g₀, G ω e = g₀ e) ∧ ¬hit (B.run g₀) ω) :
    (real.pr fun ω => hit (B.run (G ω)) ω) ≤ ideal.pr (¬good ·) + δ := by
  let view := (Record.empty : Record Q R).add B
  have same g₀ g : view g = view g₀ ↔ ∀ e ∈ B.asked g₀, g e = g₀ e := by
    simpa [Record.fits_add] using Record.add_eq_add_iff (A := B) (O := g₀) (O' := g) Record.fits_empty
  have each L : (ideal.pr fun g => view g = L ∧ good g) ≤
      (real.pr fun ω => view (G ω) = L ∧ ¬hit (B.run (G ω)) ω) + δ * ideal.pr fun g => view g = L ∧ True := by
    by_cases occurs : ∃ g₀, view g₀ = L ∧ good g₀
    · obtain ⟨g₀, rfl, hg₀⟩ := occurs
      simp only [same, and_true]
      rw [real.pr_congr fun ω => and_congr_right fun agree => by rw [QueryAlg.run_congr agree]]
      exact (ideal.pr_mono fun _ => And.left).trans (by linarith [h g₀ hg₀])
    · rw [ideal.pr_eq_zero (not_exists.1 occurs)]
      exact add_nonneg (Law.pr_nonneg ..) (mul_nonneg nonneg (Law.pr_nonneg ..))
  have total := sum_le_sum (s := univ) fun L _ => each L
  simp only [sum_add_distrib, ← mul_sum, ← Law.pr_eq_sum_fiber, Law.pr_true, Law.pr_not] at total ⊢
  linarith

namespace Short
variable {P : Short} {g : P.Graph} {S : Finset P.Edge} {y : P.Counts} {C : Finset P.Column} {M : P.Table}

/-- No two of the edges `S` have the same head. -/
def IsForest (g : P.Graph) (S : Finset P.Edge) : Prop :=
  ∀ e ∈ S, ∀ e' ∈ S, e.layer = e'.layer → (g e).1 = (g e').1 → e = e'

/-- The path from row `j` along the bits `z` leads to the node `v`, through edges of `S`. -/
def Leads (g : P.Graph) (S : Finset P.Edge) (j : P.Row) (z : P.Column → Bool) (v : P.Node) : Prop :=
  ((walk j z v.1).run g).1 = v.2 ∧ ∀ e ∈ (walk j z v.1).asked g, e ∈ S

/-- The bits `z` have the counts `y`, and agree with `row` on `C`. -/
def Passes (y : P.Counts) (C : Finset P.Column) (row z : P.Column → Bool) : Prop := counts z = y ∧ ∀ i ∈ C, z i = row i

/-- Bob catches every try: each last node that the attacker has reached, she has reached by a path that fails the test. -/
def Caught (y : P.Counts) (C : Finset P.Column) (M : P.Table) (g : P.Graph) (S : Finset P.Edge) : Prop :=
  ∀ x, (∃ j z, Leads g S j z (Fin.last _, x)) → ∃ j z, Leads g S j z (Fin.last _, x) ∧ ¬Passes y C (M j) z

/-- On a forest, masks can be chosen to give any labels. Choose them layer by layer. -/
theorem IsForest.exists_masks (forest : IsForest g S) (term : P.Edge → P.F) :
    ∃ φ, ∀ e ∈ S, masked term φ (g · |>.1) e = g e := by
  suffices ∀ k : ℕ, ∃ φ : P.Masks, ∀ e ∈ S, e.layer < k → term e + φ (e.layer, (g e).1) - e.tailMask φ = (g e).2 from
    (this _).imp fun φ h e he => Prod.ext rfl (h e he e.layer.2)
  intro k
  induction k with
  | zero => exact ⟨0, nofun⟩
  | succ k ih =>
    obtain ⟨φ, hφ⟩ := ih
    let ψ : P.Masks := fun v =>
      if v.1 < k then φ v else ∑ e ∈ S with (e.layer, (g e).1) = v, ((g e).2 + e.tailMask φ - term e)
    refine ⟨ψ, fun e he early => ?_⟩
    have tail : e.tailMask ψ = e.tailMask φ := by
      cases e with
      | start j => rfl
      | step i x z => exact ite_eq_left (Nat.lt_of_succ_lt_succ early)
    have only : {e' ∈ S | (e'.layer, (g e').1) = (e.layer, (g e).1)} = {e} := by
      ext e'
      have := forest e he e'
      grind
    simp only [tail]
    by_cases old : e.layer < k
    · simpa only [ψ, ite_eq_left old] using hφ e he old
    · simp only [ψ, ite_eq_right old, only, sum_singleton]
      ring

theorem walk_congr {j : P.Row} {z z' : P.Column → Bool} (k : Fin (P.a + 1)) (h : ∀ i : P.Column, (i : ℕ) < k → z' i = z i) :
    walk j z' k = walk j z k := by
  induction k using Fin.induction with
  | zero => rfl
  | succ k ih =>
    have earlier := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    simp only [walk, Fin.induction_succ, h k (Nat.lt_succ_self _)] at earlier ⊢
    rw [earlier]

/-- In a forest, the two ends of an edge are both reached from a row, or neither is. -/
theorem IsForest.leads_iff (forest : IsForest g S) {i : P.Column} {x : P.Position} {b : Bool} (mem : .step i x b ∈ S) :
    (∃ j z, Leads g S j z (i.succ, (g (.step i x b)).1)) ↔ ∃ j z, Leads g S j z (i.castSucc, x) := by
  simp only [Leads, run_walk_succ, asked_walk_succ, List.forall_mem_append, List.forall_mem_singleton]
  refine ⟨fun ⟨j, z, head, path, last⟩ => ⟨j, z, ?_, path⟩, fun ⟨j, z, reaches, path⟩ => ⟨j, Function.update z i b, ?_⟩⟩
  · exact (Edge.step.inj (forest _ last _ mem rfl head)).2.1
  · rw [walk_congr (z := z) i.castSucc fun i' hi => Function.update_of_ne (Fin.ne_of_lt hi) .., reaches, Function.update_self]
    exact ⟨rfl, path, mem⟩

/-- On bits that do not pass, the test takes every value. -/
theorem test_surjective (large : P.n < P.p) {row z : P.Column → Bool} (fails : ¬Passes y C row z) :
    Function.Surjective (test y C row z) := by
  have distinct {m m' : ℕ} (hm : m ≤ P.n) (hm' : m' ≤ P.n) (ne : m ≠ m') : (m - m' : P.F) ≠ 0 := by
    rwa [sub_ne_zero, Ne, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  intro t
  simp only [Passes, funext_iff, not_and_or, not_forall] at fails
  rcases fails with ⟨k, hk⟩ | ⟨i, mem, hi⟩
  · have := distinct (counts z k).is_le (y k).is_le (Fin.val_ne_of_ne hk)
    exact ⟨(Pi.single k (t / ((counts z k : ℕ) - (y k : ℕ))), 0), by simp [test, Pi.single_apply, this]⟩
  · have bit (b : Bool) : b.toNat ≤ P.n := b.toNat_le.trans (NeZero.pos P.n)
    have := distinct (bit (z i)) (bit (row i)) (by revert hi; cases z i <;> cases row i <;> simp)
    exact ⟨(0, Pi.single i (t / ((z i).toNat - (row i).toNat))), by simp [test, Pi.single_apply, this, mem]⟩

/-- **The labels on the opened edges and the mask at a last node are free:** Bob's secrets can give them any values. -/
theorem exists_secrets (large : P.n < P.p) (forest : IsForest g S) (caught : Caught y C M g S) (x : P.Position) (h : P.F) :
    ∃ αβ φ, (∀ e ∈ S, masked (term y C (M · ·) αβ) φ (g · |>.1) e = g e) ∧ φ (Fin.last _, x) = h := by
  by_cases reached : ∃ j z, Leads g S j z (Fin.last _, x)
  · -- The mask is the sum of the labels minus the test, and the test is free.
    obtain ⟨j, z, ⟨reaches, path⟩, fails⟩ := caught x reached
    obtain ⟨αβ, htest⟩ := test_surjective large fails (((walk j z (Fin.last _)).run g).2 - h)
    obtain ⟨φ, hφ⟩ := forest.exists_masks (term y C (M · ·) αβ)
    have sum := walk_sum (j := j) (z := z) y C M αβ φ (g · |>.1) rfl
    rw [QueryAlg.run_congr fun e he => hφ e (path e he), reaches, htest] at sum
    exact ⟨αβ, φ, hφ, by linear_combination -sum⟩
  · -- A constant can be added to the masks of all the nodes that are not reached from a row.
    obtain ⟨φ, hφ⟩ := forest.exists_masks (term y C (M · ·) 0)
    refine ⟨0, fun v => φ v + if ∃ j z, Leads g S j z v then 0 else h - φ (Fin.last _, x),
      fun e he => Eq.trans ?_ (hφ e he), by simp only [ite_eq_right reached, add_sub_cancel]⟩
    cases e with
    | start j =>
      have : ∃ j' z, Leads g S j' z (0, (g (.start j)).1) := ⟨j, fun _ => false, rfl, by simpa using he⟩
      simp only [masked, Edge.layer, Edge.tailMask, this, ite_true, add_zero]
    | step i x b =>
      simp only [masked, Edge.layer, Edge.tailMask, forest.leads_iff he, ← add_assoc, add_sub_add_right_eq_sub]

/-- The labels that Bob's secrets put on the edges `S`. They are linear in the secrets. -/
def labels (y : P.Counts) (C : Finset P.Column) (M : P.Table) (heads : P.Edge → P.Position) (S : Finset P.Edge) :
    P.Coefficients × P.Masks →+ (S → P.F) :=
  .mk' (fun s e => (masked (term y C (M · ·) s.1) s.2 heads e).2) fun s s' => funext fun ⟨e, _⟩ => by
    cases e <;> simp only [masked, term, Edge.tailMask, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, sum_add_distrib]
    · ring
    · split_ifs <;> ring

theorem labels_eq_iff {s : P.Coefficients × P.Masks} :
    labels y C M (g · |>.1) S s = (fun e : S => (g e).2) ↔ ∀ e ∈ S, masked (term y C (M · ·) s.1) s.2 (g · |>.1) e = g e :=
  ⟨fun h e he => Prod.ext rfl (congrFun h ⟨e, he⟩), fun h => funext fun e => congrArg Prod.snd (h e e.2)⟩

/-- **The terms stay hidden:** the labels on a forest are independent and uniform. -/
theorem IsForest.law_labels (forest : IsForest g S) : law (labels y C M (g · |>.1) S) = unif (S → P.F) := by
  refine law_of_surjective _ fun ℓ => ?_
  obtain ⟨φ, hφ⟩ := IsForest.exists_masks (g := fun e => ((g e).1, if he : e ∈ S then ℓ ⟨e, he⟩ else 0)) forest
    (term y C (M · ·) 0)
  exact ⟨(0, φ), funext fun e => (congrArg Prod.snd (hφ e e.2)).trans (dite_eq_left e.2)⟩

/-- **The last masks stay hidden:** given the labels, each of them is uniform. -/
theorem pr_labels_and_mask (large : P.n < P.p) (forest : IsForest g S) (caught : Caught y C M g S) (x : P.Position) (h : P.F) :
    ((unif _).pr fun s => labels y C M (g · |>.1) S s = (fun e : S => (g e).2) ∧ s.2 (Fin.last _, x) = h) =
      1 / P.p ^ #S * (1 / P.p) := by
  let Λ := labels y C M (g · |>.1) S
  let both : P.Coefficients × P.Masks →+ (S → P.F) × P.F :=
    .mk' (fun s => (Λ s, s.2 (Fin.last _, x))) fun s s' => Prod.ext (map_add Λ s s') rfl
  have free t : ∃ s, both s = (fun e : S => (g e).2, t) :=
    have ⟨αβ, φ, same, mask⟩ := exists_secrets large forest caught x t
    ⟨(αβ, φ), Prod.ext (labels_eq_iff.2 same) mask⟩
  have onto : Function.Surjective both := fun ⟨ℓ, t⟩ => by
    obtain ⟨s, hs⟩ : ∃ s, Λ s = ℓ := mem_support_law.1 (forest.law_labels ▸ mem_support_unif ℓ)
    obtain ⟨s₁, h₁⟩ := free t
    obtain ⟨s₂, h₂⟩ := free (s.2 (Fin.last _, x))
    refine ⟨s + s₁ - s₂, ?_⟩
    rw [map_sub, map_add, h₁, h₂, ← hs]
    exact Prod.ext (add_sub_cancel_right (Λ s) _) (add_sub_cancel_left (s.2 (Fin.last _, x)) t)
  refine (Law.pr_congr _ fun s => (Prod.ext_iff (x := both s) (y := (_, h))).symm).trans
    ((pr_eq_of_unif (law_of_surjective both onto) _).trans (by simp [mul_comm]))

/-- **The box.** An attacker `B` opens edges, and then makes `q` guesses at masks of the last layer. She is right with
probability at most `q / p`, plus the probability that on a *uniformly random* graph her edges collide or pass the test. -/
theorem pr_guess_mask_le {α : Type} (large : P.n < P.p) (B : QueryAlg P.Edge (P.Position × P.F) α)
    (guesses : α → Finset (P.Position × P.F)) {q : ℕ} (few : ∀ g, #(guesses (B.run g)) ≤ q) :
    ((unif ((P.Edge → P.Position) × P.Coefficients × P.Masks)).pr fun (heads, αβ, φ) =>
      ∃ guess ∈ guesses (B.run (masked (term y C (M · ·) αβ) φ heads)), φ (Fin.last _, guess.1) = guess.2) ≤
      ((unif P.Graph).pr fun g => ¬(IsForest g (B.asked g).toFinset ∧ Caught y C M g (B.asked g).toFinset)) + q / P.p := by
  refine pr_hit_le_of_views B (G := fun ω : (P.Edge → P.Position) × P.Coefficients × P.Masks =>
    masked (term y C (M · ·) ω.2.1) ω.2.2 ω.1)
    (hit := fun out ω => ∃ guess ∈ guesses out, ω.2.2 (Fin.last _, guess.1) = guess.2)
    (by positivity) fun g ⟨forest, caught⟩ => ?_
  simp only [← List.mem_toFinset]
  generalize (B.asked g).toFinset = S at forest caught
  let Same s := labels y C M (g · |>.1) S s = fun e : S => (g e).2
  let Hit (s : P.Coefficients × P.Masks) := ∃ guess ∈ guesses (B.run g), s.2 (Fin.last _, guess.1) = guess.2
  have secrets : (1 - q / P.p : ℝ) * (1 / P.p ^ #S) ≤ (unif _).pr fun s => Same s ∧ ¬Hit s := by
    have same : (unif _).pr Same = 1 / P.p ^ #S := by simpa using pr_eq_of_unif forest.law_labels fun e : S => (g e).2
    have hit : ((unif _).pr fun s => Same s ∧ Hit s) ≤ q * (1 / P.p ^ #S * (1 / P.p)) :=
      le_trans (Law.pr_mono _ fun s ⟨same, guess, mem, right⟩ => ⟨guess, mem, same, right⟩)
        ((Law.pr_exists_mem_le_card_mul _ (guesses (B.run g)) fun guess _ =>
          (pr_labels_and_mask large forest caught guess.1 guess.2).le).trans
            (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (few g)) (by generalize #S = k; positivity)))
    rw [div_eq_mul_one_div (q : ℝ)]
    linarith [(unif _).pr_and_add_pr_and_not Same Hit]
  calc _ = ((unif (P.Edge → P.Position)).pr fun heads => ∀ e ∈ S, heads e = (g e).1) * ((1 - q / P.p) * (1 / P.p ^ #S)) := by
        rw [pr_randomOracle_forall_eq S (x := fun e => e) (Set.injOn_id _),
          pr_randomOracle_forall_eq S (x := fun e => e) (Set.injOn_id _)]
        simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left secrets (Law.pr_nonneg ..)
    _ ≤ _ := by
        rw [← Law.pr_prod_and, unif_prod_unif]
        refine Law.pr_mono _ fun ω ⟨heads, same, missed⟩ => ⟨fun e he => Eq.trans ?_ (labels_eq_iff.1 same e he), missed⟩
        simp only [masked, heads e he]

end Short
end MerkleKeySize
