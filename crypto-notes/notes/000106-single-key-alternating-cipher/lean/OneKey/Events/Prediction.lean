import OneKey.Events.Chains
import OneKey.Events.Guessing

/-!
# No short sample predicts the answers

This is the compression argument. Cut the chains at the answer to a query at position `h`. For each key, a sample of
entries at the other positions points to some queries on one side of the cut and to some answers on the other. What it
points to does not depend on the world, so a fixed sample makes predictions that are fixed in advance. A sample of `s`
entries takes about `3 n s` bits to write down, and a union bound covers all samples, including one that is chosen with
hindsight.
-/

noncomputable section
namespace OneKey.Events
open Cryptography Finset

variable {ι K X α : Type} (w : Word ι K X)

/-- The positions `A` adjoin one side of position `h`: in any world that has a chain's entries at `A`, the value on that side
leads back to them. -/
def Adjoins (h : ℕ) (side : X × X → X) (A : Finset ℕ) : Prop :=
  ∀ (ω ω' : World ι X) k x x', (∀ i ∈ A, ω'.perm (w.letter i) (w.entry ω k x i).1 = (w.entry ω k x i).2) →
    side (w.entry ω' k x' h) = side (w.entry ω k x h) → ∀ i ∈ A, w.carry ω' k i x' = w.carry ω k i x

theorem adjoins_input (s h : ℕ) : Adjoins w h Prod.fst (Ico s h) := fun _ _ _ _ x' present same _ hi =>
  (w.carry_eq_iff x' (mem_Ico.1 hi).2.le fun t a b => present t (mem_Ico.2 ⟨(mem_Ico.1 hi).1.trans a, b⟩)).1 same

theorem adjoins_output (h t : ℕ) : Adjoins w h Prod.snd (Ioc h t) := fun _ _ k _ x' present same _ hi =>
  (w.carry_eq_iff x' (s := h + 1) (mem_Ioc.1 hi).1 fun t a b => present t (mem_Ioc.2 ⟨a, b.le.trans (mem_Ioc.1 hi).2⟩)).2
    (congrArg (w.link h k) same)

variable [Fintype X]

open Classical in
/-- The values on one side of position `h` that the sampled entries at the positions `A` point to, under the key `k`. -/
def pointed (h : ℕ) (side : X × X → X) (A : Finset ℕ) (sample : Finset (Σ _ : ℕ, X × X)) (k : K) : Finset X :=
  {u | ∃ ω x, side (w.entry ω k x h) = u ∧ ∀ i ∈ A, ⟨i, w.entry ω k x i⟩ ∈ sample}

variable {w} {h : ℕ} {side : X × X → X} {A B I : Finset ℕ} {S : ℕ → Finset (X × X)} {ω : World ι X}

/-- In a world that contains the sample, it points to exactly the chains that lie in it. -/
theorem Adjoins.mem_pointed (adjoins : Adjoins w h side A) (sub : A ⊆ I)
    (present : ∀ i, Contains (ω.perm (w.letter i)) (S i)) (k : K) (x : X) :
    side (w.entry ω k x h) ∈ pointed w h side A (I.sigma S) k ↔ ∀ i ∈ A, w.entry ω k x i ∈ S i := by
  simp only [pointed, mem_filter, mem_univ, true_and, mem_sigma]
  refine ⟨fun ⟨ω', x', same, inside⟩ i hi => ?_, fun inside => ⟨ω, x, rfl, fun i hi => ⟨sub hi, inside i hi⟩⟩⟩
  have there (i : ℕ) (hi : i ∈ A) := present i _ (inside i hi).2
  have input := adjoins ω' ω k x' x there same.symm i hi
  rw [show w.entry ω k x i = w.entry ω' k x' i from Prod.ext input ((congrArg (ω.perm _) input).trans (there i hi))]
  exact (inside i hi).2

variable [DecidableEq ι] [DecidableEq X]

/-- A way to cut the chains at position `h`. Read through `turn`, the entries there are those of `σ`. The positions `A`
adjoin the query to `σ`, and the positions `B` adjoin the answer. -/
structure Cut (w : Word ι K X) (h : ℕ) (σ : Letter ι) (turn : X × X → X × X) (A B : Finset ℕ) : Prop where
  injective : turn.Injective
  query : Adjoins w h (fun e => (turn e).1) A
  answer : Adjoins w h (fun e => (turn e).2) B
  onto : ∀ (ω : World ι X) k u, ∃ x, turn (w.entry ω k x h) = (u, ω.perm σ u)
  known : ∀ (hist : History ι X) e, turn e ∈ table hist σ → e ∈ table hist (w.letter h)

omit [Fintype X] in
theorem cut_forward (w : Word ι K X) (s h t : ℕ) : Cut w h (w.letter h) id (Ico s h) (Ioc h t) :=
  ⟨Function.injective_id, adjoins_input w s h, adjoins_output w h t, fun ω k => w.exists_entry_eq ω k h, fun _ _ => id⟩

omit [Fintype X] in
theorem cut_backward (w : Word ι K X) (s h t : ℕ) : Cut w h (w.letter h).inv Prod.swap (Ioc h t) (Ico s h) :=
  ⟨Prod.swap_injective, adjoins_output w h t, adjoins_input w s h,
    fun ω k u => (w.exists_entry_eq ω k h ((ω.perm (w.letter h)).symm u)).imp fun x eq => by simp [eq],
    fun _ _ => mem_table_inv.1⟩

variable [Fintype K] [DecidableEq K] {σ : Letter ι} {turn : X × X → X × X}

/-- Every chain in the sample is a prediction that came true. -/
theorem Cut.le_foretold (cut : Cut w h σ turn A B) {hist : History ι X} (c : Consistent ω hist) {F : Finset (X × X)}
    (asked : ∀ e ∈ F, turn e ∈ forward hist σ) (sub : ∀ i, S i ⊆ table hist (w.letter i))
    (whole : S h = table hist (w.letter h)) (θL θR θ : ℕ) :
    let chains := w.system ω hist
    ∑ e ∈ F, min θ #{f | chains.entry h f = e ∧ (∀ i ∈ A ∪ B, chains.entry i f ∈ S i) ∧
        chains.count (insert h A) S (chains.key f) ≤ θL ∧ chains.count B S (chains.key f) ≤ θR} ≤
      foretold σ (pointed w h (fun e => (turn e).1) A ((A ∪ B).sigma S))
        (pointed w h (fun e => (turn e).2) B ((A ∪ B).sigma S)) θL θR θ hist := by
  intro chains
  have present (i : ℕ) := (c.contains (w.letter i)).mono (sub i)
  have left := cut.query.mem_pointed (subset_union_left (s₂ := B)) present
  have right := cut.answer.mem_pointed (subset_union_right (s₁ := A)) present
  generalize pointed w h (fun e => (turn e).1) A _ = L at left ⊢
  generalize pointed w h (fun e => (turn e).2) B _ = R at right ⊢
  have queries (k : K) : #{e ∈ table hist σ | e.1 ∈ L k} ≤ chains.count (insert h A) S k := by
    refine w.card_le_count (fun x => turn (w.entry ω k x h)) fun e he => ?_
    obtain ⟨known, inside⟩ := mem_filter.1 he
    obtain ⟨x, eq⟩ := cut.onto ω k e.1
    obtain rfl : turn (w.entry ω k x h) = e := eq.trans (Prod.ext rfl (c.contains σ e known))
    exact ⟨x, rfl, (forall_mem_insert _ _ _).2 ⟨whole ▸ cut.known _ _ known, (left k x).1 inside⟩⟩
  have answers (k : K) : #(R k) ≤ chains.count B S k := by
    refine w.card_le_count (fun x => (turn (w.entry ω k x h)).2) fun v inside => ?_
    obtain ⟨x, eq⟩ := cut.onto ω k ((ω.perm σ).symm v)
    obtain rfl : (turn (w.entry ω k x h)).2 = v := by simp [eq]
    exact ⟨x, rfl, (right k x).1 inside⟩
  refine le_trans ?_ (sum_le_sum_of_subset (image_subset_iff.2 asked))
  rw [sum_image fun _ _ _ _ eq => cut.injective eq]
  refine sum_le_sum fun e _ => min_le_min le_rfl (card_le_card_of_injOn chains.key (fun f hf => ?_) fun f hf g hg eq => ?_)
  · obtain ⟨rfl, inside, fewL, fewR⟩ := (mem_filter.1 (mem_coe.1 hf)).2
    obtain ⟨inA, inB⟩ := forall_mem_union.1 inside
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, ⟨(left _ _).2 inA, (right _ _).2 inB⟩, (queries _).trans fewL,
      (answers _).trans fewR⟩)
  · exact chains.eq_of_key_of_entry h f g eq
      ((mem_filter.1 (mem_coe.1 hf)).2.1.trans (mem_filter.1 (mem_coe.1 hg)).2.1.symm)

/-- The sum in a union bound over all subsets. -/
theorem sum_powerset_pow_le {β : Type} (s : Finset β) {x : ℝ} (hx : 0 ≤ x) (small : #s * x ≤ 1) :
    ∑ T ∈ s.powerset, x ^ #T ≤ 3 :=
  calc ∑ T ∈ s.powerset, x ^ #T = (x + 1) ^ #s := by simpa using sum_pow_mul_eq_add_pow x 1 s
    _ ≤ Real.exp x ^ #s := pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp x) _
    _ ≤ Real.exp 1 := by rwa [← Real.exp_nat_mul, Real.exp_le_exp]
    _ ≤ 3 := Real.exp_one_lt_three.le

variable [Fintype ι] {n : ℕ} {D : QueryAlg (ι × Bool × X) X α} {budget : ι → ℕ}

/-- The union bound over all samples and thresholds. -/
theorem Cut.pr_predicted (cut : Cut w h σ turn A B) (hX : Fintype.card X = 2 ^ n) (hK : Fintype.card K ≤ 2 ^ n)
    (hD : Within D budget) (few : 4 * budget σ.1 ≤ 2 ^ n) (short : #(A ∪ B) ≤ 2 ^ n) (F : World ι X → Finset (X × X))
    (asked : ∀ ω, ∀ e ∈ F ω, turn e ∈ forward (history D ω) σ) :
    ((unif (World ι X)).pr fun ω => ¬(w.system ω (history D ω)).Unpredicted n h (F ω) A B) ≤ 3 / (2 ^ n) ^ 3 := by
  let entries : Finset (Σ _ : ℕ, X × X) := (A ∪ B).sigma fun _ => univ
  have size : #entries ≤ (2 ^ n) ^ 3 := by
    simp only [entries, card_sigma, sum_const, card_univ, Fintype.card_prod, hX, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ short).trans_eq (by ring)
  calc _ ≤ (unif (World ι X)).pr fun ω => ∃ T ∈ entries.powerset, ∃ θ ∈ Icc 1 (2 ^ n) ×ˢ Icc 1 (2 ^ n) ×ˢ Icc 1 (2 ^ n),
        2 * θ.1 * θ.2.1 + 3 * n * (#T + 2) * θ.2.2 < foretold σ (pointed w h (fun e => (turn e).1) A T)
          (pointed w h (fun e => (turn e).2) B T) θ.1 θ.2.1 θ.2.2 (history D ω) := by
        refine Law.pr_mono _ fun ω => not_imp_comm.1 fun none S sub whole θL hL θR hR θ hθ => ?_
        refine (cut.le_foretold (consistent_history D ω) (asked ω) sub whole θL θR θ).trans (not_lt.1 fun many => ?_)
        exact none ⟨(A ∪ B).sigma S, mem_powerset.2 fun e he => mem_sigma.2 ⟨(mem_sigma.1 he).1, mem_univ _⟩, (θL, θR, θ),
          mem_product.2 ⟨hL, mem_product.2 ⟨hR, hθ⟩⟩, by rwa [card_sigma]⟩
    _ ≤ ∑ T ∈ entries.powerset, (1 / (2 ^ n) ^ 3 : ℝ) ^ #T / (2 ^ n) ^ 3 := by
        refine (Law.pr_exists_mem_le _ _ _).trans (sum_le_sum fun T _ => ?_)
        refine (Law.pr_exists_mem_le_card_mul _ _ fun θ hθ => pr_foretold σ _ _ θ.1 θ.2.1 θ.2.2 hD (hX ▸ n.two_pow_pos)
          (hX ▸ few) (hX ▸ hK) (mem_Icc.1 (mem_product.1 (mem_product.1 hθ).2).2).1 _).trans_eq ?_
        simp only [card_product, Nat.card_Icc, Nat.add_sub_cancel, div_pow, one_pow]
        push_cast
        field_simp
        ring
    _ ≤ 3 / (2 ^ n) ^ 3 := by
        rw [← sum_div]
        refine div_le_div_of_nonneg_right (sum_powerset_pow_le _ (by positivity) ?_) (by positivity)
        rw [mul_one_div, div_le_one (by positivity)]
        exact_mod_cast size

/-- **Prediction** holds with high probability (Lemma 8.7). -/
theorem pr_not_prediction (w : Word ι K X) (hX : Fintype.card X = 2 ^ n) (hK : Fintype.card K ≤ 2 ^ n)
    (hD : Within D budget) (few : ∀ i, 4 * budget i ≤ 2 ^ n) {s h t : ℕ} (short : #(Ico s h ∪ Ioc h t) ≤ 2 ^ n) :
    ((unif (World ι X)).pr fun ω => ¬(w.system ω (history D ω)).Prediction n s h t) ≤ 6 / (2 ^ n) ^ 3 := by
  have ahead := (cut_forward w s h t).pr_predicted hX hK hD (few _) short (fun ω => forward (history D ω) (w.letter h))
    fun _ _ => id
  have back := (cut_backward w s h t).pr_predicted hX hK hD (few _) (by rwa [union_comm])
    (fun ω => table (history D ω) (w.letter h) \ forward (history D ω) (w.letter h))
    fun _ _ he => (mem_table_iff_forward.1 (mem_sdiff.1 he).1).resolve_left (mem_sdiff.1 he).2
  exact (Law.pr_le_add _ fun _ => not_and_or.1).trans ((add_le_add ahead back).trans_eq (by ring))

end OneKey.Events
