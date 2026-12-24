import Foundations.Prob.Part

/-! # Few of some independent points are hit

Each point, and each thing that may hit a point, is a function of one coin. Whether a point is hit thus depends on all the
coins. But if many points are hit, then many are hit from an earlier coin or many are hit from a later one. In the first
case we toss the coins in order, and in the second case in reverse. -/

noncomputable section
namespace ManyRounds.Freshness
open Pke Finset Function Classical

variable {ι κ A : Type}

def AtLeast (n : ℕ) (E : κ → Prop) : Prop := ∃ S : Finset κ, n ≤ #S ∧ ∀ k ∈ S, E k

theorem AtLeast.split {a b : ℕ} {E F G : κ → Prop} (h : AtLeast (a + b) E) (either : ∀ k, E k → F k ∨ G k) :
    AtLeast a F ∨ AtLeast b G := by
  obtain ⟨S, card, all⟩ := h
  have := card_filter_add_card_filter_not (s := S) F
  by_cases many : a ≤ #(S.filter F)
  · exact .inl ⟨_, many, fun k hk => (mem_filter.1 hk).2⟩
  · exact .inr ⟨S.filter fun k => ¬F k, by omega, fun k hk =>
      (either k (all k (mem_filter.1 hk).1)).resolve_left (mem_filter.1 hk).2⟩

variable [Fintype ι] [Fintype κ] [Finite A] [Nonempty A]

/-- Each event `B k` has a coin of its own, which does not affect the events of lower or equal rank. Whatever the other
coins show, the event has probability at most p. -/
structure SuccessivelyRare [DecidableEq ι] (B : κ → (ι → A) → Prop) (coin : κ → ι) (rank : κ → ℤ) (p : ℝ) : Prop where
  nonneg : 0 ≤ p
  earlier : ∀ k k', k ≠ k' → rank k ≤ rank k' → ∀ ω a, B k (update ω (coin k') a) → B k ω
  rare : ∀ k ω, (unif A).pr (fun a => B k (update ω (coin k) a)) ≤ p

namespace SuccessivelyRare
variable [DecidableEq ι] {B : κ → (ι → A) → Prop} {coin : κ → ι} {rank : κ → ℤ} {p : ℝ}

omit [Fintype κ] in
theorem pr_forall (h : SuccessivelyRare B coin rank p) (S : Finset κ) :
    (unif (ι → A)).pr (fun ω => ∀ k ∈ S, B k ω) ≤ p ^ #S := by
  refine Finset.induction_on_max_value rank S ((Law.pr_le_one _ _).trans (by simp)) fun k S new last ih => ?_
  rw [card_insert_of_notMem new, pow_succ']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ih h.nonneg)
  conv => lhs; rw [← law_update (K := fun _ : ι => A) (coin k), pr_law, pr_unif_prod]
  rw [Law.pr_eq (unif (ι → A)), ← Law.ex_const_mul]
  refine Law.ex_mono _ fun ω => ?_
  split
  · rw [mul_one]
    exact (Law.pr_mono _ fun a all => all k (mem_insert_self _ _)).trans (h.rare k ω)
  · next none =>
    refine (Law.pr_mono _ (E' := fun _ => False) fun a all => none fun k' hk' => ?_).trans (by simp [Law.pr])
    exact h.earlier k' k (fun same => new (same ▸ hk')) (last k' hk') ω a (all k' (mem_insert_of_mem hk'))

theorem pr_atLeast (h : SuccessivelyRare B coin rank p) (n : ℕ) :
    (unif (ι → A)).pr (fun ω => AtLeast n (B · ω)) ≤ (Fintype.card κ * p) ^ n := by
  refine (Law.pr_mono _ (E' := fun ω => ∃ f : Fin n → κ, Injective f ∧ ∀ k ∈ univ.image f, B k ω) ?_).trans
    ((Law.pr_exists_le_card_mul_const _ (p := p ^ n) fun f => ?_).trans (by simp [mul_pow]))
  · rintro ω ⟨S, card, all⟩
    obtain ⟨e⟩ : Nonempty (Fin n ↪ S) := Function.Embedding.nonempty_of_card_le (by simpa using card)
    refine ⟨fun i => (e i).1, Subtype.val_injective.comp e.injective, fun k hk => ?_⟩
    obtain ⟨i, -, rfl⟩ := mem_image.1 hk
    exact all _ (e i).2
  · by_cases inj : Injective f
    · refine (Law.pr_mono _ fun _ => And.right).trans ((h.pr_forall _).trans ?_)
      rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]
    · simpa [Law.pr, inj] using pow_nonneg h.nonneg n

end SuccessivelyRare

section
variable {U Y : Type} [Fintype U] (coin : κ → ι) (point : A → Y) (owner : U → Option ι) (shot : U → (ι → A) → Y)

/-- Let each point have its own coin and take no value with probability above p. Let each shot depend only on the coin of
its owner, if it has one. Then it is unlikely that 2n points are hit by shots that their coins don't own. -/
theorem pr_many_hits {p : ℝ} (nonneg : 0 ≤ p) (distinct : Injective coin)
    (spread : ∀ y, (unif A).pr (fun a => y = point a) ≤ p)
    (own : ∀ υ ω ω', (∀ i, owner υ = some i → ω i = ω' i) → shot υ ω = shot υ ω') (n : ℕ) :
    (unif (ι → A)).pr (fun ω => AtLeast (n + n) fun k => ∃ υ, owner υ ≠ some (coin k) ∧ shot υ ω = point (ω (coin k))) ≤
      2 * (Fintype.card κ * (Fintype.card U * p)) ^ n := by
  have unmoved {υ : U} {i : ι} (ne : owner υ ≠ some i) (ω : ι → A) (a : A) : shot υ (update ω i a) = shot υ ω :=
    own _ _ _ fun i' hi => update_of_ne (fun same => ne (hi.trans (congrArg some same))) _ _
  have inOrder (rank : Option ι → ℤ) : SuccessivelyRare
      (fun k ω => ∃ υ, rank (owner υ) < rank (some (coin k)) ∧ shot υ ω = point (ω (coin k)))
      coin (fun k => rank (some (coin k))) (Fintype.card U * p) := by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) nonneg, ?_, fun k ω => Law.pr_exists_le_card_mul_const _ fun υ => ?_⟩
    · rintro k k' ne le ω a ⟨υ, lt, hit⟩
      rw [unmoved (fun same => by rw [same] at lt; omega), update_of_ne (distinct.ne ne)] at hit
      exact ⟨υ, lt, hit⟩
    · refine (Law.pr_mono _ fun a ⟨lt, hit⟩ => ?_).trans (spread (shot υ ω))
      rwa [unmoved (fun same => by rw [same] at lt; omega), update_self] at hit
  let number := Fintype.equivFin (Option ι)
  rw [two_mul]
  refine le_trans (Law.pr_mono _ fun ω many => many.split ?_) ((Law.pr_or_le _ _ _).trans
    (add_le_add ((inOrder fun i => (number i).val).pr_atLeast n) ((inOrder fun i => -(number i).val).pr_atLeast n)))
  rintro k ⟨υ, ne, hit⟩
  rcases Nat.lt_or_gt_of_ne (fun same => ne (number.injective (Fin.ext same))) with lt | lt
  · exact .inl ⟨υ, by omega, hit⟩
  · exact .inr ⟨υ, by omega, hit⟩

end

end ManyRounds.Freshness
