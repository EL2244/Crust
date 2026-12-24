import OneWayHelp.Inverter.Value
import Shared.LinearAlgebra.Estimates

/-!
# Patterns

Section 12.1 of the paper. A new preimage uses added keys in some sessions. Its *pattern* lists these sessions in the
order in which the keys were added, and says for each whose key it is. A strategy that knows the pattern needs only one
action in each of them. Its earnings, summed over the patterns and divided by the prices of their actions, bound the
earnings of any strategy whatever.
-/

noncomputable section
namespace OneWayHelp

/-- Whose added key a preimage uses in a session. These are the paper's types A and B. -/
inductive Side
  | alice
  | bob
deriving DecidableEq

instance : Fintype Side := ⟨{.alice, .bob}, fun k => by cases k <;> simp⟩

theorem Side.sum (f : Side → ℝ) : ∑ k, f k = f .alice + f .bob := Finset.sum_pair (by decide)

/-- A list of sessions, each with a side. -/
abbrev Pattern (ι : Type) : Type := List (ι × Side)

variable {ι T : Type} {R A O : ι → Type}

/-- The reciprocal of the price of a pattern. -/
def Rules.weight (G : Rules R A O) (Γ : Pattern ι) : ℝ := (Γ.map fun p => (G.price p.1)⁻¹).prod

theorem Rules.weight_nonneg (G : Rules R A O) (Γ : Pattern ι) : 0 ≤ G.weight Γ :=
  List.prod_nonneg (List.forall_mem_map.2 fun p _ => inv_nonneg.2 (G.price_pos p.1).le)

section Counting
variable (ι) [Fintype ι]

/-- The patterns in which no session occurs twice. -/
def patterns : Finset (Pattern ι) :=
  Set.Finite.toFinset (s := {Γ : Pattern ι | (Γ.map Prod.fst).Nodup}) <|
    (List.finite_length_le (ι × Side) (Fintype.card ι)).subset fun Γ h => by simpa using List.Nodup.length_le_card h

variable {ι}

theorem mem_patterns {Γ : Pattern ι} : Γ ∈ patterns ι ↔ (Γ.map Prod.fst).Nodup := Set.Finite.mem_toFinset _

theorem nil_mem_patterns : [] ∈ patterns ι := mem_patterns.2 List.nodup_nil

/-- The paper's (12.2): a geometric series bounds the sum over all nonempty patterns. -/
theorem sum_patterns_le [DecidableEq ι] {x : ι × Side → ℝ} (hx : ∀ p, 0 ≤ x p) {ε : ℝ} (sum : ∑ p, x p ≤ ε)
    (small : ε ≤ 1 / 2) : ∑ Γ ∈ (patterns ι).erase [], (Γ.map x).prod ≤ 2 * ε := by
  have nonneg (Γ : Pattern ι) : 0 ≤ (Γ.map x).prod := List.prod_nonneg (List.forall_mem_map.2 fun p _ => hx p)
  have cover : (patterns ι).erase [] ⊆ (Finset.univ ×ˢ patterns ι).image fun p => p.1 :: p.2 := by
    rintro (_ | ⟨p, Γ⟩) h
    · simp at h
    · exact Finset.mem_image.2 ⟨(p, Γ), Finset.mem_product.2 ⟨Finset.mem_univ _,
        mem_patterns.2 (List.nodup_cons.1 (mem_patterns.1 (Finset.mem_of_mem_erase h))).2⟩, rfl⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun Γ : Pattern ι => (Γ.map x).prod) cover fun Γ _ _ => nonneg Γ
  rw [Finset.sum_image fun _ _ _ _ e => Prod.ext (List.cons.inj e).1 (List.cons.inj e).2, Finset.sum_product] at h
  simp only [List.map_cons, List.prod_cons, ← Finset.mul_sum, ← Finset.sum_mul] at h
  rw [← Finset.add_sum_erase (patterns ι) _ nil_mem_patterns, List.map_nil, List.prod_nil] at h
  have := Finset.sum_nonneg (s := (patterns ι).erase []) fun Γ _ => nonneg Γ
  nlinarith

end Counting

variable [DecidableEq ι] [Fintype T] [∀ σ, Finite (O σ)] [∀ σ, Nonempty (O σ)]
  (Q : Tickets R T) (new : ∀ σ, Side → A σ → O σ → Set (R σ))

/-- What a strategy earns from the preimages with the pattern `Γ` alone. It takes one action in each session of `Γ`, in
order and free of charge. In these sessions only the records that use the added key count. -/
def earns : Pattern ι → State R → ℝ
  | [], s => √(Q.count s)
  | p :: Γ, s => ⨆ a, (unif (O p.1)).ex fun o => earns Γ (Function.update s p.1 (new p.1 p.2 a o))

/-- What was available before in a session of the pattern does not matter. -/
theorem earns_congr_state {Γ : Pattern ι} {s s' : State R} (h : ∀ σ ∉ Γ.map Prod.fst, s σ = s' σ) :
    earns Q new Γ s = earns Q new Γ s' := by
  induction Γ generalizing s s' with
  | nil => exact congrArg _ (funext fun σ => h σ List.not_mem_nil)
  | cons p Γ ih =>
    refine congrArg iSup (funext fun a => Law.ex_congr _ fun o => ih fun σ hσ => ?_)
    by_cases e : σ = p.1
    · subst e; simp
    · simpa [e] using h σ fun mem => (List.mem_cons.1 mem).elim e hσ

theorem earns_update {Γ : Pattern ι} {σ : ι} (h : σ ∈ Γ.map Prod.fst) (s : State R) (V : Set (R σ)) :
    earns Q new Γ (Function.update s σ V) = earns Q new Γ s :=
  earns_congr_state Q new fun _ hτ => Function.update_of_ne (ne_of_mem_of_not_mem h hτ).symm ..

/-- Nor do the actions in the other sessions. -/
theorem earns_congr {new new' : ∀ σ, Side → A σ → O σ → Set (R σ)} {Γ : Pattern ι}
    (h : ∀ σ ∈ Γ.map Prod.fst, new σ = new' σ) : earns Q new Γ = earns Q new' Γ := by
  induction Γ with
  | nil => rfl
  | cons p Γ ih =>
    funext s
    simp only [earns, ih fun σ hσ => h σ (List.mem_cons_of_mem _ hσ), h p.1 List.mem_cons_self]

theorem earns_nonneg (Γ : Pattern ι) (s : State R) : 0 ≤ earns Q new Γ s := by
  induction Γ generalizing s with
  | nil => exact Real.sqrt_nonneg _
  | cons p Γ ih => exact Real.iSup_nonneg fun _ => Law.ex_nonneg _ _ fun _ => ih _

variable [∀ σ, Finite (A σ)]

theorem earns_mono (Γ : Pattern ι) : Monotone (earns Q new Γ) := by
  induction Γ with
  | nil => exact Real.sqrt_monotone.comp Q.count_mono
  | cons p Γ ih =>
    exact fun s s' h => Finite.ciSup_mono fun a => Law.ex_mono _ fun o =>
      ih (update_le_update_iff.2 ⟨le_rfl, fun σ _ => h σ⟩)

theorem le_earns_cons (σ : ι) (k : Side) (Γ : Pattern ι) (s : State R) (a : A σ) :
    ((unif (O σ)).ex fun o => earns Q new Γ (Function.update s σ (new σ k a o))) ≤ earns Q new ((σ, k) :: Γ) s :=
  Finite.le_ciSup (fun a => (unif (O σ)).ex fun o => earns Q new Γ (Function.update s σ (new σ k a o))) a

variable [∀ σ, Nonempty (A σ)]

/-- Like the square root, the earnings are subadditive in the records of each session. -/
theorem earns_le_add (Γ : Pattern ι) (s : State R) {σ : ι} {U V W : Set (R σ)} (h : W ⊆ U ∪ V) :
    earns Q new Γ (Function.update s σ W) ≤
      earns Q new Γ (Function.update s σ U) + earns Q new Γ (Function.update s σ V) := by
  by_cases mem : σ ∈ Γ.map Prod.fst
  · simpa only [earns_update Q new mem] using le_add_of_nonneg_right (earns_nonneg Q new Γ s)
  induction Γ generalizing s with
  | nil =>
    refine (Real.sqrt_le_sqrt (Q.total_le_add fun t ht => ?_)).trans (Real.sqrt_add_le _ _)
    simp only [Tickets.Valid, Function.forall_update_iff s fun τ V => Q.record t τ ∈ V] at ht ⊢
    exact Or.imp (⟨·, ht.2⟩) (⟨·, ht.2⟩) (h ht.1)
  | cons p Γ ih =>
    rw [List.map_cons, List.mem_cons, not_or] at mem
    refine ciSup_le fun a => le_trans ?_
      (add_le_add (le_earns_cons Q new p.1 p.2 Γ _ a) (le_earns_cons Q new p.1 p.2 Γ _ a))
    simp only [← Law.ex_add, Function.update_comm mem.1]
    exact Law.ex_mono _ fun o => ih _ mem.2

variable [Fintype ι] (G : Rules R A O)

/-- **No strategy beats the sum over the patterns.** What an action in `σ` adds to the term of `Γ` is, on average, no
more than its price times the terms of the two patterns that begin with `σ` and go on with `Γ`. -/
theorem Rules.value_le_sum_patterns (sides : ∀ σ a o, G.new σ a o ⊆ new σ .alice a o ∪ new σ .bob a o) (s : State R) :
    G.value Q s ≤ ∑ Γ ∈ patterns ι, G.weight Γ * earns Q new Γ s := by
  let term (s : State R) (Γ : Pattern ι) : ℝ := G.weight Γ * earns Q new Γ s
  have nonneg (s Γ) : 0 ≤ term s Γ := mul_nonneg (G.weight_nonneg Γ) (earns_nonneg Q new Γ s)
  refine IsBound.value_le (Φ := fun s => ∑ Γ ∈ patterns ι, term s Γ) ⟨fun s => ?_, fun s σ a => ?_⟩ s
  · exact le_of_eq_of_le (by simp [term, weight, earns]) (Finset.single_le_sum (fun Γ _ => nonneg s Γ) nil_mem_patterns)
  have step (Γ : Pattern ι) : ((unif (O σ)).ex fun o => term (State.add s σ (G.new σ a o)) Γ) ≤
      term s Γ + G.price σ * if σ ∉ Γ.map Prod.fst then ∑ k, term s ((σ, k) :: Γ) else 0 := by
    by_cases mem : σ ∈ Γ.map Prod.fst
    · simp only [term, State.add, earns_update Q new mem, Law.ex_const, ite_eq_right (not_not.2 mem), mul_zero, add_zero,
        le_refl]
    have split (o : O σ) := (earns_le_add Q new Γ s (subset_refl (s σ ∪ G.new σ a o))).trans
      (add_le_add le_rfl (earns_le_add Q new Γ s (sides σ a o)))
    have h := Law.ex_mono (unif (O σ)) split
    simp only [Law.ex_add, Law.ex_const, Function.update_eq_self] at h
    rw [ite_eq_left mem, Side.sum, Law.ex_const_mul]
    refine (mul_le_mul_of_nonneg_left (h.trans (add_le_add le_rfl (add_le_add (le_earns_cons Q new σ .alice Γ s a)
      (le_earns_cons Q new σ .bob Γ s a)))) (G.weight_nonneg Γ)).trans_eq ?_
    have := (G.price_pos σ).ne'
    simp only [term, weight, List.map_cons, List.prod_cons]
    field_simp
  have longer : ∑ Γ ∈ patterns ι, (if σ ∉ Γ.map Prod.fst then ∑ k, term s ((σ, k) :: Γ) else 0) ≤
      ∑ Γ ∈ patterns ι, term s Γ := by
    rw [← Finset.sum_filter, ← Finset.sum_product', ← Finset.sum_image (f := term s)
      (g := fun p : Pattern ι × Side => (σ, p.2) :: p.1)
      fun _ _ _ _ e => Prod.ext (List.cons.inj e).2 (Prod.mk.inj (List.cons.inj e).1).2]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 fun p hp => ?_) fun Γ _ _ => nonneg s Γ
    have := Finset.mem_filter.1 (Finset.mem_product.1 hp).1
    exact mem_patterns.2 (List.nodup_cons.2 ⟨this.2, mem_patterns.1 this.1⟩)
  have total := Finset.sum_le_sum (s := patterns ι) fun Γ _ => step Γ
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Law.ex_sum] at total
  have η0 := (G.price_pos σ).le
  have grown := total.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left longer η0))
  refine (mul_le_mul_of_nonneg_left grown (G.one_sub_price_pos σ).le).trans ?_
  nlinarith [mul_nonneg (mul_nonneg η0 η0) (Finset.sum_nonneg (s := patterns ι) fun Γ _ => nonneg s Γ)]

end OneWayHelp
