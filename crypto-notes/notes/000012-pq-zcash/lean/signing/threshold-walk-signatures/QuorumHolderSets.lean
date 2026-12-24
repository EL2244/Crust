import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
open Finset
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Seeds
variable {P : Type*} [Fintype P] [DecidableEq P]
/- A seed is named by its holder set S with |S| = n - t + 1, written |S| + t = n + 1. -/

theorem quorum_holds_all (t : ℕ) (S Q : Finset P) (hS : S.card + t = Fintype.card P + 1)
    (hQ : t ≤ Q.card) : ∃ p ∈ Q, p ∈ S := by
  by_contra c
  have d : Disjoint Q S := disjoint_left.2 fun p a b => c ⟨p, a, b⟩
  have := card_le_univ (Q ∪ S)
  rw [card_union_of_disjoint d] at this; omega

theorem misses_exactly_one (t : ℕ) (C : Finset P) (hC : C.card + 1 = t) :
    ∃! S : Finset P, S.card + t = Fintype.card P + 1 ∧ Disjoint C S := by
  have e := card_add_card_compl C
  refine ⟨Cᶜ, ⟨by omega, disjoint_compl_right⟩, fun S ⟨a, b⟩ => ?_⟩
  exact eq_of_subset_of_card_le (subset_compl_iff_disjoint_left.2 b) (by omega)

theorem honest_holder (t : ℕ) (S C : Finset P) (hS : S.card + t = Fintype.card P + 1)
    (hC : C.card < t) (hn : 2 * t ≤ Fintype.card P + 1) : ∃ p ∈ S, p ∉ C := by
  by_contra c
  have : S ⊆ C := fun p hp => by by_contra d; exact c ⟨p, hp, d⟩
  have := card_le_card this; omega

/-- a holder set that every t-set meets and that a (t-1)-set C misses is the complement of C -/
lemma eq_compl (t : ℕ) (S C : Finset P) (hC : C.card + 1 = t)
    (live : ∀ Q : Finset P, Q.card = t → ¬ Disjoint Q S) (d : Disjoint C S) : S = Cᶜ := by
  refine subset_antisymm (subset_compl_iff_disjoint_left.2 d) fun p hp => ?_
  by_contra c
  exact live (insert p C) (by rw [card_insert_of_notMem (mem_compl.1 hp), hC]) (disjoint_insert_left.2 ⟨c, d⟩)

/-- Proposition 12, first claim: a family of holder sets that every t-set meets, and such that every (t-1)-set
misses some member, has at least C(n, t-1) members -/
theorem family_lower_bound (t : ℕ) (ht : 1 ≤ t) (F : Finset (Finset P))
    (live : ∀ S ∈ F, ∀ Q : Finset P, Q.card = t → ¬ Disjoint Q S)
    (safe : ∀ C : Finset P, C.card = t - 1 → ∃ S ∈ F, Disjoint C S) :
    (Fintype.card P).choose (t - 1) ≤ F.card := by
  rw [← card_univ, ← card_powersetCard]
  refine card_le_card_of_injOn (fun C => Cᶜ) (fun C hC => ?_) (fun a _ b _ e => compl_injective e)
  have hC : C.card = t - 1 := (mem_powersetCard.1 (mem_coe.1 hC)).2
  obtain ⟨S, hS, d⟩ := safe C hC
  rw [eq_compl t S C (by omega) (live S hS) d] at hS; exact mem_coe.2 hS

/-- Proposition 12, second claim: if also every holder set has a member outside every (t-1)-set, then n ≥ 2t - 1 -/
theorem honest_majority (t : ℕ) (ht : 1 ≤ t) (hn : t ≤ Fintype.card P) (F : Finset (Finset P))
    (live : ∀ S ∈ F, ∀ Q : Finset P, Q.card = t → ¬ Disjoint Q S)
    (safe : ∀ C : Finset P, C.card = t - 1 → ∃ S ∈ F, Disjoint C S)
    (checked : ∀ S ∈ F, ∀ C : Finset P, C.card = t - 1 → ∃ p ∈ S, p ∉ C) :
    2 * t - 1 ≤ Fintype.card P := by
  obtain ⟨C, -, hC⟩ := exists_subset_card_eq (s := (univ : Finset P)) (n := t - 1) (by rw [card_univ]; omega)
  obtain ⟨S, hS, d⟩ := safe C hC
  have e := card_add_card_compl C
  rw [← eq_compl t S C (by omega) (live S hS) d] at e
  by_contra c
  obtain ⟨D, hD, -, hD'⟩ := exists_subsuperset_card_eq (subset_univ S) (n := t - 1) (by omega) (by rw [card_univ]; omega)
  obtain ⟨p, hp, hp'⟩ := checked S hS D hD'
  exact hp' (hD hp)
end Seeds

namespace Coin
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}

/-- evaluation of the polynomial with d coefficients f -/
def ev (f : Fin d → F) (z : F) : F := ∑ i, f i * z ^ (i : ℕ)

/-- d-wise independence: coefficients ↦ values at d distinct points is a bijection, so uniform
coefficients give uniform independent values -/
theorem ev_bijective (z : Fin d → F) (hz : Function.Injective z) :
    Function.Bijective fun (f : Fin d → F) (l : Fin d) => ev f (z l) := by
  refine Finite.injective_iff_bijective.1 fun f f' e => ?_
  have := Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero (v := f - f') hz (fun l => by
    have := congrFun e l
    simp only [ev] at this
    simp [sub_mul, sum_sub_distrib, this])
  exact sub_eq_zero.1 this

/-- MAC correctness with the polynomial Γ = b + Δ f + e -/
theorem mac_correct (b f e : Fin d → F) (Δ z : F) :
    ev (fun i => b i + Δ * f i + e i) z - ev e z = ev b z + Δ * ev f z := by
  simp only [ev, add_mul, sum_add_distrib, mul_sum, mul_assoc]; ring

lemma ev_mac (b f : Fin d → F) (Δ z : F) :
    ev (fun i => b i + Δ * f i) z = ev b z + Δ * ev f z := by
  simp only [ev, add_mul, sum_add_distrib, mul_sum, mul_assoc]

open Classical in
/-- Attempts chosen all at once. The forger knows f and the whole MAC polynomial m = b + Δ f. Any
strategy A giving, from m, attempts (z, ρ, τ) indexed by T wins some attempt (ρ ≠ f(z) and
τ = b(z) + Δ ρ) on at most |T|·|F|^d of the |F|^(d+1) pairs (Δ, b). -/
theorem mac_forge {T : Type*} [Fintype T] (f : Fin d → F) (A : (Fin d → F) → T → F × F × F) :
    (univ.filter fun k : F × (Fin d → F) => ∃ l,
        (A (fun i => k.2 i + k.1 * f i) l).2.1 ≠ ev f (A (fun i => k.2 i + k.1 * f i) l).1 ∧
        (A (fun i => k.2 i + k.1 * f i) l).2.2 = ev k.2 (A (fun i => k.2 i + k.1 * f i) l).1
          + k.1 * (A (fun i => k.2 i + k.1 * f i) l).2.1).card
      ≤ Fintype.card T * Fintype.card F ^ d := by
  let δ : T × (Fin d → F) → F := fun u =>
    ((A u.2 u.1).2.2 - ev u.2 (A u.2 u.1).1) / ((A u.2 u.1).2.1 - ev f (A u.2 u.1).1)
  let g : T × (Fin d → F) → F × (Fin d → F) := fun u => (δ u, fun i => u.2 i - δ u * f i)
  have hc : (univ : Finset (T × (Fin d → F))).card = Fintype.card T * Fintype.card F ^ d := by simp
  rw [← hc]
  refine le_trans (card_le_card ?_) (card_image_le (f := g))
  intro k hk
  obtain ⟨l, h1, h2⟩ := (mem_filter.1 hk).2
  refine mem_image.2 ⟨(l, fun i => k.2 i + k.1 * f i), mem_univ _, ?_⟩
  have e : δ (l, fun i => k.2 i + k.1 * f i) = k.1 := by
    simp only [δ]
    rw [div_eq_iff (sub_ne_zero.2 h1), ev_mac, h2]; ring
  refine Prod.ext e (funext fun i => ?_)
  simp only [g, e]; ring

/-- the check of Respond on an attempt (z, ρ, γ) -/
def check (b : Fin d → F) (Δ : F) (a : F × F × F) : Bool := decide (a.2.2 = ev b a.1 + Δ * a.2.1)

/-- the answers, newest first, to the first n attempts of an adaptive strategy -/
def answers {X Y : Type*} (A : List Y → X) (ans : X → Y) : ℕ → List Y
  | 0 => []
  | n + 1 => ans (A (answers A ans n)) :: answers A ans n

/-- the polynomial that Deal outputs -/
def deal (b f e : Fin d → F) (Δ : F) : Fin d → F := fun i => b i + Δ * f i + e i

/-- An honest share, with γ = Γ(z) - e(z), passes the check. -/
theorem check_honest (b f e : Fin d → F) (Δ z : F) :
    check b Δ (z, ev f z, ev (deal b f e Δ) z - ev e z) = true := decide_eq_true (mac_correct b f e Δ z)

/-- One of the first V attempts of A, which sees Γ and the outcomes of the earlier checks, passes with ρ ≠ f(z)
under the key k = (Δ, b). -/
def Forges (f e : Fin d → F) (V : ℕ) (A : (Fin d → F) → List Bool → F × F × F) (k : F × (Fin d → F)) : Prop :=
  ∃ l < V, let a := A (deal k.2 f e k.1) (answers (A (deal k.2 f e k.1)) (check k.2 k.1) l)
    a.2.1 ≠ ev f a.1 ∧ check k.2 k.1 a = true

open Classical in
/-- Lemma 9, Mac. The forger knows f and e, sees Γ, and chooses each attempt from Γ and the outcomes of the earlier
checks. One of its first V attempts passes with ρ ≠ f(z) on at most V·|F|^d of the |F|^(d+1) keys (Δ, b). -/
theorem mac_forge_adaptive (f e : Fin d → F) (V : ℕ) (A : (Fin d → F) → List Bool → F × F × F) :
    (univ.filter (Forges f e V A)).card ≤ V * Fintype.card F ^ d := by
  let ideal : (Fin d → F) → F × F × F → Bool := fun m a => decide (a.2.1 = ev f a.1 ∧ a.2.2 = ev m a.1)
  let B : (Fin d → F) → Fin V → F × F × F := fun m l =>
    A (fun i => m i + e i) (answers (A fun i => m i + e i) (ideal m) l)
  refine le_trans (card_le_card fun k hk => ?_) ((mac_forge f B).trans (by rw [Fintype.card_fin]))
  have ex : ∃ l < V, _ := (mem_filter.1 hk).2
  let m : Fin d → F := fun i => k.2 i + k.1 * f i
  have first := Nat.find_spec ex
  have same : ∀ n ≤ Nat.find ex, answers (A (deal k.2 f e k.1)) (check k.2 k.1) n
      = answers (A (deal k.2 f e k.1)) (ideal m) n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have no := Nat.find_min ex (show n < Nat.find ex by omega)
      have e1 := ih (by omega)
      simp only [answers, ← e1]
      congr 1
      generalize A (deal k.2 f e k.1) (answers (A (deal k.2 f e k.1)) (check k.2 k.1) n) = a at no ⊢
      by_cases h : a.2.1 = ev f a.1
      · simp only [check, ideal, m, ev_mac, h, true_and]
      · have : ¬ check k.2 k.1 a = true := fun c => no ⟨by omega, h, c⟩
        simp only [ideal, h, false_and, decide_false]; simpa using this
  simp only [mem_filter, mem_univ, true_and]
  refine ⟨⟨Nat.find ex, first.1⟩, ?_⟩
  have h := first.2
  rw [same _ le_rfl] at h
  exact ⟨h.1, of_decide_eq_true h.2⟩

lemma answers_length {X Y : Type*} (A : List Y → X) (ans : X → Y) : ∀ n, (answers A ans n).length = n
  | 0 => rfl
  | n + 1 => by rw [answers, List.length_cons, answers_length A ans n]

lemma exists_points (n : ℕ) (h : n ≤ Fintype.card F) : ∃ c : ℕ → F, Function.Injective fun l : Fin n => c l := by
  obtain ⟨c⟩ : Nonempty (Fin n ↪ F) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨fun l => if h : l < n then c ⟨l, h⟩ else 0, fun i j e => c.injective (by simpa using e)⟩

open Classical in
/-- The bound is met: a forger that guesses V different values of Δ wins on exactly V·|F|^d keys. -/
theorem mac_forge_tight (f e : Fin d → F) (V : ℕ) (hV : V ≤ Fintype.card F) :
    ∃ A, (univ.filter (Forges f e V A)).card = V * Fintype.card F ^ d := by
  obtain ⟨c, hc⟩ := exists_points V hV
  refine ⟨fun Γ o => (0, ev f 0 + 1, ev Γ 0 - ev e 0 + c o.length), ?_⟩
  have : univ.filter (Forges f e V fun Γ o => (0, ev f 0 + 1, ev Γ 0 - ev e 0 + c o.length))
      = (univ.image fun l : Fin V => c l) ×ˢ univ := by
    ext k
    have m : ev (deal k.2 f e k.1) 0 - ev e 0 = _ := mac_correct k.2 f e k.1 0
    simp only [Forges, check, answers_length, m, mem_filter, mem_univ, true_and, mem_product, mem_image, and_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨l, hl, -, h⟩; exact ⟨⟨l, hl⟩, by linear_combination h⟩
    · rintro ⟨l, h⟩; exact ⟨l, l.2, by simp, by linear_combination h⟩
  rw [this, card_product, card_image_of_injective _ hc]; simp

/-- The predictor A, G sees Γ, obtains (f(z), e(z)) at n distinct points, each chosen by A from Γ and the earlier
answers, and G names the value of f at the further point that A chooses. Here k = (f, e). -/
def Predicts (n : ℕ) (b : Fin d → F) (Δ : F) (A G : (Fin d → F) → List (F × F) → F)
    (k : (Fin d → F) × (Fin d → F)) : Prop :=
  let Γ := deal b k.1 k.2 Δ
  let seen := answers (A Γ) fun z => (ev k.1 z, ev k.2 z)
  Function.Injective (fun l : Fin (n + 1) => A Γ (seen l)) ∧ G Γ (seen n) = ev k.1 (A Γ (seen n))

/-- Without the mask e, and with Δ ≠ 0, some predictor is right for every f. -/
theorem share_without_mask {δ : ℕ} (hδ : δ + 1 ≤ Fintype.card F) (b : Fin (δ + 1) → F) (Δ : F) (h : Δ ≠ 0) :
    ∃ A G, ∀ f, Predicts δ b Δ A G (f, 0) := by
  obtain ⟨c, hc⟩ := exists_points (δ + 1) hδ
  refine ⟨fun _ o => c o.length, fun Γ o => (ev Γ (c o.length) - ev b (c o.length)) / Δ, fun f => ?_⟩
  simp only [Predicts, answers_length]
  refine ⟨hc, ?_⟩
  have m : ev (deal b f 0 Δ) (c δ) - ev 0 (c δ) = _ := mac_correct b f 0 Δ (c δ)
  rw [show ev (0 : Fin (δ + 1) → F) (c δ) = 0 by simp [ev]] at m
  rw [div_eq_iff h]; linear_combination m

open Classical in
/-- With one value more than the degree allows, some predictor is right for every f and e. -/
theorem share_past_cap (hd : d + 1 ≤ Fintype.card F) (b : Fin d → F) (Δ : F) : ∃ A G, ∀ k, Predicts d b Δ A G k := by
  obtain ⟨c, hc⟩ := exists_points (d + 1) hd
  let run : (Fin d → F) × (Fin d → F) → ℕ → List (F × F) := fun k =>
    answers (fun o => c o.length) fun z => (ev k.1 z, ev k.2 z)
  have back : ∀ k k' n, run k n = run k' n → ∀ l < n, ev k.1 (c l) = ev k'.1 (c l) := fun k k' n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro h l hl
      simp only [run, answers, answers_length, List.cons.injEq, Prod.mk.injEq] at h
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
      exacts [ih h.2 l hl, h.1.1]
  refine ⟨fun _ o => c o.length, fun _ o => if h : ∃ k, run k d = o then ev h.choose.1 (c d) else 0, fun k => ?_⟩
  simp only [Predicts, answers_length]
  have ex : ∃ k', run k' d = run k d := ⟨k, rfl⟩
  refine ⟨hc, (dif_pos ex).trans (congrArg (ev · (c d)) ?_)⟩
  exact (ev_bijective (fun l : Fin d => c l) fun i j e => Fin.castSucc_injective _ (hc e)).1
    (funext fun l => back _ _ d ex.choose_spec l l.2)

open Classical in
/-- Lemma 9, Pre. The predictor knows b and Δ, sees Γ, and obtains (f(z), e(z)) at δ distinct points, each chosen from
Γ and the earlier answers. It then names a further point, A Γ of the δ answers, and a value. The value is f at that point
on at most |F|^(2δ+1) of the |F|^(2δ+2) pairs (f, e). -/
theorem share_unpredictable {δ : ℕ} (b : Fin (δ + 1) → F) (Δ : F) (A G : (Fin (δ + 1) → F) → List (F × F) → F) :
    (univ.filter (Predicts δ b Δ A G)).card ≤ Fintype.card F ^ (2 * δ + 1) := by
  have hc : (univ : Finset ((Fin (δ + 1) → F) × (Fin δ → F))).card = Fintype.card F ^ (2 * δ + 1) := by
    simp only [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; ring
  rw [← hc]
  refine card_le_card_of_injOn (fun k => (deal b k.1 k.2 Δ, fun l : Fin δ =>
    ev k.1 (A (deal b k.1 k.2 Δ) (answers (A (deal b k.1 k.2 Δ)) (fun z => (ev k.1 z, ev k.2 z)) l))))
    (fun _ _ => mem_coe.2 (mem_univ _)) ?_
  rintro ⟨f, e⟩ h ⟨f', e'⟩ h' eq
  obtain ⟨inj, win⟩ := (mem_filter.1 (mem_coe.1 h)).2
  obtain ⟨-, win'⟩ := (mem_filter.1 (mem_coe.1 h')).2
  obtain ⟨eΓ, eρ⟩ := Prod.mk.inj eq
  simp only at eΓ eρ inj win win'
  rw [← eΓ] at eρ win'
  have mask : ∀ z, ev f z = ev f' z → ev e z = ev e' z := fun z hz => by
    have h1 := mac_correct b f e Δ z
    have h2 := mac_correct b f' e' Δ z
    have h3 : ev (deal b f e Δ) z = ev (deal b f' e' Δ) z := by rw [eΓ]
    unfold deal at h3
    linear_combination h2 - h1 + h3 - Δ * hz
  generalize deal b f e Δ = Γ at eρ inj win win'
  have same : ∀ n ≤ δ, answers (A Γ) (fun z => (ev f z, ev e z)) n = answers (A Γ) (fun z => (ev f' z, ev e' z)) n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have e1 := ih (by omega)
      have e2 := congrFun eρ ⟨n, by omega⟩
      simp only [← e1] at e2
      simp only [answers, ← e1, e2, mask _ e2]
  have ef : f = f' := (ev_bijective _ inj).1 (funext fun l => by
    rcases Nat.lt_or_ge l δ with hl | hl
    · have e2 := congrFun eρ ⟨l, hl⟩
      simp only [← same l hl.le] at e2; exact e2
    · have : (l : ℕ) = δ := by omega
      simp only [this]; rw [← win, ← same δ le_rfl] at *; exact win')
  subst ef
  exact Prod.ext rfl (funext fun i => add_left_cancel (congrFun eΓ i))
end Coin

#print axioms Seeds.quorum_holds_all
#print axioms Seeds.misses_exactly_one
#print axioms Seeds.honest_holder
#print axioms Seeds.family_lower_bound
#print axioms Seeds.honest_majority
#print axioms Coin.check_honest
#print axioms Coin.mac_forge_adaptive
#print axioms Coin.mac_forge_tight
#print axioms Coin.share_unpredictable
#print axioms Coin.share_without_mask
#print axioms Coin.share_past_cap
