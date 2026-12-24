import NearLinearGoldreich.Rounds.AllRounds
import NearLinearGoldreich.Rounds.Placement
import NearLinearGoldreich.Rounds.Splitting
import Foundations.Prob.Independent

/-! # The errors (Section 9.5)

The points of a subcube with the free coordinates G₀ lie in different rows, so their errors are independent. Almost surely every
subcube has few errors, and then the errors split. Otherwise we leave them out. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich.Rounds
open Finset Function Pke Pke.Keys

/-- Independent events whose probabilities add up to at most 1/2 rarely occur more than τ times. -/
theorem pr_many_errors {X R Secret : Type} [Finite R] [Finite Secret] [Nonempty Secret] (cube : Finset X) (row : X → R)
    (error : X → Secret → F2) {δ : ℝ} (distinct : ∀ x ∈ cube, ∀ y ∈ cube, row x = row y → x = y)
    (rare : ∀ x, (unif Secret).pr (error x · = 1) ≤ δ) (small : #cube * δ ≤ 1 / 2) (τ : ℕ) :
    ((unif (R → Secret)).pr fun σ => τ < #{x ∈ cube | error x (σ (row x)) = 1}) ≤ 1 / 2 ^ (τ + 1) := by
  classical
  have bound := pr_lt_card_le (Ω := fun _ : cube => Secret) (E := fun x σ => error x σ = 1) univ τ
  rw [← law_restrict (e := fun x : cube => row x) fun x y same => Subtype.ext (distinct _ x.2 _ y.2 same), pr_law] at bound
  refine (Law.pr_mono _ fun σ many => lt_of_lt_of_le many ?_).trans (bound.trans ?_)
  · refine le_trans (card_le_card fun x hx => ?_) (card_image_le (f := Subtype.val))
    exact mem_image.2 ⟨⟨x, (mem_filter.1 hx).1⟩, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩, rfl⟩
  · rw [← one_div_pow]
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => Law.pr_nonneg ..)
      ((sum_le_card_nsmul _ _ δ fun (x : cube) _ => rare x).trans (by simpa using small)) _

/-- A shaped matrix gives a pseudorandom array that always splits. -/
theorem ShapedMatrix.exists_array {L : Layout} {ι A B : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Fintype B] {N Λ d₀ S n a u : ℕ} {ε δ : ℝ}
    (M : ShapedMatrix L ((A × B) × V N × V N) (univ : Finset ι) Λ d₀ N S ε δ) (P : Placement L ι N) {Y : Finset (Fin N)}
    {Θ : Submodule F2 (Table (Fin N))} (splits : ∀ g, HasShape univ Λ d₀ g → Splits Y Θ n fun (α : A) (β : B) x => g (P.entry (α, β) x))
    {G : Partitioned (Fin N)} (unused : Disjoint G.set P.used) (apart : Disjoint Y G.set) (thin : Thin G ≤ Θ)
    (entries : Fintype.card A * Fintype.card B ≤ 2 ^ a) (many : 16 * (u + a + #Y + 4) ≤ G.columns) (small : 2 ^ #G.set * δ ≤ 1 / 2) :
    ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (F : Ω → A → B → Table (Fin N)),
      Pseudorandom S ((2 ^ (a + N) : ℕ) * (1 / 2 ^ (2 ^ u + 1)) + ε) F ∧ ∀ ω, Splits Y Θ (n + 1) (F ω) := by
  let Ω := M.Pub × (FullRow L ι ((A × B) × V N × V N) → M.Secret)
  let array (ω : Ω) (α : A) (β : B) (x : V N) := M.Ξ ω (P.entry (α, β) x)
  let errors (ω : Ω) (α : A) (β : B) (x : V N) := M.error ω.1 (ω.2 (P.entry (α, β) x).2) (P.entry (α, β) x)
  let cube (o : V N) : Finset (V N) := {x | ∀ c ∉ G.set, x c = o c}
  let Bad (ω : Ω) := ∃ k : (A × B) × V N, 2 ^ u < #{x ∈ cube k.2 | errors ω k.1.1 k.1.2 x = 1}
  have inside {o x y : V N} (hx : x ∈ cube o) (hy : y ∈ cube o) (same : ∀ c ∈ G.set, x c = y c) : x = y := funext fun c =>
    if mem : c ∈ G.set then same c mem else ((mem_filter.1 hx).2 c mem).trans ((mem_filter.1 hy).2 c mem).symm
  have size (o : V N) : #(cube o) ≤ 2 ^ #G.set := by
    simpa using Fintype.card_le_of_injective (fun (x : cube o) (c : G.set) => x.1 c)
      fun x y same => Subtype.ext (inside x.2 y.2 fun c mem => congrFun same ⟨c, mem⟩)
  have rare : (unif Ω).pr Bad ≤ (2 ^ (a + N) : ℕ) * (1 / 2 ^ (2 ^ u + 1)) := by
    refine (Law.pr_exists_le_card_mul_const _ (p := 1 / 2 ^ (2 ^ u + 1)) fun k => ?_).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity))
    · refine (pr_unif_prod _).trans_le (Law.ex_le_const _ fun p => ?_)
      exact pr_many_errors (cube k.2) (fun x => (P.entry k.1 x).2) (fun x σ => M.error p σ (P.entry k.1 x))
        (fun x hx y hy same => inside hx hy fun c mem => Placement.eq_of_row same (disjoint_left.1 unused mem)) (fun x => M.rare p _)
        ((mul_le_mul_of_nonneg_right (by exact_mod_cast size k.2) ((Law.pr_nonneg ..).trans (M.rare p (P.entry k.1 0)))).trans small) _
    · rw [Fintype.card_prod, Fintype.card_prod, pow_add]
      exact Nat.mul_le_mul entries (by simp)
  have pseudorandom : Pseudorandom S ε array := (M.pseudorandom.restrict (Placement.entry_injective (P := P))).curry.curry
  refine ⟨Ω, inferInstance, inferInstance, fun ω => if Bad ω then array ω + errors ω else array ω, ?_, fun ω => ?_⟩
  · exact Indist.trans (Close.indist ((Close.of_bad (unif Ω) (f := fun ω => .pure (if Bad ω then array ω + errors ω else array ω))
      (g := fun ω => .pure (array ω)) (bad := Bad) fun ω good => by rw [ite_eq_right good]).mono rare)) pseudorandom
  have exact : Splits Y Θ n (array ω + errors ω) := splits _ (M.shape ω)
  beta_reduce
  by_cases bad : Bad ω
  · rw [ite_eq_left bad]
    exact exact.mono le_rfl n.le_succ
  · rw [ite_eq_right bad]
    refine (exact.add ((splits_of_few_ones (F := errors ω) apart entries many fun α β o => ?_).mono thin le_rfl)).congr
      fun α β => (LinearBits.add_add_cancel_right _ _).symm
    exact le_trans (card_le_card fun x hx => by simpa [cube] using hx) (not_lt.1 fun many => bad ⟨((α, β), o), many⟩)

end NearLinearGoldreich.Rounds
