import ShortCollisions.Statements
import ShortCollisions.Attack.DisjointChains
import ShortCollisions.Attack.Knowing
import ShortCollisions.Attack.Tries
import Shared.LinearAlgebra.Logb

/-!
# The two known ways to invert one of many images

Exhaustive search succeeds with probability about `D T / N`. The attack of Biryukov and Shamir stores the ends of about `S` chains of
`√T` steps, and follows each of `√T` images for that many steps. It succeeds with probability about `S T / N`.
-/

noncomputable section
namespace ShortCollisions
open Real Fintype Cryptography

namespace Attack

variable {N S T D : ℕ} [NeZero N]

/-- It is enough to compute candidates, with their images, of which one is right. -/
theorem le_advantage_of_candidates {Z ι : Type} [Fintype Z] [Nonempty Z] [Fintype ι] [Nonempty ι] {n k : ℕ} (le : k ≤ D)
    (stored : (Fin N → Fin N) → Z) (fits : card Z ≤ 2 ^ S) (candidate : Z → (Fin D → Fin N) → ι → (Fin N → Fin N) → Fin N)
    (queries : ∀ z y i, HasQueries (candidate z y i) n) (time : card ι * (n + 1) ≤ T) (covered : (Fin N → Fin N) → Finset (Fin N))
    (right : ∀ f (x : Fin D → Fin N) d, x (Fin.castLE le d) ∈ covered f →
      ∃ i, candidate (stored f) (fun d => f (x d)) i f = x (Fin.castLE le d)) :
    ((unif (Fin N → Fin N)).ex fun f => min 1 (k * ((covered f).card / N : ℝ)) / 2) ≤ (inversionGame N N D).advantage S T := by
  let pick (y : Fin D → Fin N) (tried : ι → Fin N × Fin N) := (tried (Classical.epsilon fun i => ∃ d, (tried i).2 = y d)).1
  refine le_trans (Law.ex_mono _ fun f => ?_) ((inversionGame N N D).le_advantage stored fits
    (fun z y f => pick y fun i => (candidate z y i f, f (candidate z y i f))) fun z y =>
      ((HasQueries.pi fun i => (queries z y i).bind fun x => (HasQueries.query x).map (x, ·)).map (pick y)).mono time)
  refine le_trans (by simpa using le_pr_some_mem le (covered f)) (Law.pr_mono (unif (Fin D → Fin N))
    (E := fun x => ∃ d, x (Fin.castLE le d) ∈ covered f) fun x ⟨d, h⟩ => ?_)
  exact Classical.epsilon_spec (p := fun i => ∃ d, f (candidate (stored f) (fun d => f (x d)) i f) = f (x d))
    ((right f x d h).imp fun _ e => ⟨_, congrArg f e⟩)

/-- **Exhaustive search.** -/
theorem search (hD : 1 ≤ D) (hT : 1 ≤ T) : min 1 (D * T / N : ℝ) / 2 ≤ (inversionGame N N D).advantage S T := by
  have pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have : NeZero (min T N) := ⟨by have := NeZero.pos N; omega⟩
  refine le_trans ?_ (le_advantage_of_candidates (n := 0) le_rfl (fun _ => ()) (by simpa using Nat.one_le_two_pow)
    (fun _ _ i _ => Fin.castLE (min_le_right T N) i) (fun _ _ _ => .const _) (by simp)
    (fun _ => Finset.univ.image (Fin.castLE (min_le_right T N))) fun _ _ _ h => by simpa using h)
  rw [Law.ex_const, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_univ, card_fin]
  refine div_le_div_of_nonneg_right (le_min (min_le_left _ _) ?_) zero_le_two
  rcases le_total T N with h | h
  · rw [min_eq_left h, ← mul_div_assoc]; exact min_le_right _ _
  · rw [min_eq_right h, div_self pos.ne', mul_one]; exact (min_le_left _ _).trans (Nat.one_le_cast.2 hD)

theorem hasQueries_chain {V : Type} (y : V) (n : ℕ) : HasQueries (fun (f : V → V) (i : Fin (n + 1)) => f^[i] y) n := by
  induction n generalizing y with
  | zero => exact (HasQueries.const fun _ => y).congr fun _ => funext fun i => by simp
  | succ n ih =>
    refine (((HasQueries.query y).bind fun v => (ih v).map fun rest => (Fin.cons y rest : Fin (n + 2) → V)).mono (by omega)).congr
      fun f => funext fun i => ?_
    cases i using Fin.cases <;> simp

/-- **The time–memory–data attack**, with `m` chains of `n + 1` steps and as many images. -/
theorem chain_table {n m : ℕ} (images : n + 1 ≤ D) (time : (n + 1) * (n + n + 1) ≤ T) (space : (N + 1) ^ m ≤ 2 ^ S)
    (sparse : 12 * (n + 1) ^ 2 * m ≤ N) : (n + 1) ^ 2 * m / N / 4 ≤ (inversionGame N N D).advantage S T := by
  have pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  obtain ⟨starts, kept, few, good, many⟩ := exists_disjointChains (V := Fin N) (n + 1) m
    (by rw [card_fin]; linarith [Nat.zero_le (n * m), Nat.zero_le (n ^ 2 * m)])
  let stored (f : Fin N → Fin N) (s : starts) : Option (Fin N) := if s.1 ∈ kept f then some (f^[n + 1] s) else none
  -- The image's chain first meets a stored end after `p.1` steps, and that end belongs to the start `p.2`.
  let Meets (ends : starts → Option (Fin N)) (chain : Fin (n + 1) → Fin N) (p : Fin (n + 1) × Fin N) : Prop :=
    (∃ h, ends ⟨p.2, h⟩ = some (chain p.1)) ∧ ∀ j s, ends s = some (chain j) → p.1 ≤ j
  let replay (p : Fin (n + 1) × Fin N) (f : Fin N → Fin N) : Fin N := f^[n - p.1] p.2
  -- The attack inverts the image of any point on a stored chain.
  let covered (f : Fin N → Fin N) := (kept f ×ˢ Finset.range (n + 1)).image fun p => f^[p.2] p.1
  have size (f) : (covered f).card = (kept f).card * (n + 1) := by
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
    exact (good f).2.mono (by rw [Finset.coe_product, Finset.coe_range]; exact Set.prod_mono_right Set.Iio_subset_Iic_self)
  refine le_trans ?count (le_advantage_of_candidates (n := n + n) images stored
    (le_trans (by simpa using Nat.pow_le_pow_right N.succ_pos few) space)
    (fun ends y d f => replay (Classical.epsilon (Meets ends fun i => f^[i] (y (Fin.castLE images d)))) f)
    (fun ends y d => ((hasQueries_chain _ n).map fun chain => Classical.epsilon (Meets ends chain)).bind (g := replay)
      fun p => (HasQueries.iterate HasQueries.query p.2 (n - p.1)).mono (by omega)) (by simpa using time) covered ?right)
  case count =>
    calc ((n + 1) ^ 2 * m / N / 4 : ℝ) = (n + 1) ^ 2 / N / 2 * (m / 2) := by ring
      _ ≤ (unif (Fin N → Fin N)).ex fun f => (n + 1) ^ 2 / N / 2 * (kept f).card := by rw [Law.ex_const_mul]; gcongr
      _ ≤ _ := Law.ex_mono _ fun f => by
        have : (n + 1) * ((kept f).card * (n + 1)) ≤ N := by
          linarith [Nat.mul_le_mul_left ((n + 1) ^ 2) ((Finset.card_le_card (good f).1).trans few), Nat.zero_le ((n + 1) ^ 2 * m)]
        rw [size, min_eq_right (by rw [← mul_div_assoc, div_le_one pos]; exact_mod_cast this)]
        push_cast
        exact le_of_eq (by ring)
  intro f x d mem
  obtain ⟨⟨s, k⟩, hp, point⟩ := Finset.mem_image.1 mem
  simp only [Finset.mem_product, Finset.mem_range] at hp point
  have meets (s' : starts) (j : ℕ) :
      stored f s' = some (f^[j] (f (f^[k] s))) ↔ s'.1 ∈ kept f ∧ f^[n + 1] s' = f^[j + (k + 1)] s := by
    rw [← Function.iterate_succ_apply' f k, ← Function.iterate_add_apply]
    simp only [stored, Option.ite_none_right_eq_some, Option.some.injEq]
  -- The chains are disjoint, so there is no false alarm before the end of the chain that holds the preimage.
  have own := (meets ⟨s, (good f).1 hp.1⟩ (n - k)).2 ⟨hp.1, by congr 1; omega⟩
  have alone {s' j} (h : stored f s' = some (f^[j] (f (f^[k] s)))) (le : j ≤ n - k) : s'.1 = s ∧ n + 1 = j + (k + 1) :=
    Prod.mk.inj ((good f).2 ⟨((meets _ _).1 h).1, Set.self_mem_Iic⟩ ⟨hp.1, Set.mem_Iic.2 (by omega)⟩ ((meets _ _).1 h).2)
  obtain ⟨⟨_, found⟩, first⟩ := Classical.epsilon_spec (p := Meets (stored f) fun i => f^[i] (f (f^[k] s)))
    ⟨(⟨n - k, by omega⟩, s), ⟨_, own⟩, fun j s' h => not_lt.1 fun lt : (j : ℕ) < n - k => by have := (alone h lt.le).2; omega⟩
  obtain ⟨start, steps⟩ := alone found (first ⟨n - k, by omega⟩ _ own)
  refine ⟨d, ?_⟩
  simp only [← point, replay]
  congr 1
  omega

end Attack

/-- **The better of the two attacks attains the bound.** -/
theorem inversion_attacks_match : InversionAttacksMatch := by
  refine ⟨80, by norm_num, fun N S T D _ adm images => ?_⟩
  have N16 : (16 : ℝ) ≤ N := by exact_mod_cast adm.sixteen_le
  have pos : (0 : ℝ) < N := by linarith
  have lg1 : 1 ≤ lg N := one_le_logb one_lt_two (by linarith)
  have lg0 : 0 < lg N := by linarith
  have hT := adm.blocks_pos.trans adm.blocks_le
  have search := Attack.search (N := N) (S := S) adm.blocks_pos hT
  have le_one := min_le_left 1 ((S + D) * T / N / lg N)
  rcases le_total 1 (D * T / N : ℝ) with full | sparse
  · rw [min_eq_left full] at search; linarith
  rw [min_eq_right sparse] at search
  -- Unless exhaustive search is enough, take the longest chains for which there is time, of about `√(T / 2)` steps.
  obtain ⟨n, time, long⟩ : ∃ n, (n + 1) * (n + n + 1) ≤ T ∧ T < (n + 2) * (n + n + 3) := by
    obtain ⟨n, low, high⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun n => T < (n + 1) * (n + n + 1))
      (by omega) ⟨T, by nlinarith only⟩
    exact ⟨n, not_lt.1 low, by linarith only [high]⟩
  -- Take as many as fit in the advice, but few enough to be disjoint.
  let x := min (S / (2 * lg N)) (N / (12 * (n + 1) ^ 2))
  have floor : ⌊x⌋₊ ≤ x := Nat.floor_le (le_min (by positivity) (by positivity))
  have table := Attack.chain_table (N := N) (S := S) (D := D) (m := ⌊x⌋₊)
    (Nat.mul_self_le_mul_self_iff.1 (by nlinarith)) time ?space ?sparse
  case sparse => exact_mod_cast (le_div_iff₀' (by positivity)).1 (floor.trans (min_le_right _ _))
  case space =>
    refine (Nat.pow_le_pow_left (by nlinarith [adm.sixteen_le] : N + 1 ≤ N ^ 2) _).trans ?_
    have := (le_div_iff₀ (by positivity)).1 (floor.trans (min_le_left _ _))
    exact_mod_cast (logb_le_iff_le_pow one_lt_two (by positivity : 0 < ((N : ℝ) ^ 2) ^ ⌊x⌋₊)).1 (by simpa [logb_pow] using this)
  -- Exhaustive search makes up for the rounding.
  have short : ((n + 1) ^ 2 / N : ℝ) ≤ D * T / N := by
    gcongr; exact_mod_cast (by nlinarith [adm.blocks_pos] : (n + 1) ^ 2 ≤ D * T)
  have both : (n + 1) ^ 2 / N * x ≤ 6 * (inversionGame N N D).advantage S T := by
    linear_combination mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one x).le (by positivity : (0 : ℝ) ≤ (n + 1) ^ 2 / N) +
      4 * table + short + 2 * search
  have nonneg : (0 : ℝ) ≤ D * T / N := by positivity
  -- If the advice is the limit we get `S T / N` up to a logarithm, and otherwise a constant.
  rcases min_choice (S / (2 * lg N)) (N / (12 * (n + 1) ^ 2)) with e | e <;> rw [show x = _ from e] at both
  · have long' : (T : ℝ) ≤ 6 * (n + 1) ^ 2 := by exact_mod_cast (by nlinarith : T ≤ 6 * (n + 1) ^ 2)
    have advice : S * T / N / lg N ≤ 12 * ((n + 1) ^ 2 / N * (S / (2 * lg N))) :=
      le_trans (by gcongr) (le_of_eq (by ring) : S * (6 * (n + 1) ^ 2) / N / lg N ≤ _)
    have split : (S + D) * T / N / lg N = S * T / N / lg N + D * T / N / lg N := by ring
    linarith [min_le_right 1 ((S + D) * T / N / lg N), div_le_self nonneg lg1]
  · rw [show ((n + 1) ^ 2 / N * (N / (12 * (n + 1) ^ 2)) : ℝ) = 1 / 12 by field_simp] at both
    linarith

end ShortCollisions
