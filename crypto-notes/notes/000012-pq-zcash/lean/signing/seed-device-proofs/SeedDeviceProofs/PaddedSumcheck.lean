import SeedDeviceProofs.RandomBatching
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Lemmas
/-! Padded sumcheck. Round degree ≤ d+1. The prover sends
c_j + pad_j for j ≠ 1; c_1 is defined by the running claim. Any finite field unless stated. -/
open Finset Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace WitnessUpkeep.PaddedSumcheck
variable {F : Type} [Field F] [Fintype F] {d : ℕ}

/-- (c_0, (c_2, ..., c_{d+1})) -/
abbrev Msg (F : Type) (d : ℕ) := F × (Fin d → F)
def bit (b : Bool) : F := if b then 1 else 0

/-- Value at r of the round polynomial defined by the claim s and the unpadded message c. -/
def next (s : F) (c : Msg F d) (r : F) : F :=
  c.1 + (s - 2 * c.1 - ∑ j, c.2 j) * r + ∑ j, c.2 j * r ^ (j.val + 2)

theorem next_sum (s : F) (c : Msg F d) : next s c 0 + next s c 1 = s := by
  simp [next]; ring

theorem next_poly (s : F) (c : Msg F d) :
    ∃ h : F[X], h.natDegree ≤ d + 1 ∧ ∀ r, h.eval r = next s c r := by
  refine ⟨C c.1 + monomial 1 (s - 2 * c.1 - ∑ j, c.2 j) + ∑ j, monomial (j.val + 2) (c.2 j), ?_,
    fun r => by simp only [next, eval_add, eval_C, eval_monomial, eval_finset_sum, pow_one]⟩
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by simp)
    ((natDegree_monomial_le _).trans (by omega)))) ?_)
  exact natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_monomial_le _).trans (by omega)

theorem poly_next (g : F[X]) (hg : g.natDegree ≤ d + 1) (r : F) :
    next (g.eval 0 + g.eval 1) (g.coeff 0, fun j : Fin d => g.coeff (j.val + 2)) r = g.eval r := by
  have e : ∀ x, g.eval x = g.coeff 0 + g.coeff 1 * x + ∑ j : Fin d, g.coeff (j.val+2) * x ^ (j.val+2) := by
    intro x
    rw [eval_eq_sum_range' (n := d + 2) (by omega), sum_range_succ', sum_range_succ',
      Fin.sum_univ_eq_sum_range (fun j => g.coeff (j+2) * x ^ (j+2))]
    simp only [add_assoc, Nat.reduceAdd]; ring
  rw [e r, e 0, e 1]; simp [next]; left; ring

/-- Round soundness: g is the true round polynomial, s a false claim, e any message, p any
(extracted) pad. At most d+1 challenges make the next claim true. -/
theorem round_sound (g : F[X]) (hg : g.natDegree ≤ d + 1) (s : F) (hs : s ≠ g.eval 0 + g.eval 1)
    (e p : Msg F d) : #{r | next s (e - p) r = g.eval r} ≤ d + 1 := by
  obtain ⟨h, hd, hh⟩ := next_poly s (e - p)
  have h0 : h - g ≠ 0 := fun z => hs (by
    rw [← sub_eq_zero.1 z, hh, hh, next_sum])
  refine le_trans (le_of_eq ?_) ((roots_le _ h0).trans ((natDegree_sub_le _ _).trans (max_le hd hg)))
  congr 1; ext r; simp [hh, sub_eq_zero]

/-- In characteristic 2 the same bound holds up to any constant κ fixed
before r (for example κ = pa * pb + pc for a pad triple). -/
theorem round_sound_const [CharP F 2] (g : F[X]) (hg : g.natDegree ≤ d + 1) (s : F)
    (hs : s ≠ g.eval 0 + g.eval 1) (e p : Msg F d) (κ : F) :
    #{r | next s (e - p) r = g.eval r + κ} ≤ d + 1 := by
  have := round_sound (g + C κ) (by simpa using hg) s (fun z => hs (by
    rw [z]; simp only [eval_add, eval_C]
    linear_combination κ * (CharTwo.two_eq_zero : (2:F) = 0))) e p
  simpa using this

/-- The hypothesis of characteristic 2 is sharp: adding κ to g moves g(0) + g(1) by 2κ, so for 2κ ≠ 0 some false claim s and message c give g(r) + κ at every r. -/
theorem round_const_odd (h2 : (2 : F) ≠ 0) (g : F[X]) (hg : g.natDegree ≤ d + 1) (κ : F)
    (hκ : κ ≠ 0) : ∃ (s : F) (c : Msg F d), s ≠ g.eval 0 + g.eval 1 ∧ ∀ r, next s c r = g.eval r + κ := by
  refine ⟨_, _, fun z => mul_ne_zero h2 hκ ?_, fun r => by
    simpa using poly_next (d := d) (g + C κ) (by simpa using hg) r⟩
  linear_combination z

/-- Claim after all rounds. -/
def final : {m : ℕ} → F → (Fin m → Msg F d) → (Fin m → F) → F
  | 0, s, _, _ => s
  | _+1, s, c, r => final (next s (c 0) (r 0)) (Fin.tail c) (Fin.tail r)

/-- degree ≤ d+1 in each variable -/
def Deg (d : ℕ) {m : ℕ} (G : (Fin m → F) → F) : Prop :=
  ∀ i x, ∃ p : F[X], p.natDegree ≤ d + 1 ∧ ∀ t, p.eval t = G (Function.update x i t)

def cube {m : ℕ} (G : (Fin m → F) → F) : F := ∑ b : Fin m → Bool, G fun i => bit (b i)

theorem Deg.tail {m : ℕ} {G : (Fin (m+1) → F) → F} (h : Deg d G) (t : F) :
    Deg d fun y => G (Fin.cons t y) := fun i x => by
  simpa only [Fin.cons_update] using h i.succ (Fin.cons t x)

theorem Deg.round {m : ℕ} {G : (Fin (m+1) → F) → F} (h : Deg d G) :
    ∃ g : F[X], g.natDegree ≤ d + 1 ∧ (∀ t, g.eval t = cube fun y => G (Fin.cons t y)) ∧
      cube G = g.eval 0 + g.eval 1 := by
  choose p hp hp' using fun y => h 0 (Fin.cons 0 y)
  simp only [Fin.update_cons_zero] at hp'
  have e : ∀ t, (∑ b : Fin m → Bool, p fun i => bit (b i)).eval t
      = cube fun y => G (Fin.cons t y) := fun t => by simp [eval_finset_sum, hp', cube]
  refine ⟨_, natDegree_sum_le_of_forall_le _ _ fun _ _ => hp _, e, ?_⟩
  rw [e, e, cube, ← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm]
  congr 1 <;> refine sum_congr rfl fun b _ => congrArg G (funext fun i => ?_) <;>
    refine Fin.cases ?_ (fun _ => ?_) i <;> simp [Fin.consEquiv, bit]

/-- Soundness of the whole padded sumcheck against any adaptive prover: m(d+1)/|F|. -/
theorem sound : ∀ {m : ℕ} (G : (Fin m → F) → F) (_ : Deg d G) (s : F) (_ : s ≠ cube G)
    (p : Fin m → Msg F d) (P : Strat (Msg F d) F m),
    #{r : Fin m → F | final s (P.msgs r - p) r = G r} * Fintype.card F
      ≤ m * (d + 1) * Fintype.card F ^ m
  | 0, G, _, s, hs, p, P => by
    have : ∀ r, cube G = G r := fun r => by simp [cube]; congr 1; exact Subsingleton.elim _ _
    simp [final, ← this, hs]
  | m+1, G, hG, s, hs, p, P => by
    obtain ⟨g, hd, hg, hc⟩ := hG.round
    have := count_step (k := d + 1) (X := m * (d + 1))
      (fun r : Fin (m+1) → F => final s (P.msgs r - p) r = G r)
      (fun r => next s (P.1 - p 0) r = g.eval r)
      (by convert round_sound g hd s (hc ▸ hs) P.1 (p 0)) fun t ht => by
        have := sound _ (hG.tail t) _ (hg t ▸ ht) (Fin.tail p) (P.2 t)
        convert this using 4 with r
        rfl
    rw [Nat.succ_mul]
    convert this

/-- Completeness: some prover passes for all challenges. -/
theorem complete : ∀ {m : ℕ} (G : (Fin m → F) → F) (_ : Deg d G),
    ∃ P : Strat (Msg F d) F m, ∀ r, final (cube G) (P.msgs r) r = G r
  | 0, G, _ => ⟨(), fun r => by simp [final, cube]; congr 1; exact Subsingleton.elim _ _⟩
  | m+1, G, hG => by
    obtain ⟨g, hd, hg, hc⟩ := hG.round
    choose P hP using fun t => complete _ (hG.tail t)
    refine ⟨((g.coeff 0, fun j => g.coeff (j.val + 2)), P), fun r => ?_⟩
    simp only [final, Strat.msgs, Fin.cons_zero, Fin.tail_cons]
    rw [hc, poly_next g hd, hg, hP, Fin.cons_self_tail]

/-- Completeness and perfect masking together: against every adaptive verifier the padded
transcript is a bijective image of the pads, and the end claim on the pads is true. -/
theorem complete_and_masked {m : ℕ} (G : (Fin m → F) → F) (hG : Deg d G) :
    ∃ P : Strat (Msg F d) F m, ∀ V : VStrat (Msg F d) F m, Function.Bijective (padRun P V) ∧
      ∀ p, final (cube G) (padRun P V p - p) (V.chal (padRun P V p)) = G (V.chal (padRun P V p)) := by
  obtain ⟨P, hP⟩ := complete G hG
  refine ⟨P, fun V => ⟨pad_bijective P V, fun p => ?_⟩⟩
  have := (padRun_iff P V p _).1 rfl
  rw [← eq_sub_of_add_eq this, hP]

/-- In characteristic 2 the bound of a plain round (d = 1) is attained: any a and b with a + b ≠ 1 are both lucky for some false claim. -/
theorem round_tight [CharP F 2] (g : F[X]) (hg : g.natDegree ≤ 2) (κ a b : F) (h : a + b ≠ 1) :
    ∃ (s : F) (c : Msg F 1), s ≠ g.eval 0 + g.eval 1 ∧
      next s c a = g.eval a + κ ∧ next s c b = g.eval b + κ := by
  have d : (g + C κ + (X - C a) * (X - C b)).natDegree ≤ 1 + 1 :=
    (natDegree_add_le _ _).trans (max_le (by simpa using hg)
      (natDegree_mul_le.trans (by simp)))
  refine ⟨_, _, fun z => h ?_, (poly_next (d := 1) _ d a).trans (by simp),
    (poly_next (d := 1) _ d b).trans (by simp)⟩
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C] at z
  linear_combination (-1 : F) * z + (κ + a * b) * (CharTwo.two_eq_zero : (2:F) = 0)

/-- A round over the lanes (Step 2): a nonzero error E stays nonzero for all but two challenges. -/
theorem lane_round (E τ ε ε' : F) (hE : E ≠ 0) :
    #{z | E + (τ + z) * ε + (τ + z ^ 2) * ε' = 0} ≤ 2 := by
  let p : F[X] := C ε' * X ^ 2 + C ε * X + C (E + τ * ε + τ * ε')
  have h0 : p ≠ 0 := fun z => hE (by
    have a := congrArg (coeff · 2) z; have b := congrArg (coeff · 1) z; have c := congrArg (coeff · 0) z
    simp [p, coeff_X, coeff_C] at a b c
    simpa [a, b] using c)
  refine le_trans (le_of_eq ?_) ((roots_le p h0).trans natDegree_quadratic_le)
  congr 1; ext z; simp only [mem_filter, mem_univ, true_and, p, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  constructor <;> intro h <;> linear_combination h

/-- A round with a pad pair (Step 6): the pair's defect is δ ^ 2 ^ n. An error other than J + δ
becomes J for at most one challenge. -/
theorem pair_round [CharP F 2] (n : ℕ) (E J δ ε : F) (hE : E ≠ J + δ) :
    #{σ | E + ε + σ * (ε ^ 2 ^ n + δ ^ 2 ^ n) = J} ≤ 1 := by
  refine card_le_one.2 fun x hx y hy => ?_
  simp only [mem_filter, mem_univ, true_and, ← add_pow_char_pow] at hx hy
  by_cases z : ε + δ = 0
  · rw [z, zero_pow (by positivity)] at hx
    exact (hE (by linear_combination hx - z)).elim
  · exact mul_right_cancel₀ (pow_ne_zero (2 ^ n) z) (by linear_combination hx - hy)

end WitnessUpkeep.PaddedSumcheck
