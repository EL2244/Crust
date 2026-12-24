import KeysThatCompose.Background.Groups
import Shared.Complexity.PolyTime.Circuit.GateAdvice
import Shared.Probability.Concentration.Hoeffding

/-!
# Circuits as algorithms with advice

A reduction is described as an algorithm that may consult short advice, such as the gates of the eavesdropper or a good
choice of coins. Wiring in the advice makes it a circuit.
-/

noncomputable section
namespace KeysThatCompose
open Complexity Cryptography

variable {α : Type} {e e' e'' : α → Tree} {X Y : α → Type}

/-- The code `e' a` is the code `e a` together with advice of polynomial length. A fact about `e` passes to `e'` by
`.pull id h.recover`. -/
structure Advised (e e' : α → Tree) : Prop where
  recover : PTree e' e
  short : PBound e fun a => (e' a).size

theorem Advised.trans (h : Advised e e') (h' : Advised e' e'') : Advised e e'' :=
  ⟨h.recover.pull id h'.recover, h'.short.pull_of_size id h.short⟩

/-- Any short values may be given as advice. -/
theorem exists_advised [∀ a, Coded (X a)] (short : Bounded e X) (x : ∀ a, X a) : ∃ e', Advised e e' ∧ PTime e' x :=
  ⟨fun a => .node (e a) (enc (x a)), ⟨PTree.self.fst, (PBound.size.add (short.psize x)).add (.const 1)⟩, PTree.self.snd⟩

section
variable [∀ a, Bits (X a)] [∀ a, Bits (Y a)] {f : ∀ a, X a → Y a}

/-- The maps have circuits of size polynomial in the length of `e a`. -/
def PCirc (e : α → Tree) (f : ∀ a, X a → Y a) : Prop := ∃ s, PBound e s ∧ ∀ a, HasCirc (f a) (s a)

theorem Advised.pcirc (h : Advised e e') (hf : PCirc e' f) : PCirc e f :=
  hf.imp fun _ hs => ⟨hs.1.pull_of_size id h.short, hs.2⟩

variable [∀ a, Coded (X a)] [∀ a, Coded (Y a)] [∀ a, Coded (Idx (X a))] [∀ a, Coded (Idx (Y a))]

theorem PCirc.of_ptime (h : PTime (ext e X) fun p => f p.1 p.2) (hX : PSpace e X := by ptime)
    (hY : PSpace e Y := by ptime) : PCirc e f :=
  h.hasCirc hX hY

/-- A circuit may be given as advice. -/
theorem PCirc.exists_advised (h : PCirc e f) (hX : PSpace e X := by ptime) (hY : PSpace e Y := by ptime) :
    ∃ e', Advised e e' ∧ PTime (ext e' X) fun p => f p.1 p.2 :=
  let ⟨_, bound, circ⟩ := h
  let ⟨e', recover, short, run⟩ := exists_advice circ bound hX hY
  ⟨e', ⟨recover, short⟩, run⟩

/-- A circuit with coins may be given as advice. -/
theorem exists_advised_of_randomCirc {T : ∀ a, X a → Law (Y a)} {s : α → ℕ} (hs : PTime e s)
    (h : ∀ a, HasRandomCirc (T a) (s a)) (hX : PSpace e X := by ptime) (hY : PSpace e Y := by ptime) :
    ∃ e', Advised e e' ∧ PSample (ext e' X) fun p => T p.1 p.2 := by
  choose r few g circ eq using h
  obtain ⟨e₁, first, hr⟩ := exists_advised (e := e) (X := fun a => Fin (s a + 1)) (by ptime)
    fun a => ⟨r a, Nat.lt_succ_of_le (few a)⟩
  replace hr : PTime e₁ r := hr
  have hX : PSpace e₁ X := hX.pull id first.recover
  obtain ⟨e₂, second, hg⟩ := PCirc.exists_advised (e := e₁) (f := g) ⟨s, (hs.pull id first.recover).pbound, circ⟩
    (by ptime) (hY.pull id first.recover)
  have hr : PTime e₂ r := hr.pull id second.recover
  exact ⟨e₂, first.trans second, PSample.congr (ν := fun p => law fun ρ => g p.1 (p.2, ρ)) (by ptime) fun p => eq ..⟩

end

/-! ## Measuring acceptance probabilities -/

section
open Finset

/-- The number of trials that measure, within `1 / (2 (K + 1))`, a probability for each input of length `b`. -/
def trialsNeeded (K b : ℕ) : ℕ := 4 * (K + 1) ^ 2 * (b + 1)

/-- Adleman's argument: some fixed coins give accurate frequencies on all short inputs at once. -/
theorem exists_accurate_coins {X Ω : Type} [Coded X] [Finite Ω] [Nonempty Ω] (test : X → Ω → F2) (K : ℕ) {b : ℕ}
    (short : ∀ x : X, (enc x).size ≤ b) : ∃ coins : Fin (trialsNeeded K b) → Ω, ∀ x,
      |(#{i | test x (coins i) = 1} : ℝ) / trialsNeeded K b - (law (test x)).pr (· = 1)| < 1 / (2 * (K + 1)) := by
  have injective : Function.Injective fun (x : X) (i : Fin b) => (encode x)[i.val]? := fun x y same => by
    have length (x : X) : (encode x).length ≤ b := (codeLength_eq x).trans_le (short x)
    refine encode_injective (List.ext_getElem? fun i => ?_)
    rcases lt_or_ge i b with inside | beyond
    · exact congrFun same ⟨i, inside⟩
    · rw [List.getElem?_eq_none ((length x).trans beyond), List.getElem?_eq_none ((length y).trans beyond)]
  have := Fintype.ofInjective _ injective
  have few : (Fintype.card X : ℝ) ≤ 3 ^ b := by exact_mod_cast (by simpa using Fintype.card_le_of_injective _ injective)
  have unlikely : Real.exp (-(2 * trialsNeeded K b * (1 / (2 * (K + 1))) ^ 2)) ≤ (3 ^ (b + 1))⁻¹ := by
    have exponent : 2 * (trialsNeeded K b : ℝ) * (1 / (2 * (K + 1))) ^ 2 = (b + 1 : ℕ) * 2 := by
      rw [trialsNeeded]
      push_cast
      field_simp
      ring
    rw [exponent, Real.exp_neg, Real.exp_nat_mul]
    gcongr
    linarith [Real.add_one_le_exp 2]
  have inaccurate (x : X) := (unif Ω).hoeffding_frequency (Fin (trialsNeeded K b)) (test x · = 1)
    (ε := 1 / (2 * (K + 1))) (by positivity)
  simp only [Fintype.card_fin] at inaccurate
  refine (Law.exists_forall_not _ ((sum_le_sum fun x _ => inaccurate x).trans_lt ?_)).imp fun _ h x => not_le.1 (h x)
  calc _ ≤ (3 : ℝ) ^ b * (2 * (3 ^ (b + 1))⁻¹) := by rw [sum_const, card_univ, nsmul_eq_mul]; gcongr
    _ = 2 / 3 := by rw [pow_succ]; field_simp
    _ < 1 := by norm_num

/-- **Acceptance probabilities can be measured.** With suitable coins as advice, one estimate is accurate on all inputs
at once. -/
theorem exists_estimate [∀ a, Coded (X a)] {test : ∀ a, X a → Law F2} {K : α → ℕ}
    (h : PApprox (ext e X) fun p => test p.1 p.2) (short : Bounded e X) (hK : PTime e K) :
    ∃ (e' : α → Tree) (estimate : ∀ a, X a → ℕ), Advised e e' ∧ PTime (ext e' X) (fun p => estimate p.1 p.2) ∧
      ∀ a x, |estimate a x - K a * (test a x).pr (· = 1)| ≤ 2 := by
  obtain ⟨sampled, exact, close⟩ := h.exists_sample (k := fun p => K p.1 + 1) (by ptime)
  obtain ⟨r, run, hr, hrun, eq⟩ := PSample.common (Z := fun _ _ => F2) (f := fun a x => sampled ⟨a, x⟩) exact short
  obtain ⟨_, bound, short⟩ := short
  obtain ⟨b, hb, above⟩ := bound.exists_ptime
  choose coins accurate using fun a => exists_accurate_coins (run a) (K a) fun x => (short a x).trans (above a)
  have hN : PTime e fun a => trialsNeeded (K a) (b a) := by unfold trialsNeeded; ptime
  obtain ⟨e', advised, hcoins⟩ := exists_advised (e := e) (by ptime) coins
  refine ⟨e', fun a x => K a * #{i | run a x (coins a i) = 1} / trialsNeeded (K a) (b a), advised, ?_, fun a x => ?_⟩
  · have hK : PTime e' K := hK.pull id advised.recover
    have hN : PTime e' fun a => trialsNeeded (K a) (b a) := hN.pull id advised.recover
    have hrun : PTime (ext (ext e' X) fun p => Str (r p.1)) fun q => run q.1.1 q.1.2 q.2 :=
      hrun.pull _ ((PTree.ext_map (φ := id) advised.recover X).ext_map fun p => Str (r p.1))
    ptime
  -- Rounding costs at most 1, and the finite sample and the fair coins cost at most a half each.
  have rounding := Nat.abs_floor_sub_le
    (a := (K a * #{i | run a x (coins a i) = 1} : ℕ) / (trialsNeeded (K a) (b a) : ℝ))
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  rw [Nat.floor_div_eq_div, Nat.cast_mul, mul_div_assoc] at rounding
  have half {u v : ℝ} (h : |u - v| ≤ 1 / (2 * (K a + 1))) : |K a * u - K a * v| ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at h
    rw [← mul_sub, abs_mul, Nat.abs_cast]
    linarith [abs_nonneg (u - v)]
  have sample := half (accurate a x).le
  have fair := half ((close ⟨a, x⟩ (· = 1)).trans (one_div_le_one_div_of_le (by positivity) (by
    rw [pow_succ']
    exact_mod_cast Nat.mul_le_mul_left 2 Nat.lt_two_pow_self)))
  rw [← eq] at sample
  rw [abs_le] at rounding sample fair ⊢
  constructor <;> linarith [rounding.1, rounding.2, sample.1, sample.2, fair.1, fair.2]

end

end KeysThatCompose
