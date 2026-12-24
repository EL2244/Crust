import EkexMemory.Dialogue.Numbers
import EkexMemory.Dialogue.Forcing

/-!
# A dialogue shows no more than its ending

If Alice has decoded correctly, a dialogue can be drawn in another order: first the ending, then errors whose law depends only
on the ending, and last the numbers, as true values plus errors.
-/

noncomputable section
namespace EkexMemory
open Dialogue

theorem Chance.nonneg (c : Chance) : 0 ≤ c.value := by unfold value; positivity

theorem Chance.le_one (c : Chance) : c.value ≤ 1 :=
  (div_le_one (by norm_num)).2 (by exact_mod_cast Nat.le_of_lt_succ c.2)

theorem ex_coin_rat {p : ℚ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (φ : Bool → ℝ) : (coin p).ex φ = p * φ true + (1 - p) * φ false :=
  ex_coin (by exact_mod_cast h0) (by exact_mod_cast h1) φ

namespace Topic
variable (Q : Topic) {q : ℚ} (a asks : Bool)

theorem force_nonneg : 0 ≤ Q.force a := Chance.nonneg _

theorem force_le_one : Q.force a ≤ 1 := Chance.le_one _

theorem opens_mem (hq : 0 ≤ q ∧ q ≤ 1) : 0 ≤ Q.opens q a asks ∧ Q.opens q a asks ≤ 1 := by
  have := Q.force_nonneg a
  have := Q.force_le_one a
  unfold opens
  split <;> constructor <;> nlinarith [hq.1, hq.2]

/-- The ending of a dialogue, if Alice has decoded correctly. -/
def endings (q : ℚ) (a asks : Bool) : Law Ending :=
  (coin (Q.opens q a asks)).map fun opened => if opened then .opened asks else .closed

theorem ex_endings (hq : 0 ≤ q ∧ q ≤ 1) (φ : Ending → ℝ) :
    (Q.endings q a asks).ex φ = Q.opens q a asks * φ (.opened asks) + (1 - Q.opens q a asks) * φ .closed :=
  ex_coin_rat (Q.opens_mem a asks hq).1 (Q.opens_mem a asks hq).2 _

end Topic

variable {F : Type} [Field F] [Fintype F]

variable (F) in
/-- The probability that a uniform error is zero. -/
def accident : ℚ := 1 / Fintype.card F

variable (F) in
theorem accident_mem : 0 ≤ accident F ∧ accident F ≤ 1 :=
  ⟨by unfold accident; positivity, (div_le_one (Nat.cast_pos.2 Fintype.card_pos)).2 (by exact_mod_cast Fintype.card_pos)⟩

/-- The errors of a dialogue, given its ending. -/
def errorsGiven (f : Form) (Q : Topic) : Ending → Law (ℕ → F)
  | .opened asked => (forcingErrors f.T Q.γ.value).map (errors f Q.v asked)
  | _ => pure 0

/-- The bit `g` and the numbers of a dialogue with the errors `ε`. -/
def spoken (f : Form) (v g : Bool) (N : Numbers F) (ε : ℕ → F) : Bool × List F :=
  (g, (List.range (f.T + 2)).map (trueValue f v g N + ε))

/-- A dialogue, drawn from the values `N` of its form and the parties' bits `a` and `b` alone. -/
def idealDialogue (f : Form) (a b : Bool) (N : Numbers F) (Q : Topic) (asks : Bool) : Law ((Bool × List F) × Ending) :=
  (Q.endings (accident F) a asks).bind fun d => (errorsGiven f Q d).map fun ε => (spoken f Q.v (Q.v ^^ f.j ^^ asks ^^ b) N ε, d)

variable [DecidableEq F] {f : Form} {a asks : Bool} {Q : Topic}

/-- The messages of a dialogue in which Alice's numbers have the errors `G`. -/
def withErrors (f : Form) (v g asks : Bool) (N : Numbers F) (forced : Bool) (G : ℕ → F) : (Bool × List F) × Ending :=
  (spoken f v g N (errors f v asks G), ending forced asks (errors f v asks G (f.T + 1) = 0))

/-- The errors of Alice's numbers if she adds `e`. -/
def aliceErrors (bothCopy : Prop) [Decidable bothCopy] (e : ℕ → F) : Law (ℕ → F) :=
  if bothCopy then law fun c => accumulate c fun k => e (k + 1) else pure e

/-- Whether Alice forces, and with which errors, matters only through the ending. -/
theorem ex_idealDialogue (b : Bool) (N : Numbers F) (φ : (Bool × List F) × Ending → ℝ) :
    (idealDialogue f a b N Q asks).ex φ = (coin (Q.force a)).ex fun forced =>
      (if forced then forcingErrors f.T Q.γ.value else pure 0).ex fun e =>
        (aliceErrors (a = Q.v ∧ asks) e).ex fun G => φ (withErrors f Q.v (Q.v ^^ f.j ^^ asks ^^ b) asks N forced G) := by
  rw [idealDialogue, Law.ex_bind, Q.ex_endings a asks (accident_mem F), ex_coin_rat (Q.force_nonneg a) (Q.force_le_one a)]
  generalize (Q.v ^^ f.j ^^ asks ^^ b) = g
  by_cases both : a = Q.v ∧ asks
  swap
  · have : errors f Q.v asks (0 : ℕ → F) = 0 := by funext i; simp [errors]
    simp [Topic.opens, aliceErrors, both, errorsGiven, withErrors, ending, this]
  obtain ⟨rfl, rfl⟩ := both
  let ψ (G : ℕ → F) := φ (spoken f Q.v g N (errors f Q.v true G), .opened true)
  have reads : DependsOn ψ (Set.Iio (f.T / 2 + 3)) := fun G G' same => by
    refine congrArg (fun l => φ ((g, l), _)) (List.map_congr_left fun i hi => ?_)
    simp only [Pi.add_apply, errors, same (i / 2 + 1) (by grind), same ((i + 1) / 2) (by grind)]
  have const (c : F) : errors f Q.v true (fun _ => c) = fun _ => c := by funext i; simp [errors]
  have unforced : ((unif F).ex fun c => φ (withErrors f Q.v g true N false fun _ => c)) =
      accident F * φ (spoken f Q.v g N 0, .closed) + (1 - accident F) * ((unif F).cond (· ≠ 0)).ex fun c => ψ fun _ => c := by
    rw [(unif F).ex_eq_cond_add_cond (· = 0), pr_unif_eq, accident,
      ((unif F).cond (· = 0)).ex_congr_support (ψ := fun _ => φ (spoken f Q.v g N 0, .closed)),
      ((unif F).cond fun c => ¬c = 0).ex_congr_support (ψ := fun c => ψ fun _ => c)]
    · simp
    · intro c hc
      have : c ≠ 0 := ((Law.mem_support_cond (pr_unif_pos (E := fun c : F => ¬c = 0) ⟨1, one_ne_zero⟩)).1 hc).2
      simp [ψ, withErrors, const, ending, this]
    · intro c hc
      have : c = 0 := ((Law.mem_support_cond (pr_unif_pos (E := fun c : F => c = 0) ⟨0, rfl⟩)).1 hc).2
      simp [withErrors, const, ending, Pi.zero_def, this]
  have key := forced_add_accident reads (γ := Q.γ.value) (q := accident F) (by exact_mod_cast Q.γ.nonneg)
    (by exact_mod_cast Q.γ.le_one) (by simp [accident])
  have forced (G) : φ (withErrors f Q.v g true N true G) = ψ G := rfl
  have flat (c : F) : accumulate c (fun _ => 0) = fun _ => c := by funext k; simp [accumulate]
  simp [Topic.opens, Topic.force, aliceErrors, errorsGiven, forced, flat, unforced]
  linear_combination -key

/-- **Lemma (dialogues).** If Alice has decoded correctly, a dialogue is an ideal dialogue for the values of its form, with a
uniform first value if the form has none. -/
theorem dialogue_eq_ideal [NeZero (2 : F)] {A : AliceKnows F} {B : BobKnows F} (right : A.Right f a B) (Q : Topic) (asks : Bool) :
    dialogue f a A B Q asks = (unif F).bind fun first => idealDialogue f a B.b (f.numbers a A.drew B first) Q asks := by
  ext φ
  simp only [Law.ex_bind, ex_idealDialogue]
  rw [Law.ex_comm]
  refine Law.ex_congr (coin _) fun forced => ?_
  rw [Law.ex_comm]
  refine Law.ex_congr (ite _ _ _) fun e => ?_
  set g := Q.v ^^ f.j ^^ asks ^^ B.b with hg
  let N := f.numbers a A.drew B
  let M := exchange fun i => if aliceSends f Q.v i then alice f.T A g (a == Q.v) e else bob f.T B g asks
  let Φ (start : F) := φ ((g, (List.range (f.T + 2)).map (M start)), ending forced asks (M start (f.T + 1) = 0))
  show (unif F).ex Φ = _
  have key (first start : F) (G : ℕ → F) (hG : ∀ k, G (k + 1) = (if a = Q.v ∧ asks then G k else 0) + e (k + 1))
      (hstart : (if aliceSends f Q.v 0 then a = Q.v else asks) → start = trueValue f Q.v g (N first) 0 + errors f Q.v asks G 0) :
      Φ start = φ (withErrors f Q.v g asks (N first) forced G) := by
    have : M start = _ := exchange_eq (G := G) (Form.fitsAlice right first) (Form.fitsBob first) hg hG hstart
    simp only [Φ, this, withErrors, spoken, Pi.add_apply, trueValue_last, zero_add, N]
  by_cases both : a = Q.v ∧ asks
  · -- Both copy. The uniform first number makes the first error uniform.
    refine ((Law.ex_congr _ fun first => ?_).trans (Law.ex_const _ _)).symm
    rw [aliceErrors, ite_eq_left both, ex_law,
      ← ex_unif_comp (law_add_left (trueValue f Q.v g (N first) 0 + if aliceSends f Q.v 0 then e 1 else 0)) Φ]
    refine Law.ex_congr _ fun c => (key _ _ _ (fun k => by rw [ite_eq_left both, accumulate_succ]) fun _ => ?_).symm
    cases h : aliceSends f Q.v 0 <;> simp [errors, h, both.2, accumulate]
    ring
  simp only [aliceErrors, ite_eq_right both, Law.pure_eq, Law.ex_pure]
  have hG (k) : e (k + 1) = (if a = Q.v ∧ asks then e k else 0) + e (k + 1) := by rw [ite_eq_right both, zero_add]
  by_cases copies : if aliceSends f Q.v 0 then a = Q.v else asks
  · -- Only the first sender copies. Its uniform number is explained by a uniform first value of the form.
    have unknown : ∀ {t s a v j asks : Bool} (b), t = (v ^^ j ^^ s) → ¬(a = v ∧ asks) → (if s then a = v else asks) →
        t ≠ (a ^^ j) ∧ t ≠ (b ^^ (v ^^ j ^^ asks ^^ b)) := by decide
    obtain ⟨hA, hB⟩ := unknown B.b (bodd_eq_aliceSends f Q.v 0) both copies
    have injective := Form.injective_trueValue (f := f) (drew := A.drew) Q.v hA hB
    rw [← ex_unif_comp (law_add_right (errors f Q.v asks e 0)) Φ,
      ← ex_unif_comp (law_bijective (Finite.injective_iff_bijective.1 injective))]
    exact Law.ex_congr _ fun first => key _ _ _ hG fun _ => rfl
  · -- The first sender does not copy.
    have same (first start) := key first start e hG (absurd · copies)
    exact ((Law.ex_congr _ fun start => (same 0 start).trans (same 0 0).symm).trans (Law.ex_const _ _)).trans
      ((Law.ex_const _ _).symm.trans (Law.ex_congr _ fun first => same first 0))

end EkexMemory
