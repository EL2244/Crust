import EkexMemory.Dialogue.TrueValues
import Shared.Probability.Basic

/-!
# The values of one form are uniform

If Alice does not plant an opening in the first commitment, the form has no first value, and we fill in a number `first`. Each
xₜ and yₜ then has its own uniform summand, so they are uniform whatever the parties' bits are.
-/

noncomputable section
namespace EkexMemory
open PowerSeries Dialogue
variable {F : Type} [Field F]

/-- The values xₜ and yₜ of a form for `t ≤ T`, and zeros after that. If `T ≢ a + j`, the value at time `T` is `first`. -/
def Form.numbers (f : Form) (a : Bool) (drew : ℕ → F) (B : BobKnows F) (first : F) : Numbers F :=
  let x t := if t = f.T ∧ t.bodd ≠ (a ^^ f.j) then first else f.value a drew B t
  (fun t => if t ≤ f.T then x t else 0, fun t => if t ≤ f.T then B.answer t (x t) else 0)

/-- Alice has decoded y₀, if she is meant to. -/
def AliceKnows.Right (A : AliceKnows F) (f : Form) (a : Bool) (B : BobKnows F) : Prop :=
  a = f.j → A.decoded = B.answer 0 (A.drew 0)

variable {f : Form} {a : Bool} {A : AliceKnows F} {B : BobKnows F} {drew : ℕ → F}

theorem Form.fitsBob (first : F) : FitsBob f.T B (f.numbers a drew B first) := fun t le => by simp only [numbers, ite_eq_left le]

theorem Form.fitsAlice (right : A.Right f a B) (first : F) : FitsAlice f.T (a ^^ f.j) A (f.numbers a A.drew B first) where
  drew t le h := by simp [numbers, value, le, h]
  relayed t lt h := by
    have next : (t + 1).bodd = (a ^^ f.j) := by grind [Nat.bodd_succ]
    simp [-Nat.bodd_succ, numbers, value, lt.le, lt.ne, show t + 1 ≤ f.T from lt, h, next]
  decoded h := by simp [numbers, value, h, right (by simpa using h)]

/-- If neither party knows the first true value, then it determines the number that was filled in. -/
theorem Form.injective_trueValue [NeZero (2 : F)] (v : Bool) {g : Bool} (hA : f.T.bodd ≠ (a ^^ f.j))
    (hB : f.T.bodd ≠ (B.b ^^ g)) : Function.Injective fun first => trueValue f v g (f.numbers a drew B first) 0 := by
  have series (c : F) : trueSeries g (f.numbers a drew B c) =
      trueSeries g (f.numbers a drew B 0) - X ^ f.T * (C (σ g f.T * c) * (1 + 1 + X * (1 + Λ))) := by
    have x : signed g (f.numbers a drew B c).1 = signed g (f.numbers a drew B 0).1 + C (σ g f.T * c) * X ^ f.T := by
      ext t
      simp only [signed, map_add, coeff_mk, coeff_C_mul_X_pow, numbers]
      by_cases e : t = f.T <;> simp [e, hA]
    have y : (PowerSeries.mk fun t => σ g (t + 1) * (f.numbers a drew B c).2 t) =
        (PowerSeries.mk fun t => σ g (t + 1) * (f.numbers a drew B 0).2 t) - C (σ g f.T * c) * X ^ f.T := by
      ext t
      simp only [map_sub, coeff_mk, coeff_C_mul_X_pow, numbers]
      by_cases e : t = f.T
      · simp only [e, le_refl, ite_true, true_and, ite_eq_left hA, σ, BobKnows.answer, Nat.bodd_succ]
        revert hB
        cases f.T.bodd <;> cases B.b <;> cases g <;> simp <;> ring
      · simp [e]
    rw [trueSeries, trueSeries, x, y]
    ring
  have top (G : F⟦X⟧) (one : constantCoeff G = 1) (c : F) : coeff f.T (G * trueSeries g (f.numbers a drew B c)) =
      coeff f.T (G * trueSeries g (f.numbers a drew B 0)) - 2 * σ g f.T * c := by
    rw [series, mul_sub, map_sub, mul_left_comm, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff]
    simp only [map_mul, map_add, one, constantCoeff_C, constantCoeff_X, map_one]
    ring
  have affine (c : F) : trueValue f v g (f.numbers a drew B c) 0 = trueValue f v g (f.numbers a drew B 0) 0 - 2 * σ g f.T * c := by
    simp only [trueValue, ← mul_assoc]
    split <;> exact top _ (by simp [Dialogue.series, J, halfX]) c
  intro c c' (h : trueValue .. = trueValue ..)
  rw [affine c, affine c', sub_right_inj] at h
  exact mul_left_cancel₀ (mul_ne_zero (NeZero.ne 2) (by unfold σ; split <;> simp)) h

variable [Fintype F]

/-- Independent uniform numbers xₜ and yₜ for `t ≤ T`. -/
def uniformNumbers (T : ℕ) : Law (Numbers F) := (uniformUpTo T).prod (uniformUpTo T)

/-- **The values of a form are uniform**, for all bits of the parties. -/
theorem Form.law_numbers (f : Form) (a b : Bool) :
    ((uniformUpTo f.T).bind fun drew => (uniformUpTo f.T).bind fun o => law (f.numbers a drew (⟨b, o⟩ : BobKnows F))) =
      uniformNumbers f.T := by
  let V := Fin (f.T + 1) → F
  let pad (v : V) (t : ℕ) : F := if h : t < f.T + 1 then v ⟨t, h⟩ else 0
  have pad_add (v w : V) (t) : pad (v + w) t = pad v t + pad w t := by
    simp only [pad]; split
    exacts [rfl, (add_zero _).symm]
  have pad_eq (x : ℕ → F) {t} (le : t ≤ f.T) : pad (fun s => x s) t = x t := dite_eq_left (Nat.lt_succ_of_le le)
  let N (c : V × V × F) := f.numbers a (pad c.1) ⟨b, pad c.2.1⟩ c.2.2
  -- The numbers are a linear function of the coins,
  let L : V × V × F →+ V × V := .mk' (fun c => (fun t => (N c).1 t, fun t => (N c).2 t)) fun c c' => by
    refine Prod.ext (funext fun t => ?_) (funext fun t => ?_)
    · show (N (c + c')).1 t = (N c).1 t + (N c').1 t
      simp only [N, numbers, value, BobKnows.answer, Prod.fst_add, Prod.snd_add, pad_add, ite_eq_left (Nat.le_of_lt_succ t.2)]
      split_ifs <;> ring
    · show (N (c + c')).2 t = (N c).2 t + (N c').2 t
      simp only [N, numbers, value, BobKnows.answer, Prod.fst_add, Prod.snd_add, pad_add, ite_eq_left (Nat.le_of_lt_succ t.2)]
      split_ifs <;> ring
  -- and the coins can be read off from any numbers.
  have onto : Function.Surjective L := fun ⟨x, y⟩ => by
    let drew (t : ℕ) := if t.bodd = (a ^^ f.j) then pad x t else pad x t - pad y (t + 1)
    let o (t : ℕ) := pad y t - if t.bodd = b then pad x t else -pad x t
    let c : V × V × F := (fun t => drew t, fun t => o t, pad x f.T)
    have hx {t} (le : t ≤ f.T) : (N c).1 t = pad x t := by
      simp only [N, c, numbers, value, ite_eq_left le, pad_eq drew le]
      by_cases h : t.bodd = (a ^^ f.j)
      · simp [h, drew]
      obtain rfl | lt := le.eq_or_lt
      · simp [h]
      have next : (t + 1).bodd = (a ^^ f.j) := by grind [Nat.bodd_succ]
      simp only [BobKnows.answer, pad_eq drew lt, pad_eq o lt]
      simp [-Nat.bodd_succ, h, lt.ne, drew, o, next]
    have hy {t} (le : t ≤ f.T) : (N c).2 t = pad y t := by
      refine (fitsBob _ t le).trans ?_
      rw [hx le]
      simp only [BobKnows.answer, c, pad_eq o le]
      simp [o]
    exact ⟨c, Prod.ext (funext fun t => (hx (Nat.le_of_lt_succ t.2)).trans (dite_eq_left t.2))
      (funext fun t => (hy (Nat.le_of_lt_succ t.2)).trans (dite_eq_left t.2))⟩
  have padded (c) : N c = (pad (L c).1, pad (L c).2) := by
    refine Prod.ext (funext fun t => ?_) (funext fun t => ?_) <;> by_cases le : t ≤ f.T
    exacts [(pad_eq _ le).symm, by simp [N, numbers, pad, le], (pad_eq _ le).symm, by simp [N, numbers, pad, le]]
  calc _ = law N := by rw [law_prod]; exact Law.bind_congr (unif V) fun x => (law_prod fun c : V × F => N (x, c)).symm
    _ = law fun p : V × V => (pad p.1, pad p.2) := (law_congr padded).trans (law_comp (law_of_surjective L onto) fun p => (pad p.1, pad p.2))
    _ = _ := law_pair pad pad

end EkexMemory
