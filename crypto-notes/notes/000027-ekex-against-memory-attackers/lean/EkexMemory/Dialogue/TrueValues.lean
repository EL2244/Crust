import EkexMemory.Definitions.Values
import EkexMemory.Dialogue.Series

/-!
# What the parties know

Each number of a dialogue has a *true value*, a public linear function of the values xₜ, yₜ of the form. A party that does not
copy knows the true values of its own numbers. One that copies knows only how they differ from the preceding ones, so it passes
on their errors. The true value of the last number is zero.
-/

noncomputable section
namespace EkexMemory
open PowerSeries

/-- The sequences (xₜ) and (yₜ) of one form. -/
abbrev Numbers (F : Type) : Type := (ℕ → F) × (ℕ → F)

namespace Dialogue
variable {F : Type} [Field F] {T : ℕ} {N : Numbers F} {A : AliceKnows F} {B : BobKnows F} {a' g : Bool}

/-- The numbers are related as Alice thinks they are. In particular, she has decoded correctly. -/
structure FitsAlice (T : ℕ) (a' : Bool) (A : AliceKnows F) (N : Numbers F) : Prop where
  drew : ∀ t ≤ T, t.bodd = a' → N.1 t = A.drew t
  relayed : ∀ t < T, t.bodd ≠ a' → N.1 t = N.2 (t + 1) + A.drew t
  decoded : a' = false → A.decoded = N.2 0

/-- The numbers are related as Bob thinks they are. -/
def FitsBob (T : ℕ) (B : BobKnows F) (N : Numbers F) : Prop := ∀ t ≤ T, N.2 t = B.answer t (N.1 t)

/-- The sequence with the terms σₜ xₜ. -/
def signed (g : Bool) (x : ℕ → F) : F⟦X⟧ := mk fun t => σ g t * x t

/-- The numbers D*ₜ, as a series. -/
def trueSeries (g : Bool) (N : Numbers F) : F⟦X⟧ :=
  (mk fun t => σ g (t + 1) * N.2 t) - signed g N.1 - X * (signed g N.1 + Λ * signed g N.1)

/-- The series 1 / (1 + Λ). -/
def J : F⟦X⟧ := 1 - halfX * (1 - Λ)

/-- Alice knows D*ₜ at the times `t ≡ a'`. -/
theorem FitsAlice.knows (h : FitsAlice T a' A N) : HasParity T (!a') (aliceSeries A g - trueSeries g N) := by
  intro t le ht
  replace ht : t.bodd = a' := by simpa using ht
  have hx := h.drew t le ht
  obtain _ | t := t
  · simp only [aliceSeries, trueSeries, map_sub, coeff_zero_X_mul, signed, coeff_mk, hx, h.decoded ht.symm]
    ring
  have differ : HasParity T (!a') (signed g A.drew - signed g N.1) := fun s le hs => by
    simp [signed, h.drew s le (by simpa using hs)]
  have same := HasParity.Λ.mul differ t (by omega) (by simp [← ht])
  simp only [mul_sub, map_sub, signed] at same
  simp only [aliceSeries, trueSeries, map_sub, map_add, coeff_succ_X_mul, signed, coeff_mk, hx, h.relayed t le (by simp [← ht]),
    show (σ g (t + 1 + 1) : F) = σ g t by simp [σ]]
  linear_combination -same

variable [NeZero (2 : F)]

/-- Bob knows the terms of D* / (1 + Λ) at the times `t ≡ b + g`. -/
theorem FitsBob.knows (h : FitsBob T B N) : HasParity T (!(B.b ^^ g)) (bobSeries B g - J * trueSeries g N) := by
  -- Split σₜ xₜ into the terms that he leaves alone and the terms that he negates.
  let part (c : Bool) : F⟦X⟧ := mk fun t => if t.bodd = c then σ g t * N.1 t else 0
  have parts (c) : HasParity T c (part c) := fun t _ ne => by simp [part, ne]
  set m := B.b ^^ g with hm
  have split : signed g N.1 = part m + part (!m) := by
    ext t
    simp only [signed, part, map_add, coeff_mk]
    cases t.bodd <;> cases m <;> simp
  set Z := (mk fun t => σ g (t + 1) * B.o t) - (mk fun t => σ g (t + 1) * N.2 t) + part m - part (!m) with hZ
  have vanishes : HasParity T (!m) (J * Z) := fun t le _ => coeff_mul_eq_zero fun i s e => .inr <| by
    simp only [hZ, hm, part, map_add, map_sub, coeff_mk, h s (by omega), BobKnows.answer, σ, Nat.bodd_succ]
    cases s.bodd <;> cases B.b <;> cases g <;> simp
  have : bobSeries B g - J * trueSeries g N = J * Z + part (!m) + part (!m) + X * Λ * part (!m) + X * part m := by
    rw [bobSeries, trueSeries, hZ, split, J, X_eq_two_mul]
    linear_combination 2 * halfX * (part m + part (!m)) * Λ_eq (F := F)
  rw [this]
  refine (((vanishes.add (parts _)).add (parts _)).add ?_).add ?_
  · simpa using (HasParity.X.mul .Λ).mul (parts (!m))
  · simpa using HasParity.X.mul (parts m)

/-- The true value of number `i` in a dialogue about `v`. -/
def trueValue (f : Form) (v g : Bool) (N : Numbers F) (i : ℕ) : F :=
  coeff f.T (if aliceSends f v i then series 1 (-halfX) i * trueSeries g N else series 1 Λ i * (J * trueSeries g N))

omit [NeZero (2 : F)] in
theorem trueValue_last (f : Form) (v g : Bool) (N : Numbers F) : trueValue f v g N (f.T + 1) = 0 := by
  have half : (X : F⟦X⟧) ∣ halfX := dvd_mul_left _ _
  have vanishes {odd : F⟦X⟧} (h : X ∣ odd) (G : F⟦X⟧) : coeff f.T (series 1 odd (f.T + 1) * G) = 0 := by
    obtain ⟨H, e⟩ := X_pow_dvd_series (f := 1) h (f.T + 1)
    rw [e, mul_assoc, coeff_X_pow_mul', ite_eq_right (by omega)]
  unfold trueValue
  split
  exacts [vanishes (dvd_neg.2 half) _, vanishes (by rw [Λ_eq]; exact half.mul_right _) _]

theorem aliceSends_succ (f : Form) (v : Bool) (i : ℕ) : aliceSends f v (i + 1) = !aliceSends f v i := by
  simp [aliceSends, ← add_assoc]

theorem bodd_eq_aliceSends (f : Form) (v : Bool) (i : ℕ) : (f.T + i).bodd = (v ^^ f.j ^^ aliceSends f v i) := by
  unfold aliceSends
  cases (f.T + i).bodd <;> cases (v ^^ f.j) <;> rfl

/-- The errors of all numbers, if Alice's number `l` has the error `G (l + 1)`. Bob's errors vanish, or repeat hers if he asks. -/
def errors (f : Form) (v asks : Bool) (G : ℕ → F) (i : ℕ) : F :=
  if aliceSends f v i then G (i / 2 + 1) else if asks then G ((i + 1) / 2) else 0

/-- **Every number is its true value plus an error.** Alice's errors are those that she adds, except that they accumulate if
both parties copy. -/
theorem exchange_eq {f : Form} {a v asks : Bool} {e G : ℕ → F} {start : F} (hA : FitsAlice f.T (a ^^ f.j) A N)
    (hB : FitsBob f.T B N) (hg : g = (v ^^ f.j ^^ asks ^^ B.b)) (hG : ∀ k, G (k + 1) = (if a = v ∧ asks then G k else 0) + e (k + 1))
    (first : (if aliceSends f v 0 then a = v else asks) → start = trueValue f v g N 0 + errors f v asks G 0) :
    exchange (fun i => if aliceSends f v i then alice f.T A g (a == v) e else bob f.T B g asks) start =
      trueValue f v g N + errors f v asks G := by
  have bit : (B.b ^^ g) = (v ^^ f.j ^^ asks) := by rw [hg]; cases B.b <;> simp
  have turn := bodd_eq_aliceSends f v
  have aliceValue (i) (sends : aliceSends f v i = true) (ne : a ≠ v) :
      coeff f.T (series 1 (-halfX) i * aliceSeries A g) = trueValue f v g N i := by
    rw [trueValue, ite_eq_left sends]
    exact (HasParity.one.series HasParity.halfX.neg i).coeff_mul_congr hA.knows (by simp [turn, sends, Bool.eq_not_of_ne ne])
  have bobValue (i) (sends : aliceSends f v i = false) (quiet : asks = false) :
      coeff f.T (series 1 Λ i * bobSeries B g) = trueValue f v g N i := by
    rw [trueValue, ite_eq_right (by simp [sends])]
    exact (HasParity.one.series .Λ i).coeff_mul_congr hB.knows (by rw [turn, sends, bit, quiet])
  have aliceStep (i) (sends : aliceSends f v i = false) (eq : a = v) :
      coeff f.T (series (ω - 1) (-halfX) i * aliceSeries A g) = trueValue f v g N (i + 1) - trueValue f v g N i := by
    rw [((HasParity.ω.sub .one).series HasParity.halfX.neg i).coeff_mul_congr hA.knows (by simp [turn, sends, eq])]
    simp only [trueValue, aliceSends_succ, sends, ← map_sub, series, succ_div_two, Nat.bodd_succ]
    congr 1
    cases i.bodd <;> simp [J, pow_succ] <;> generalize (ω : F⟦X⟧) ^ (i / 2) = w <;> rw [ω]
    · ring
    · linear_combination w * trueSeries g N * Λ_eq (F := F)
  have bobStep (i) (sends : aliceSends f v i = true) (loud : asks = true) :
      coeff f.T (series (-1) halfX i * bobSeries B g) = trueValue f v g N (i + 1) - trueValue f v g N i := by
    rw [(HasParity.one.neg.series .halfX i).coeff_mul_congr hB.knows (by rw [turn, sends, bit, loud])]
    have undo : trueSeries g N = (1 + Λ) * (J * trueSeries g N) := by rw [J]; linear_combination -trueSeries g N * Λ_eq (F := F)
    simp only [trueValue, aliceSends_succ, sends, ← map_sub, series, succ_div_two, Nat.bodd_succ]
    generalize J * trueSeries g N = D at undo ⊢
    congr 1
    cases i.bodd <;> simp [undo, pow_succ] <;> generalize (ω : F⟦X⟧) ^ (i / 2) = w
    · ring
    · rw [ω]; ring
  funext i
  induction i with
  | zero =>
    have := hG 0
    cases sends : aliceSends f v 0 <;> simp only [exchange, sends, alice, bob, errors, Pi.add_apply] at first ⊢ <;> grind
  | succ i ih =>
    have half : (i + 1 + 1) / 2 = i / 2 + 1 := by omega
    rw [exchange, ih]
    cases sends : aliceSends f v i <;> simp only [aliceSends_succ, sends, alice, bob, errors, Pi.add_apply, half]
    · by_cases copies : a = v
      · simp [copies, aliceStep i sends copies, hG ((i + 1) / 2)]
        ring
      · simp [copies, aliceValue (i + 1) (by simp [aliceSends_succ, sends]) copies, hG ((i + 1) / 2)]
    · cases copies : asks
      · simp [bobValue (i + 1) (by simp [aliceSends_succ, sends]) copies]
      · simp [bobStep i sends copies]
        ring

end Dialogue
end EkexMemory
