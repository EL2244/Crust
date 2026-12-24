import OTThreshold.Privacy
import OTThreshold.Sanity.ChosenInputs

/-! # OT gives private computation that beats plain communication (Section 6.3)

Two random OTs give the parties shares of a bit of noise, which is `1` a quarter of the time and is hidden from both. By a
third OT, Bob gets the value of the function plus Alice's share. He adds his own share and announces the result. This is
private with the factor `3` and right three quarters of the time, which is above all three bounds of Theorem 15.2. -/

noncomputable section
namespace OTThreshold.Sanity
open Complexity Cryptography Filter ChosenInputs

namespace PrivateFromOT

section
variable {V : Type} [Coded V] {μ : ℕ → Law (V × F2)} {a : ℕ → V × V → F2 × F2} {D : ℕ → (V × V) × F2 → Law F2}

/-- The product of two bits, each of which is masked by a hidden bit. -/
def noise (a : V × V → F2 × F2) (p q : V × F2) : F2 := ((a (p.1, q.1)).1 + p.2) * ((a (p.1, q.1)).2 + q.2)

/-- The probability that the test accepts the two views and the bit `b` plus the noise. -/
def accepts (μ : Law (V × F2)) (a : V × V → F2 × F2) (D : (V × V) × F2 → Law F2) (b : F2) : ℝ :=
  μ.ex fun p => μ.ex fun q => (D ((p.1, q.1), b + noise a p q)).pr (· = 1)

/-- The same, with fresh noise of rate `1 / 4`. -/
def acceptsFresh (μ : Law (V × F2)) (D : (V × V) × F2 → Law F2) (b : F2) : ℝ :=
  μ.ex fun p => μ.ex fun q => 3 / 4 * (D ((p.1, q.1), b)).pr (· = 1) + 1 / 4 * (D ((p.1, q.1), b + 1)).pr (· = 1)

/-- Either hidden bit can be flipped unnoticed, and the four ways of flipping them average to fresh noise. -/
theorem noise_looks_fresh (hidden : Hidden .univ μ) (hμ : Samplable μ) (ha : Efficient a) (hD : PPT D) (b : F2) :
    Negligible fun κ => |accepts (μ κ) (a κ) (D κ) b - acceptsFresh (μ κ) (D κ) b| := by
  let run (κ : ℕ) (p q : V × F2) : Law F2 := D κ ((p.1, q.1), b + noise (a κ) p q)
  let flipped (i j : F2) (κ : ℕ) : ℝ :=
    (μ κ).ex fun p => (μ κ).ex fun q => (run κ (p.1, i + p.2) (q.1, j + q.2)).pr (· = 1)
  have first (j : F2) : Negligible fun κ => |flipped 0 j κ - flipped 1 j κ| :=
    negligibleOn_univ.1 <| one_time_pad hidden (fun _ p => p) (by efficient) 0 1
      (fun κ p => (μ κ).bind fun q => run κ p (q.1, j + q.2))
      (by unfold run noise; efficient [hμ.call, hD.call, ha.call])
  have second (i : F2) : Negligible fun κ => |flipped i 0 κ - flipped i 1 κ| := by
    simp only [flipped, fun κ j => (μ κ).ex_comm (μ κ) fun p q => (run κ (p.1, i + p.2) (q.1, j + q.2)).pr (· = 1)]
    exact negligibleOn_univ.1 <| one_time_pad hidden (fun _ q => q) (by efficient) 0 1
      (fun κ q => (μ κ).bind fun p => run κ (p.1, i + p.2) q)
      (by unfold run noise; efficient [hμ.call, hD.call, ha.call])
  refine ((second 0).add ((first 0).add (second 1))).of_le (.of_forall fun κ => ?_)
  have real : accepts (μ κ) (a κ) (D κ) b = flipped 0 0 κ := by simp only [accepts, flipped, run, zero_add]
  have fresh : acceptsFresh (μ κ) (D κ) b = (flipped 0 0 κ + flipped 0 1 κ + flipped 1 0 κ + flipped 1 1 κ) / 4 := by
    simp only [acceptsFresh, flipped, ← Law.ex_add, ← Law.ex_div_const]
    refine Law.ex_congr _ fun p => Law.ex_congr _ fun q => ?_
    simp only [run, noise, zero_add, add_left_comm _ (1 : F2)]
    generalize (a κ (p.1, q.1)).1 + p.2 = s, (a κ (p.1, q.1)).2 + q.2 = t
    rcases F2.eq_zero_or_one s with rfl | rfl <;> rcases F2.eq_zero_or_one t with rfl | rfl <;>
      simp only [CharTwo.add_self_eq_zero, add_zero, mul_zero, mul_one] <;> ring
  rw [abs_abs, real, fresh, abs_le]
  constructor <;>
    linarith [le_abs_self (flipped 0 0 κ - flipped 0 1 κ), neg_abs_le (flipped 0 0 κ - flipped 0 1 κ),
      le_abs_self (flipped 0 0 κ - flipped 1 0 κ), neg_abs_le (flipped 0 0 κ - flipped 1 0 κ),
      le_abs_self (flipped 1 0 κ - flipped 1 1 κ), neg_abs_le (flipped 1 0 κ - flipped 1 1 κ)]

/-- So the noise hides a bit up to the factor `3`. -/
theorem accepts_le (hidden : Hidden .univ μ) (hμ : Samplable μ) (ha : Efficient a) (hD : PPT D) (b b' : F2) :
    ∃ negl, Negligible negl ∧ ∀ κ, accepts (μ κ) (a κ) (D κ) b ≤ 3 * accepts (μ κ) (a κ) (D κ) b' + negl κ := by
  have fresh := noise_looks_fresh hidden hμ ha hD
  refine ⟨_, (fresh b).add ((fresh b').const_mul 3), fun κ => ?_⟩
  have odds : acceptsFresh (μ κ) (D κ) b ≤ 3 * acceptsFresh (μ κ) (D κ) b' := by
    simp only [acceptsFresh, ← Law.ex_const_mul]
    refine Law.ex_mono _ fun p => Law.ex_mono _ fun q => ?_
    have := (D κ ((p.1, q.1), 0)).pr_nonneg (· = 1)
    have := (D κ ((p.1, q.1), 1)).pr_nonneg (· = 1)
    rcases F2.eq_zero_or_one b with rfl | rfl <;> rcases F2.eq_zero_or_one b' with rfl | rfl <;>
      simp only [CharTwo.add_self_eq_zero, zero_add] <;> linarith
  linarith [le_abs_self (accepts (μ κ) (a κ) (D κ) b - acceptsFresh (μ κ) (D κ) b),
    neg_abs_le (accepts (μ κ) (a κ) (D κ) b' - acceptsFresh (μ κ) (D κ) b')]

/-- The test also sees a third view, and the bit `s` under the pad that is hidden from it. -/
def acceptsPadded (μ : Law (V × F2)) (a : V × V → F2 × F2) (T : ((V × V) × V) × F2 × F2 → Law F2) (s b : F2) : ℝ :=
  μ.ex fun p => μ.ex fun q => μ.ex fun r => (T (((p.1, q.1), r.1), s + r.2, b + noise a p q)).pr (· = 1)

theorem acceptsPadded_le (hidden : Hidden .univ μ) (hμ : Samplable μ) (ha : Efficient a)
    {T : ℕ → ((V × V) × V) × F2 × F2 → Law F2} (hT : PPT T) (s s' b b' : F2) : ∃ negl, Negligible negl ∧
      ∀ κ, acceptsPadded (μ κ) (a κ) (T κ) s b ≤ 3 * acceptsPadded (μ κ) (a κ) (T κ) s' b' + negl κ := by
  obtain ⟨negl, negligible, within⟩ := accepts_le hidden hμ ha
    (D := fun κ u => (μ κ).bind fun r => T κ ((u.1, r.1), s + r.2, u.2)) (by efficient [hμ.call, hT.call]) b b'
  have pad : Negligible fun κ => |acceptsPadded (μ κ) (a κ) (T κ) s b' - acceptsPadded (μ κ) (a κ) (T κ) s' b'| := by
    have last (κ : ℕ) (s : F2) : acceptsPadded (μ κ) (a κ) (T κ) s b' = (μ κ).ex fun r => (μ κ).ex fun p => (μ κ).ex fun q =>
        (T κ (((p.1, q.1), r.1), s + r.2, b' + noise (a κ) p q)).pr (· = 1) :=
      (Law.ex_congr _ fun _ => Law.ex_comm ..).trans (Law.ex_comm ..)
    simp only [last]
    exact negligibleOn_univ.1 <| one_time_pad hidden (fun _ r => r) (by efficient) s s'
      (fun κ r => (μ κ).bind fun p => (μ κ).bind fun q => T κ (((p.1, q.1), r.1), r.2, b' + noise (a κ) p q))
      (by unfold noise; efficient [hμ.call, hT.call, ha.call])
  refine ⟨_, negligible.add (pad.const_mul 3), fun κ => ?_⟩
  have : acceptsPadded (μ κ) (a κ) (T κ) s b ≤ 3 * acceptsPadded (μ κ) (a κ) (T κ) s b' + negl κ := within κ
  linarith [le_abs_self (acceptsPadded (μ κ) (a κ) (T κ) s b' - acceptsPadded (μ κ) (a κ) (T κ) s' b')]

end

/-- Alice's share of the noise, from her bits in two OTs. -/
def shareA (m m' : Sent) : F2 := (m 0 + m 1) * (m' 0 + m' 1) + m 0 + m' 0

/-- Bob's share. -/
def shareB (r r' : Received) : F2 := r.1 * r'.1 + r.2 + r'.2

/-- What is said after the three OTs, in which Alice got `m`, `m'`, `n` and Bob got `r`, `r'`, `t`. Alice's input is the row
`g` of the function, and Bob's is `y`. The last bit is the output. -/
def said (g : Sent) (y : F2) (m m' n : Sent) (r r' t : Received) : (F2 × Sent) × F2 :=
  let two := twoMessages (fun j => g j + shareA m m', n) (y, t.1)
  (two, two.2 y + t.2 + shareB r r')

/-- If the OTs are right, the output is `g y` plus a product that Alice cannot compute without Bob's choices. -/
theorem said_forAlice (g : Sent) (y : F2) (m m' n : Sent) (c c' d : F2) :
    said g y m m' n (c, m c) (c', m' c') (d, n d) = ((y + d, masked (fun j => g j + shareA m m') n (y + d)),
      g y + (m' 0 + m' 1 + c) * (m 0 + m 1 + c')) := by
  have shares : shareB (c, m c) (c', m' c') = (m' 0 + m' 1 + c) * (m 0 + m 1 + c') + shareA m m' := by decide +revert
  simp only [said, twoMessages, masked_eq, ite_true, shares]
  generalize g y = a, shareA m m' = b, n d = e, (m' 0 + m' 1 + c) * (m 0 + m 1 + c') = f
  rw [show a + b + e + e + (f + b) = a + f by decide +revert]

/-- Alice's message, in terms of the noisy value `b`, the padded bit `s`, and what Bob knows. -/
def answer (y s b share pad : F2) : Sent := fun j => if j = y then b + share + pad else s + b + share

/-- Bob cannot compute the noise without the bits that he did not choose. -/
theorem masked_forBob (g : Sent) (y : F2) (m m' n : Sent) (c c' d : F2) :
    masked (fun j => g j + shareA m m') n (y + d) = answer y (g (1 - y) + g y + n (1 - d))
      (g y + (m c + c' + m (1 - c)) * (m' c' + c + m' (1 - c'))) (shareB (c, m c) (c', m' c')) (n d) := by
  have shares : shareA m m' = (m c + c' + m (1 - c)) * (m' c' + c + m' (1 - c')) + shareB (c, m c) (c', m' c') := by
    decide +revert
  rw [masked_eq, shares]
  generalize (m c + c' + m (1 - c)) * (m' c' + c + m' (1 - c')) = e, shareB _ _ = s, n d = pad, n (1 - d) = pad'
  decide +revert

variable {ot : ℕ → Protocol Sent Received}

/-- The row of the function that belongs to Alice's input. -/
def row (φ : Str 1 → Str 1 → F2) (x : Str 1) : Sent := fun j => φ x fun _ => j

/-- A party's coins for the three OTs. -/
abbrev Tapes (ot : ℕ → Protocol Sent Received) (κ : ℕ) := Str (ot κ).coins × Str (ot κ).coins × Str (ot κ).coins

theorem efficient_table (ppt : IsPPT ot) (φ : Str 1 → Str 1 → F2) :
    Efficient fun κ (x : (Str 1 × Tapes ot κ) × (List Message × List Message) × List Message) =>
      ((fun j => row φ x.1.1 j + shareA ((ot κ).outA ⟨(), .ofFn x.1.2.1, x.2.1.1⟩)
        ((ot κ).outA ⟨(), .ofFn x.1.2.2.1, x.2.1.2⟩) : Sent), (ot κ).outA ⟨(), .ofFn x.1.2.2.2, x.2.2⟩) := by
  have coins := ppt.coins.ptime
  unfold shareA
  efficient [ppt.outA.call, ptime_table (row φ)]

theorem efficient_choice (ppt : IsPPT ot) :
    Efficient fun κ (y : (Str 1 × Tapes ot κ) × (List Message × List Message) × List Message) =>
      (y.1.1 0, ((ot κ).outB ⟨(), .ofFn y.1.2.2.2, y.2.2⟩).1) := by
  have coins := ppt.coins.ptime
  efficient [ppt.outB.call]

/-- The output, which Bob computes from his input, his coins and the messages. -/
def result (ot : ℕ → Protocol Sent Received) (κ : ℕ)
    (y : (Str 1 × Tapes ot κ) × ((List Message × List Message) × List Message) × F2 × Sent) : F2 :=
  y.2.2.2 (y.1.1 0) + ((ot κ).outB ⟨(), .ofFn y.1.2.2.2, y.2.1.2⟩).2 +
    shareB ((ot κ).outB ⟨(), .ofFn y.1.2.1, y.2.1.1.1⟩) ((ot κ).outB ⟨(), .ofFn y.1.2.2.1, y.2.1.1.2⟩)

theorem efficient_result (ppt : IsPPT ot) : Efficient (result ot) := by
  have coins := ppt.coins.ptime
  unfold result shareB
  efficient [ppt.outB.call]

/-- This is a PPT protocol. A party's view is an efficient function `seen` of its input, its views of the OTs and what is
said after them. -/
theorem exists_protocol (ppt : IsPPT ot) (φ : Str 1 → Str 1 → F2) :
    ∃ (π : ℕ → ProtocolWithInputs (Str 1) (Str 1) F2 F2)
      (seen : ℕ → Str 1 × ((View Unit × View Unit) × View Unit) × (F2 × Sent) × F2 → View (Str 1)),
      IsPPT π ∧ Efficient seen ∧ ∀ κ x y (ψ : View (Str 1) → View (Str 1) → F2 → F2 → ℝ),
        (((π κ).views x y).ex fun u => ψ u.1 u.2 ((π κ).outA u.1) ((π κ).outB u.2)) =
          ((ot κ).views () ()).ex fun v => ((ot κ).views () ()).ex fun w => ((ot κ).views () ()).ex fun z =>
            let s := said (row φ x) (y 0) ((ot κ).outA v.1) ((ot κ).outA w.1) ((ot κ).outA z.1)
              ((ot κ).outB v.2) ((ot κ).outB w.2) ((ot κ).outB z.2)
            ψ (seen κ (x, ((v.1, w.1), z.1), s)) (seen κ (y, ((v.2, w.2), z.2), s)) s.2 s.2 := by
  have coins := ppt.coins.ptime
  let history (κ : ℕ) (r s : Str (ot κ).coins) := (ot κ).history () () (.ofFn r) (.ofFn s) (ot κ).rounds
  let sent (κ : ℕ) (r s : Str (ot κ).coins) := (ot κ).outA ⟨(), .ofFn r, history κ r s⟩
  let received (κ : ℕ) (r s : Str (ot κ).coins) := (ot κ).outB ⟨(), .ofFn s, history κ r s⟩
  have first := ppt.talks.comp (fun κ (x : Str 1 × Tapes ot κ) => ((), .ofFn x.2.1))
    (fun κ (y : Str 1 × Tapes ot κ) => ((), .ofFn y.2.1)) (by ptime) (by ptime)
  have second := ppt.talks.comp (fun κ (x : Str 1 × Tapes ot κ) => ((), .ofFn x.2.2.1))
    (fun κ (y : Str 1 × Tapes ot κ) => ((), .ofFn y.2.2.1)) (by ptime) (by ptime)
  have third := ppt.talks.comp (fun κ (x : Str 1 × Tapes ot κ) => ((), .ofFn x.2.2.2))
    (fun κ (y : Str 1 × Tapes ot κ) => ((), .ofFn y.2.2.2)) (by ptime) (by ptime)
  have announce : Talks enc (fun _ => 1) fun (_ : ℕ) (_ : Unit) (t : F2) => t := .bobSends .var
  have transfer := ((first.pair second).pair third).seq talks_twoMessages
    (fun κ x y => (fun j => row φ x.1 j + shareA (sent κ x.2.1 y.2.1) (sent κ x.2.2.1 y.2.2.1), sent κ x.2.2.2 y.2.2.2))
    (fun κ x y => (y.1 0, (received κ x.2.2.2 y.2.2.2).1))
    (fun _ _ _ hκ h => (efficient_table ppt φ).call hκ h) fun _ _ _ hκ h => (efficient_choice ppt).call hκ h
  have talks := transfer.seq announce (fun _ _ _ => ())
    (fun κ x y => result ot κ (y, ((history κ x.2.1 y.2.1, history κ x.2.2.1 y.2.2.1), history κ x.2.2.2 y.2.2.2),
      twoMessages (fun j => row φ x.1 j + shareA (sent κ x.2.1 y.2.1) (sent κ x.2.2.1 y.2.2.1), sent κ x.2.2.2 y.2.2.2)
        (y.1 0, (received κ x.2.2.2 y.2.2.2).1)))
    (fun _ _ _ _ _ => .const _) fun _ _ _ hκ h => (efficient_result ppt).call hκ h
  obtain ⟨π, tape, write, hπ, htape, hwrite, runs⟩ := talks.exists_protocol (inA := fun _ x => x) (inB := fun _ y => y)
    (by ptime) (by ptime) (.prod (.str coins) (.prod (.str coins) (.str coins))) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (outA := fun _ x => x.2.2) (outB := fun _ y => y.2.2) (by efficient) (by efficient)
  refine ⟨π, fun κ u => ⟨u.1,
    tape κ (fun i => u.2.1.1.1.tape.getD i 0, fun i => u.2.1.1.2.tape.getD i 0, fun i => u.2.1.2.tape.getD i 0),
    write κ ((((u.2.1.1.1.messages, u.2.1.1.2.messages), u.2.1.2.messages), u.2.2.1), u.2.2.2)⟩, hπ,
    by efficient [htape.call, hwrite.call], fun κ x y ψ => ?_⟩
  obtain ⟨-, views, outputs⟩ := runs κ
  simp only [views, Law.ex_map, Law.ex_prod, fun r s => (outputs (x, r) (y, s)).1, fun r s => (outputs (x, r) (y, s)).2,
    ProtocolWithInputs.ex_views, randomTape, ex_law, ex_unif_pair]
  refine Law.ex_congr _ fun r₁ => ((Law.ex_congr _ fun r₂ => Law.ex_comm _ _ _).trans (Law.ex_comm _ _ _)).trans ?_
  refine Law.ex_congr _ fun s₁ => Law.ex_congr _ fun r₂ => (Law.ex_comm _ _ _).trans ?_
  simp [said, result, history, sent, received]

/-- What Bob would have received in the execution `v`, had there been no error. -/
def due (π : Protocol Sent Received) (v : View Unit × View Unit) : Received := ((π.outB v.2).1, π.outA v.1 (π.outB v.2).1)

/-- Unless one of the OTs errs, Bob has the bits that he chose. -/
theorem abs_sub_le_error (π : Protocol Sent Received)
    {ψ : View Unit → View Unit → View Unit → Received → Received → Received → ℝ}
    (nonneg : ∀ v w z r r' t, 0 ≤ ψ v w z r r' t) (le_one : ∀ v w z r r' t, ψ v w z r r' t ≤ 1) :
    |((π.views () ()).ex fun v => (π.views () ()).ex fun w => (π.views () ()).ex fun z =>
        ψ v.1 w.1 z.1 (π.outB v.2) (π.outB w.2) (π.outB z.2)) -
      (π.views () ()).ex fun v => (π.views () ()).ex fun w => (π.views () ()).ex fun z =>
        ψ v.1 w.1 z.1 (due π v) (due π w) (due π z)| ≤ 3 * π.source.error := by
  let wrong (v : View Unit × View Unit) : ℝ := if (π.outB v.2).2 ≠ π.outA v.1 (π.outB v.2).1 then 1 else 0
  have error : π.source.error = (π.views () ()).ex wrong := by
    simp only [Source.error, Source.outputs, Law.pr_eq, Law.ex_map, wrong]
  refine (Law.abs_ex_sub_le (e := fun v => wrong v + 2 * π.source.error) _ fun v =>
    (Law.abs_ex_sub_le (e := fun w => wrong v + wrong w + π.source.error) _ fun w =>
      (Law.abs_ex_sub_le (e := fun z => wrong v + wrong w + wrong z) _ fun z => ?_).trans_eq ?_).trans_eq ?_).trans_eq ?_
  · by_cases hv : (π.outB v.2).2 = π.outA v.1 (π.outB v.2).1 <;> by_cases hw : (π.outB w.2).2 = π.outA w.1 (π.outB w.2).1 <;>
      by_cases hz : (π.outB z.2).2 = π.outA z.1 (π.outB z.2).1
    · simp [wrong, due, ← hv, ← hw, ← hz]
    all_goals
      refine (abs_sub_le_of_nonneg_of_le (nonneg ..) (le_one ..) (nonneg ..) (le_one ..)).trans ?_
      norm_num [wrong, hv, hw, hz]
  all_goals
    simp only [Law.ex_add, Law.ex_const, ← error]
    try ring

end PrivateFromOT

open PrivateFromOT in
/-- **OT gives any function of two bits with the privacy factor `3` and any accuracy below `3 / 4`.** -/
theorem privatelyComputable_of_otExists (h : OTExists) (φ : Str 1 → Str 1 → F2) {ρ : ℝ} (lt : ρ < 3 / 4) :
    PrivatelyComputable φ (Real.log 3) ρ := by
  obtain ⟨ot, ppt, secure⟩ := h
  obtain ⟨π, seen, hπ, hseen, runs⟩ := exists_protocol ppt φ
  have views := ppt.generated.samplable
  have error := negligibleOn_univ.1 secure.error
  have forSender : Samplable fun κ => (ot κ).source.forSender := by
    dsimp only [Source.forSender]
    efficient [views.call, ppt.outB.call]
  have forReceiver : Samplable fun κ => (ot κ).source.forReceiver := by
    dsimp only [Source.forReceiver]
    efficient [views.call, ppt.outA.call, ppt.outB.call]
  let sums (κ : ℕ) (v : View Unit × View Unit) : F2 × F2 :=
    ((ot κ).outA v.2 0 + (ot κ).outA v.2 1, (ot κ).outA v.1 0 + (ot κ).outA v.1 1)
  have hsums : Efficient sums := by unfold sums; efficient [ppt.outA.call]
  -- Alice sees Bob's input only under the pad of his third choice, and the value only with the noise.
  let rebuilt (κ : ℕ) (g : Sent) (u : ((View Unit × View Unit) × View Unit) × F2 × F2) : (F2 × Sent) × F2 :=
    ((u.2.1, masked (fun j => g j + shareA ((ot κ).outA u.1.1.1) ((ot κ).outA u.1.1.2)) ((ot κ).outA u.1.2) u.2.1), u.2.2)
  have alice (κ : ℕ) (T : ((View Unit × View Unit) × View Unit) × (F2 × Sent) × F2 → Law F2) (g : Sent) (y : F2) :
      |(((ot κ).views () ()).ex fun v => ((ot κ).views () ()).ex fun w => ((ot κ).views () ()).ex fun z =>
          (T (((v.1, w.1), z.1), said g y ((ot κ).outA v.1) ((ot κ).outA w.1) ((ot κ).outA z.1)
            ((ot κ).outB v.2) ((ot κ).outB w.2) ((ot κ).outB z.2))).pr (· = 1)) -
        acceptsPadded (ot κ).source.forSender (sums κ) (fun u => T (u.1, rebuilt κ g u)) y (g y)| ≤
        3 * (ot κ).source.error := by
    have := abs_sub_le_error (ot κ) (ψ := fun v w z r r' t =>
      (T (((v, w), z), said g y ((ot κ).outA v) ((ot κ).outA w) ((ot κ).outA z) r r' t)).pr (· = 1))
      (fun _ _ _ _ _ _ => Law.pr_nonneg _ _) fun _ _ _ _ _ _ => Law.pr_le_one _ _
    simp only [due, said_forAlice] at this
    exact this
  refine ⟨π, hπ, fun x y => ?_, fun x y => ?_, fun x y y' _ D hD => ?_, fun x x' y _ D hD => ?_⟩
  · refine Negligible.zero.congr fun κ => ?_
    rw [Law.pr_eq, runs κ x y fun _ _ s t => if s ≠ t then 1 else 0]
    simp
  · have value : row φ x (y 0) = φ x y := congrArg (φ x) (funext fun i => congrArg y (Subsingleton.elim ..))
    have fresh := noise_looks_fresh (V := View Unit) secure.sender forSender hsums
      (D := fun _ u => .pure (u.2 + φ x y + 1)) (by efficient) (φ x y)
    filter_upwards [((fresh.add (error.const_mul 3)) 0).eventually_le_const (sub_pos.2 lt)] with κ small
    have near := alice κ (fun u => .pure (u.2.2 + φ x y + 1)) (row φ x) (y 0)
    have right (s : F2) : (if s = φ x y then 1 else 0 : ℝ) = (Law.pure (s + φ x y + 1)).pr (· = 1) := by
      rw [Law.pr_pure]
      refine if_congr ?_ rfl rfl
      generalize φ x y = t
      decide +revert
    have ideal : acceptsFresh (ot κ).source.forSender (fun u => .pure (u.2 + φ x y + 1)) (φ x y) = 3 / 4 := by
      rcases F2.eq_zero_or_one (φ x y) with h | h <;> simp [acceptsFresh, Law.pr_pure, h, CharTwo.add_self_eq_zero]
    have same : acceptsPadded (ot κ).source.forSender (sums κ)
        (fun u => .pure ((rebuilt κ (row φ x) u).2 + φ x y + 1)) (y 0) (row φ x (y 0)) =
        accepts (ot κ).source.forSender (sums κ) (fun u => .pure (u.2 + φ x y + 1)) (φ x y) := by
      simp only [acceptsPadded, accepts, rebuilt, value, Law.ex_const]
    rw [pow_zero, one_mul, ideal] at small
    rw [same] at near
    rw [Law.pr_eq, runs κ x y fun _ _ s _ => if s = φ x y then 1 else 0]
    simp only [right]
    linarith [(abs_le.1 near).1,
      neg_abs_le (accepts (ot κ).source.forSender (sums κ) (fun u => .pure (u.2 + φ x y + 1)) (φ x y) - 3 / 4)]
  · obtain ⟨negl, negligible, within⟩ := acceptsPadded_le (V := View Unit) secure.sender forSender hsums
      (T := fun κ u => D κ (seen κ (x, u.1, rebuilt κ (row φ x) u)))
      (by unfold rebuilt masked shareA; efficient [hD.call, hseen.call, ppt.outA.call]) (y 0) (y' 0)
      (row φ x (y 0)) (row φ x (y' 0))
    refine ⟨_, negligible.add (error.const_mul 12), fun κ => ?_⟩
    have real (y : Str 1) := runs κ x y fun u _ _ _ => (D κ u).pr (· = 1)
    have near (y : F2) := abs_le.1 (alice κ (fun u => D κ (seen κ (x, u))) (row φ x) y)
    simp only [Real.exp_log three_pos, Law.pr_bind, Law.ex_map, real]
    linarith [within κ, (near (y 0)).2, (near (y' 0)).1]
  · -- Bob sees the value only with the noise, and the rest of Alice's row only under the pad that he did not receive.
    let known (κ : ℕ) (v : (View Unit × F2) × View Unit × F2) : F2 × F2 :=
      (v.1.2 + ((ot κ).outB v.2.1).1, v.2.2 + ((ot κ).outB v.1.1).1)
    let table (κ : ℕ) (u : (((View Unit × F2) × View Unit × F2) × View Unit × F2) × F2 × F2) : Sent :=
      answer (y 0) u.2.1 u.2.2
        (shareB (((ot κ).outB u.1.1.1.1).1, u.1.1.1.2) (((ot κ).outB u.1.1.2.1).1, u.1.1.2.2)) u.1.2.2
    have htable : Efficient table := by unfold table answer shareB; efficient [ppt.outB.call]
    obtain ⟨negl, negligible, within⟩ := acceptsPadded_le (V := View Unit × F2) secure.receiver forReceiver (a := known)
      (by unfold known; efficient [ppt.outB.call])
      (T := fun κ u => D κ (seen κ (y, ((u.1.1.1.1, u.1.1.2.1), u.1.2.1), (y 0 + ((ot κ).outB u.1.2.1).1, table κ u),
        table κ u (y 0) + ((ot κ).outB u.1.2.1).2 + shareB ((ot κ).outB u.1.1.1.1) ((ot κ).outB u.1.1.2.1))))
      (by unfold shareB; efficient [hD.call, hseen.call, htable.call, ppt.outB.call])
      (row φ x (1 - y 0) + row φ x (y 0)) (row φ x' (1 - y 0) + row φ x' (y 0)) (row φ x (y 0)) (row φ x' (y 0))
    refine ⟨negl, negligible, fun κ => ?_⟩
    have real (x : Str 1) := runs κ x y fun _ u _ _ => (D κ u).pr (· = 1)
    simp only [Real.exp_log three_pos, Law.pr_bind, Law.ex_map, real, said, twoMessages]
    simpa only [acceptsPadded, noise, known, table, Source.forReceiver, Law.ex_map, ← masked_forBob] using within κ

/-- So at the factor `3`, XOR has an accuracy between `5 / 8` and `3 / 4` exactly when OT exists. -/
theorem privatelyComputable_xor_iff {ρ : ℝ} (above : 5 / 8 < ρ) (below : ρ < 3 / 4) :
    PrivatelyComputable XOR (Real.log 3) ρ ↔ OTExists :=
  ⟨(privacy_needs_ot _ ρ (Real.log_pos (by norm_num))).1 (by rw [Real.exp_log three_pos, xorAccuracy]; linarith),
    fun h => privatelyComputable_of_otExists h _ below⟩

/-- The same holds for AND between `59 / 84` and `3 / 4`. -/
theorem privatelyComputable_and_iff {ρ : ℝ} (above : 59 / 84 < ρ) (below : ρ < 3 / 4) :
    PrivatelyComputable AND (Real.log 3) ρ ↔ OTExists :=
  ⟨fun h => ((privacy_needs_ot _ ρ (Real.log_pos (by norm_num))).2 1 AND ⟨⟨0, 1, 1, by decide⟩, 1, 0, 1, by decide⟩ h).2
    (by rw [Real.exp_log three_pos, nearlyBestAccuracy]; linarith), fun h => privatelyComputable_of_otExists h _ below⟩

end OTThreshold.Sanity
