import EkexMemory.Run.Stories
import EKEX.Cost

/-! # A circuit can draw the tale of an agreeing run

It draws a script by walking down the strategy, and repeats this until the parties agree. The true values of the dialogues are
linear in the trace. -/

noncomputable section
namespace EkexMemory
open Complexity EKEX Dialogue
variable {last : ℕ}

/-- A law that a circuit of `s` gates can draw from. -/
abbrev Drawn {β : Type} [Bits β] (μ : Law β) (s : ℕ) : Prop := Samples (fun _ : Unit => μ) s

/-- A circuit tosses a coin and draws from one of two laws. -/
theorem drawn_either {β : Type} [Bits β] {s : ℕ} (size : len β ≤ 2 ^ 20) (μ : Law Bool) {f : Bool → Law β} (h : ∀ b, Drawn (f b) s) :
    Drawn (μ.bind f) (2 * s + 2 ^ 23) :=
  ((Samples.bool μ).bind (L := fun _ => f) ((Samples.ite (P := fun y : Unit × Bool => y.2 = true) (u := 100) (by circuit)
    ((h true).after (t := 100) (fun _ => ()) (by circuit)) ((h false).after (t := 100) (fun _ => ()) (by circuit)) size).congr
      fun y => show f y.2 = if y.2 = true then f true else f false by cases y.2 <;> rfl)).mono (by omega)

/-- A circuit walks down a strategy by drawing along all of its branches. -/
theorem drawn_play {D : Type} [Bits D] (size : len D ≤ 2 ^ 12) (q : ℚ) (a : Bool) {n : ℕ} (few : n ≤ 8) (S : Strategy n)
    (messages : Fin n → Topic → Bool → Ending → Law D) (h : ∀ i Q asks d, Drawn (messages i Q asks d) (2 ^ 46)) (w e) :
    Drawn (S.play q (fun i Q asks => (Q.endings q a asks).bind fun d => (messages i Q asks d).map (·, d)) w e) (5 ^ n * 2 ^ 49) := by
  induction n generalizing w e with
  | zero =>
    cases S with
    | discard => rw [Strategy.play, Law.pure_eq, Drawn]; circuit
    | leaf r => rw [Strategy.play, Drawn]; circuit
  | succ n ih =>
    have one : 1 ≤ 5 ^ n := Nat.one_le_pow _ _ (by decide)
    have fewer : n ≤ 7 := by omega
    have short : len (Dialogues (n + 1) D × Option Bool) ≤ 2 ^ 20 := by clear ih h; circuit
    cases S with
    | discard => rw [Strategy.play]; exact (Samples.pure (s := 2 ^ 21) (by clear ih h; circuit)).mono (by omega)
    | node Q ask c o₁ o₀ =>
      have join (d : Ending) : HasCirc (fun y : Unit × D × Dialogues n D × Option Bool =>
          (Matrix.vecCons (some (y.2.1, d)) y.2.2.1, y.2.2.2)) (2 ^ 21) := by clear ih h; circuit
      have branch (asks d) := ((h 0 Q asks d).prod (ih (by omega) (Strategy.child c o₁ o₀ d) (fun i => messages i.succ)
        (fun i => h i.succ) (w.after q Q ask d) (e.after Q.v asks d))).map
          (f := fun _ y => (Matrix.vecCons (some (y.1, d)) y.2.1, y.2.2)) (join d)
      refine ((drawn_either short (coin (ask e).value) fun asks => drawn_either short (coin (Q.opens q a asks)) fun opened =>
        branch asks (if opened then .opened asks else .closed)).mono (by omega)).congr fun _ => ?_
      exact Law.ext' (Strategy.ex_play_node _ _ _ _ _ _ _ _)

/-- The first 66 of the errors with which Alice forces a dialogue. She never needs more. -/
theorem drawn_newton (ϱ : ℝ) (n : ℕ) : Drawn ((coefficients (F := 𝔽) ϱ n).map fun u (k : Fin 66) => newton u k) ((n + 1) * 2 ^ 38) := by
  induction n with
  | zero => exact Samples.pure (f := fun _ (_ : Fin 66) => (0 : 𝔽)) (by circuit)
  | succ n ih =>
    obtain ⟨nonzero, h⟩ : ∃ μ, μ = (unif 𝔽).cond (· ≠ 0) := ⟨_, rfl⟩
    let step (e : Fin 66 → 𝔽) : Law (Fin 66 → 𝔽) := (coin ϱ).bind fun more =>
      if more then law fun (c : 𝔽) (k : Fin 66) => c + ∑ i ∈ Finset.range k, e (Fin.ofNat 66 i) else nonzero.map fun c _ => c
    refine ((ih.bind (L := fun _ => step) (t := 2 ^ 38) (by clear ih h; circuit [step])).mono (by omega)).congr fun _ => ?_
    refine Law.ext' fun φ => (ex_coefficients_succ ϱ n fun e => φ fun k => e k).trans (Eq.trans ?_ (Law.ex_comm (coin ϱ) (coefficients ϱ n) _))
    refine Law.ex_congr _ ?_
    rintro (_ | _)
    · rw [← h]; exact (Law.ex_const _ _).symm
    refine Law.ex_congr (coefficients ϱ n) fun u => Law.ex_congr (unif 𝔽) fun c => congrArg φ (funext fun k => ?_)
    exact congrArg (c + ·) (Finset.sum_congr rfl fun i hi =>
      congrArg (newton u) (val_ofNat_of_le (by have := Finset.mem_range.1 hi; omega)).symm)

theorem drawn_errors (few : last ≤ 127) (f : Form) (early : f.T ≤ 128) (Q : Topic) (d : Ending) :
    Drawn ((errorsGiven (F := 𝔽) f Q d).map fun ε (k : Fin (last + 3)) => ε k) (2 ^ 45) := by
  cases d with
  | closed | discard => exact Samples.pure (f := fun _ (_ : Fin (last + 3)) => (0 : 𝔽)) (by circuit)
  | opened asked =>
    simp only [errorsGiven, forcingErrors, Law.map_map]
    generalize ((Q.γ.value : ℝ) / _) = ϱ
    refine (((drawn_newton ϱ (f.T / 2 + 3)).map (t := 2 ^ 30) (f := fun _ e (k : Fin (last + 3)) =>
      errors f Q.v asked (fun i => e (Fin.ofNat 66 i)) k) (by circuit [errors])).mono (by omega)).congr fun _ => ?_
    rw [Law.map_map]
    refine Law.map_congr _ fun u => funext fun k => ?_
    simp only [errors, val_ofNat_of_le (show k.val / 2 + 1 ≤ 65 by omega), val_ofNat_of_le (show (k.val + 1) / 2 ≤ 65 by omega)]

/-- A line of a script, with as many errors as there can be numbers. -/
abbrev Row (last : ℕ) : Type := (Bool × Bool) × (Fin (last + 3) → 𝔽)

def rows (last : ℕ) (l : Dialogues 8 (Line 𝔽)) : Dialogues 8 (Row last) := fun i =>
  (l i).map fun d => (((d.1.v, d.1.g), fun k => d.1.errors k), d.2)

/-- Scripts are drawn until the parties agree. -/
theorem drawn_script (few : last ≤ 127) {S : Strategy 8} (often : 1 / 2 ≤ S.agrees) (a b) :
    Drawn (((script 𝔽 S (last + 1) a b).cond (·.2 = some a)).map fun l => rows last l.1) (2 ^ 81) := by
  have all : Drawn ((script 𝔽 S (last + 1) a b).map fun l => (rows last l.1, l.2)) (5 ^ 8 * 2 ^ 49) :=
    (drawn_play (D := Row last) (by circuit) (accident 𝔽) a le_rfl S _ (fun i Q asks d =>
      ((drawn_errors few (form (last + 1) i) (by have := form_time last i; omega) Q d).map (t := 2 ^ 20)
        (f := fun _ ε => ((Q.v, Q.v ^^ (form (last + 1) i).j ^^ asks ^^ b i), ε)) (by circuit)).mono (by norm_num)) .initial .nothing).congr
      fun _ => (S.play_map (fun i => lineTalk (form (last + 1) i) a (b i))
        (fun _ l => (((l.v, l.g), fun k => l.errors k) : Row last)) .initial .nothing).symm
  have agreeing := Samples.cond (E := fun _ l => l.2 = some a) (t := 2 ^ 20) (l := 2 ^ 20) 2
    (fun _ => by rw [Law.pr_map, pr_script, keeps_self]; unfold Strategy.agrees at often; push_cast; linarith) all
    (by clear all; circuit) (by clear all; circuit)
  rw [Law.cond_map] at agreeing
  have := (agreeing.map (f := fun _ l => l.1) (Circuit.first (Circuit.second Circuit.input))).mono (t := 2 ^ 81) (by norm_num)
  simpa only [Law.map_map] using this

theorem trueValue_linear (f : Form) (v g : Bool) (k : ℕ) :
    ∃ α β : ℕ → 𝔽, ∀ N, trueValue f v g N k = ∑ t ∈ Finset.range (f.T + 1), (α t * N.1 t + β t * N.2 t) := by
  let G : PowerSeries 𝔽 := if aliceSends f v k then series 1 (-halfX) k else series 1 Dialogue.Λ k * J
  let G' := -G * (1 + PowerSeries.X * (1 + Dialogue.Λ))
  refine ⟨fun t => σ g t * PowerSeries.coeff (f.T - t) G', fun t => σ g (t + 1) * PowerSeries.coeff (f.T - t) G, fun N => ?_⟩
  have : trueValue f v g N k = PowerSeries.coeff f.T (Dialogue.signed g N.1 * G' + (PowerSeries.mk fun t => σ g (t + 1) * N.2 t) * G) := by
    rw [trueValue]
    congr 1
    simp only [G', G, trueSeries]
    split <;> ring
  simp only [this, map_add, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Finset.sum_add_distrib,
    Dialogue.signed, PowerSeries.coeff_mk]
  exact Finset.sum_congr rfl fun t _ => by ring

section
variable (few : last ≤ 127)
include few

theorem circuit_change (r : ℕ) : HasCirc (fun x : Story last × Values => x.1.change r x.2) (2 ^ 24) := by
  circuit [Story.change.eq_unfold, Story.answer]

theorem circuit_held (r : ℕ) : HasCirc (fun s : Story last => s.held r) (2 ^ 25) := by
  have := circuit_change few
  circuit [Story.held, Story.drawn, Relays]

theorem circuit_shown (r : ℕ) : HasCirc (fun x : Story last × Values => x.1.shown x.2 r) (2 ^ 26) := by
  have := circuit_held few
  circuit [Story.shown, Relays]

theorem circuit_closing : HasCirc (fun s : Story last => s.closing) (2 ^ 32) := by
  have := circuit_change few
  have := circuit_held few
  circuit [Story.closing, Story.inCoset.eq_unfold, Story.answer]

theorem circuit_trace : HasCirc (fun x : Story last × Values => x.1.trace x.2) (2 ^ 36) := by
  have := circuit_change few
  have := circuit_shown few
  have := circuit_closing few
  circuit [Story.trace]

/-- The numbers of dialogue `i`, from the trace, the bits `v` and `g`, and the errors. -/
def Trace.recited (τ : Trace last) (i : Fin 8) (bits : Bool × Bool) (ε : Fin (last + 3) → 𝔽) (k : Fin (last + 3)) : 𝔽 :=
  if k.val < (form (last + 1) i).T + 2 then trueValue (form (last + 1) i) bits.1 bits.2 (τ.numbers i) k + ε k else 0

theorem circuit_recited (i bits) : HasCirc (fun x : Trace last × (Fin (last + 3) → 𝔽) => Trace.recited x.1 i bits x.2) (2 ^ 42) := by
  choose α β linear using trueValue_linear (form (last + 1) i) bits.1 bits.2
  have : (form (last + 1) i).T ≤ 128 := by have := form_time last i; omega
  circuit [Trace.recited.eq_unfold, linear, Trace.numbers]

/-- **A circuit draws the tale of an agreeing run.** -/
theorem samples_tales {S : Strategy 8} (often : 1 / 2 ≤ S.agrees) : Samples (fun a => tales S last a) (2 ^ 91) := by
  let lines (a b) := ((script 𝔽 S (last + 1) a b).cond (·.2 = some a)).map fun l => rows last l.1
  let say (τ : Trace last) (l : Dialogues 8 (Row last)) : Spoken last := fun i =>
    (l i).map fun d => ((d.1.1.2, caseOn d.1.1 fun bits => τ.recited i bits d.1.2), d.2)
  have said (τ : Trace last) (l) : inSlots last (recite (last + 1) τ.numbers l) = say τ (rows last l) := by
    funext i
    simp only [inSlots, recite, say, rows]
    obtain _ | d := l i
    · rfl
    refine congrArg (fun v => some ((d.1.g, v), d.2)) (funext fun k => ?_)
    by_cases h : k.val < (form (last + 1) i).T + 2 <;> simp [spoken, caseOn, Trace.recited, h]
  have : Nonempty Ending := ⟨.closed⟩
  have saying : HasCirc (fun x : Trace last × Dialogues 8 (Row last) => say x.1 x.2) (2 ^ 50) := by
    have := circuit_recited few
    circuit [say]
  have tracing := circuit_trace few
  have drawn (a b) : Samples (fun _ : Unit => lines a b) (2 ^ 81) := drawn_script few often a b
  have form (a) : tales S last a = (unif _).bind fun b => caseOn a fun a => caseOn b fun b =>
      (unif _).bind fun coins => (unif _).bind fun first => (lines a b).map fun l =>
        (⟨a, b, coins⟩, first, say (Story.trace ⟨a, b, coins⟩ first) l) := by simp only [tales, Story.tale, said]; rfl
  clear said
  clear_value lines say
  circuit [form]

end
end EkexMemory
