import SixRounds.Birthday.Worlds.Real
import SixRounds.Birthday.Worlds.Ideal
import SixRounds.Birthday.Risk

/-!
# The weight of an event in each world

The *weight* of an event at a state is the probability that a world passes through the state and the event occurs, divided by
the probability with which the game reaches that state. In either world, the weight at a state is at least the average of the
weights after the game's next move. The same holds for the game's `risk` of ever making an unlucky move. So the quantity
`need = 1 - risk - slack - (real weight)`, which the ideal weight is to cover, is at most its average after the next move.
-/

noncomputable section
namespace SixRounds.Birthday
open Classical Network Cryptography State Finset

variable {r : ℕ} {K Tag W X : Type} {net : Network r K Tag W X} [Fintype K] [Fintype X] {s s' : State net}

/-- A construction that the network describes, and parameters for which the bound is not trivial. -/
structure Setting (net : Network r K Tag W X) where
  construction : (Point r Tag W → W) → K × Bool × X → X
  primitive : Law (Point r Tag W → W)
  describes : net.Describes construction primitive
  /-- The number of the distinguisher's queries. -/
  q : ℕ
  /-- The number of pairs that may lead to one word. -/
  t : ℕ
  large : 1000 * net.size q ^ 2 ≤ Nat.card W

theorem State.LuckyMove.waiting_subset {C B} (h : s.LuckyMove C B) :
    s.links.filter (¬net.Joins (s.table ++ B) ·) ⊆ s.links.filter (¬net.Joins s.table ·) := fun _ hl =>
  mem_filter.2 ⟨(mem_filter.1 hl).1, mt (h.joins (mem_filter.1 hl).1) (mem_filter.1 hl).2⟩

omit [Fintype K] [Fintype X] in
theorem Network.eq_of_agrees_path {F : Point r Tag W → W} {d σ} {ys ys' : List W} (h : Agrees F (net.path d σ ys))
    (h' : Agrees F (net.path d σ ys')) (len : ys.length = ys'.length) : ys = ys' := by
  induction ys generalizing σ ys' with
  | nil => exact (List.eq_nil_of_length_eq_zero len.symm).symm
  | cons y ys ih =>
    obtain _ | ⟨y', ys'⟩ := ys'
    · cases len
    rw [path, agrees_cons] at h h'
    obtain rfl : y = y' := h.1.symm.trans h'.1
    rw [ih h.2 h'.2 (Nat.succ.inj len)]

variable [Fintype W] [Nonempty W]

/-! ## The ideal world -/

namespace State
variable {G G' : (K × Bool × X → X) → List W → Prop} {n : ℕ}

/-- The weight of an event that depends on the cipher and on the simulator's next `n` random words. -/
def idealWeight (s : State net) (n : ℕ) (G : (K × Bool × X → X) → List W → Prop) : ℝ :=
  (words W n).ex fun ρ => Nat.card X ^ s.known.card * (idealCipher K X).pr fun E => s.Fits E ∧ G E ρ

theorem idealWeight_nonneg : 0 ≤ s.idealWeight n G := Law.ex_nonneg _ _ fun _ => by positivity

theorem idealWeight_add (k : ℕ) :
    s.idealWeight (k + n) G = (words W k).ex fun ys => s.idealWeight n fun E ρ => G E (ys ++ ρ) := ex_words_add ..

variable [Nonempty X]

/-- The weight is the average over the answers to a cipher query. -/
theorem idealWeight_cases (x : K × Bool × X) :
    s.idealWeight n G = (unif X).ex fun y => Nat.card X * s.idealWeight n fun E ρ => E x = y ∧ G E ρ := by
  rw [Law.ex_const_mul, Nat.card_eq_fintype_card, ← sum_eq_card_mul_ex_unif]
  simp only [idealWeight, ← Law.ex_sum, ← mul_sum, and_left_comm (a := s.Fits _), ← Law.pr_eq_sum_fiber]

theorem Precedes.idealWeight_le_pow (h : s.Precedes s') {k : ℕ} (known : s'.known.card ≤ k + s.known.card)
    (imp : ∀ E ρ, s'.Fits E → G' E ρ → G E ρ) : s'.idealWeight n G' ≤ Nat.card X ^ k * s.idealWeight n G := by
  rw [idealWeight, idealWeight, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun ρ => ?_
  rw [← mul_assoc, ← pow_add]
  exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast Nat.card_pos) known)
    (Law.pr_mono _ fun E k => ⟨h.fits k.1, imp E ρ k.1 k.2⟩) (Law.pr_nonneg ..) (by positivity)

theorem Precedes.idealWeight_le (h : s.Precedes s') (known : ∀ l, s'.Known l → s.Known l)
    (imp : ∀ E ρ, s.Fits E → G' E ρ → G E ρ) : s'.idealWeight n G' ≤ s.idealWeight n G := by
  simpa using h.idealWeight_le_pow (k := 0) (n := n)
    (by simpa using card_le_card fun l hl => mem_known.2 (known l (mem_known.1 hl)))
    fun E ρ k => imp E ρ (h.fits k)

/-- The case in which one more value of the cipher has become known. -/
theorem Precedes.idealWeight_le_new (h : s.Precedes s') {l : Link r K X} (hl : s'.Known l)
    (known : ∀ l', s'.Known l' → s.Known l' ∨ l' = l)
    (d : Bool) (imp : ∀ E ρ, E (queryAt d (l d)) = (l !d).2.2 → G' E ρ → G E ρ) :
    s'.idealWeight n G' ≤ Nat.card X * s.idealWeight n G := by
  rw [← pow_one (Nat.card X : ℝ)]
  refine h.idealWeight_le_pow ?_ fun E ρ k => imp E ρ (k.known l hl d)
  rw [add_comm]
  exact (card_le_card fun l' k => mem_insert.2 ((known l' (mem_known.1 k)).symm.imp_right mem_known.2)).trans (card_insert_le ..)

end State

/-! ## The real world and the risk -/

/-- What is lost when the distinguisher stops, in units of `1 / |W|`. In the ideal world a check may have met the table by
accident (`Sound.pr_fits`), and in the real world a gap may fail to close (`AtRest.pr_explains`). -/
def Network.loss (net : Network r K Tag W X) (q t : ℕ) : ℕ :=
  6 * t * net.size q * (net.size q + q) + 2 * r * q * (net.size q + r * q + 2 * q)

namespace Setting
variable (S : Setting net) {H : (Point r Tag W → W) → Prop}

/-- That loss, as a probability. -/
def slack : ℝ := net.loss S.q S.t / Nat.card W

/-- The weight of an event in the real world. -/
def realWeight (s : State net) (H : (Point r Tag W → W) → Prop) : ℝ :=
  Nat.card W ^ s.fixedWords * S.primitive.pr fun F => s.Explains F ∧ H F

/-- The weight that the ideal world has to supply, if the real world supplies that of `H`. -/
def need (s : State net) (H : (Point r Tag W → W) → Prop) : ℝ := 1 - s.risk S.q S.t - S.slack - S.realWeight s H

omit [Fintype K] [Fintype X] [Nonempty W] in
theorem need_le : S.need s H ≤ 1 - s.risk S.q S.t - S.slack := sub_le_self _ (by unfold realWeight; positivity)

omit [Fintype K] [Fintype X] in
/-- The rule for a move that takes `k` random words, whose outcomes exclude one another in the real world. -/
theorem need_le_ex {Ω : Type} {μ : Law Ω} {next : Ω → State net} {Lucky : Ω → Prop} {k : ℕ} {ψ : Ω → ℝ}
    (risk : ∀ φ : Ω → ℝ, (∀ ω, 0 ≤ φ ω) → (∀ ω, Lucky ω → 1 - (next ω).risk S.q S.t ≤ φ ω) → 1 - s.risk S.q S.t ≤ μ.ex φ)
    (cases : (μ.ex fun ω => Nat.card W ^ k * S.primitive.pr fun F => (next ω).Explains F ∧ H F) ≤
      S.primitive.pr fun F => s.Explains F ∧ H F)
    (fixed : ∀ ω, Lucky ω → (next ω).fixedWords ≤ s.fixedWords + k)
    (nonneg : ∀ ω, 0 ≤ ψ ω) (h : ∀ ω, Lucky ω → S.need (next ω) H ≤ ψ ω) : S.need s H ≤ μ.ex ψ := by
  have := risk (fun ω => S.slack + ψ ω +
      Nat.card W ^ s.fixedWords * (Nat.card W ^ k * S.primitive.pr fun F => (next ω).Explains F ∧ H F))
    (fun ω => by have := nonneg ω; unfold slack; positivity)
    fun ω lucky => by
      have le := h ω lucky
      have := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (show (1 : ℝ) ≤ Nat.card W by exact_mod_cast Nat.card_pos) (fixed ω lucky))
        (S.primitive.pr_nonneg fun F => (next ω).Explains F ∧ H F)
      rw [need, realWeight] at le
      rw [pow_add] at this
      linarith
  rw [Law.ex_add, Law.ex_add, Law.ex_const, Law.ex_const_mul] at this
  have := mul_le_mul_of_nonneg_left cases (show (0 : ℝ) ≤ Nat.card W ^ s.fixedWords by positivity)
  rw [need, realWeight]
  linarith

variable [Finite Tag] (hs : s.Sound)
include hs

/-- The rule for a draw. -/
theorem need_draw (links : s.links.card ≤ S.q) (size : ∀ i, count s.table i ≤ net.size S.q) {z : Point r Tag W}
    (hz : z ∉ net.points s.table) (room : count s.table z.1 < net.size S.q) {ψ : W → ℝ} (nonneg : ∀ y, 0 ≤ ψ y)
    (h : ∀ y, s.Lucky {z} [(z, y)] → S.need (s.add {z} [(z, y)]) H ≤ ψ y) : S.need s H ≤ (unif W).ex ψ := by
  refine S.need_le_ex (k := 1) (fun _ => risk_draw S.large hs links size hz room) ?_ (fun y lucky => ?_) nonneg h
  · rw [pow_one]
    exact ex_pr_le _ (fun _ _ k => ⟨⟨(agrees_append.1 k.1.1).1, k.1.2⟩, k.2⟩)
      fun y y' F k k' => (k.1.1 (z, y) (by simp)).symm.trans (k'.1.1 (z, y') (by simp))
  · have := Nat.mul_le_mul_left net.w (card_le_card (LuckyMove.waiting_subset ⟨hs, batch_draw hz y, lucky⟩))
    have : (s.table ++ [(z, y)]).length = s.table.length + 1 := List.length_append
    dsimp only [fixedWords, add]
    omega

/-- The rule for filling a gap. Its `2 w` entries cost only `w` more words, since its cipher query no longer counts. -/
theorem need_fill (links : s.links.card ≤ S.q) (room : ∀ i, count s.table i < net.size S.q) {l : Link r K X} (hl : l ∈ s.links)
    {d : Bool} (six : net.reach s.table d (l d) + net.reach s.table (!d) (l !d) = 6) {ψ : List W → ℝ} (nonneg : ∀ ys, 0 ≤ ψ ys)
    (h : ∀ ys, ys.length = net.w ∧ s.Lucky (s.gapEnds l) (s.gapFill l d ys) →
      S.need (s.add (s.gapEnds l) (s.gapFill l d ys)) H ≤ ψ ys) : S.need s H ≤ (words W net.w).ex ψ := by
  refine S.need_le_ex (k := net.w) (fun _ h0 h => risk_fill S.large hs links room hl d six h0 fun ys a b => h ys ⟨a, b⟩)
    ?_ (fun ys ⟨len, lucky⟩ => ?_) nonneg h
  · rw [words_eq_law, ex_law, show (Nat.card W ^ net.w : ℝ) = Nat.card (Fin net.w → W) by simp]
    have first {F ys} (k : (s.add (s.gapEnds l) (s.gapFill l d ys)).Explains F) :
        Agrees F (net.path d (net.tip s.table d (l d)) ys) :=
      fun e he => k.1 e (by simp [gapFill, fill, path_append, he])
    exact ex_pr_le _ (fun _ _ k => ⟨⟨(agrees_append.1 k.1.1).1, k.1.2⟩, k.2⟩)
      fun y y' F k k' => List.ofFn_injective (eq_of_agrees_path (first k.1) (first k'.1) (by simp))
  · have move : s.LuckyMove _ _ := ⟨hs, batch_fill hs hl six len, lucky⟩
    have := Nat.mul_le_mul_left net.w (card_lt_card ⟨move.waiting_subset, fun sub =>
      (mem_filter.1 (sub (mem_filter.2 ⟨hl, (hs.ripe_link hl six).1⟩))).2 (hs.joins_gapFill hl six len move.valid)⟩)
    rw [Nat.mul_succ] at this
    have : (s.table ++ s.gapFill l d ys).length = s.table.length + (net.w + net.w) := by
      simp [gapFill, fill, len, net.length_solve]
    dsimp only [fixedWords, add]
    omega

/-- The rule for a new cipher query. -/
theorem need_link [Nonempty X] (links : s.links.card < S.q) (size : ∀ i, count s.table i ≤ net.size S.q) (k : K) (d : Bool)
    (x : X) {ψ : X → ℝ} (nonneg : ∀ y, 0 ≤ ψ y)
    (h : ∀ y, ¬s.Occupied (net.point (!d) (start r k (!d) y)) → S.need (s.link (.of r k d x y)) H ≤ ψ y) :
    S.need s H ≤ (unif X).ex ψ := by
  refine S.need_le_ex (k := net.w) (fun _ => risk_link hs links size k d x) ?_ (fun y _ => ?_) nonneg h
  · rw [← Nat.cast_pow, ← net.card_block]
    refine ex_pr_le _ (fun _ _ a => ⟨⟨a.1.1, fun l hl => a.1.2 l (mem_insert_of_mem hl)⟩, a.2⟩) fun y y' F a a' => ?_
    have e := congrArg (·.2.2) (a.1.2 _ (mem_insert_self ..) d)
    have e' := congrArg (·.2.2) (a'.1.2 _ (mem_insert_self ..) d)
    simp [Link.of] at e e'
    exact e.symm.trans e'
  · have one : ((s.link (.of r k d x y)).links.filter (¬net.Joins s.table ·)).card ≤
        (s.links.filter (¬net.Joins s.table ·)).card + 1 :=
      (card_le_card fun l => by simp only [State.link, mem_filter, mem_insert]; tauto).trans
        (card_insert_le (Link.of r k d x y) _)
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left net.w one) _).trans_eq (Nat.add_assoc ..).symm

end Setting
end SixRounds.Birthday
