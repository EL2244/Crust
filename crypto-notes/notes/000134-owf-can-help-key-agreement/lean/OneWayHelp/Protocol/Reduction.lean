import OneWayHelp.Protocol.Eavesdropper
import OneWayHelp.Protocol.Estimates
import OneWayHelp.Protocol.Hybrids
import OneWayHelp.Protocol.Strings

/-!
# The reduction at one length

The full protocol is `κ⁹` copies of the basic one. An eavesdropper on it is turned, in three steps, into a pair of
adversaries, one for the one-way function and one for the helper. Each step says that whatever can run an eavesdropper
of some kind can offer such a pair, and bounds the sum of their success probabilities from below.
-/

noncomputable section
namespace OneWayHelp.Basic
open Complexity Cryptography

set_option synthInstance.maxSize 2048

/-- The sum of the success probabilities of two adversaries. -/
def damage {ℓ : ℕ} {κ : Param} (f : Str ℓ → Str ℓ) (Z : Helper κ) (S : (Str ℓ → Str ℓ) × Attack κ) : ℝ :=
  inverts f S.1 + Z.wins S.2

theorem ex_damage_nonneg {ℓ : ℕ} {κ : Param} (f : Str ℓ → Str ℓ) (Z : Helper κ) (S : Law _) : 0 ≤ S.ex (damage f Z) :=
  S.ex_nonneg _ fun _ => add_nonneg (Law.pr_nonneg ..) (Law.pr_nonneg ..)

/-- The formats in which the full protocol can be written. -/
abbrev FullFormat (κ : Param) : Type :=
  Format (Fin (κ.val ^ 9) → KeyA κ × KeyA κ) (Fin (κ.val ^ 9) → KeyB κ × KeyB κ) (Fin (κ.val ^ 9) → First κ)
    (Fin (κ.val ^ 9) → Second κ) (Fin (κ.val ^ 9) → Reply κ) (Fin (κ.val ^ 9) → SharedKey κ)

theorem exists_fullFormat : ∃ F : ∀ κ, FullFormat κ, Format.Efficient enc F :=
  have : PTime (enc : Param → Tree) fun κ => κ.val := PTree.self
  exists_format (by ptime) (by ptime) (by ptime)

/-- An efficient one. -/
def format : ∀ κ, FullFormat κ := exists_fullFormat.choose

theorem format_efficient : Format.Efficient enc format := exists_fullFormat.choose_spec

/-- **The full protocol.** -/
def full (H : Generator) {ℓ : ℕ} {κ : Param} (f : Str ℓ → Str ℓ) (Z : Helper κ) : Exchange :=
  ((protocol Z (H.pad f κ)).parallel (κ.val ^ 9)).toExchange (format κ)

variable {α Q A : Type} [Coded Q] [Coded A] {e : α → Tree} {O : α → Q → A} {ℓ M : α → ℕ} {κ : α → Param}
  {f : ∀ a, Str (ℓ a) → Str (ℓ a)} {Z : ∀ a, Helper (κ a)}

/-! ## The adversaries of Lemma 8.6 are efficient -/

section
variable {G : ∀ a, Password (κ a) → Block (κ a)} {Eve : ∀ a, View (κ a) → Law (SharedKey (κ a))} (hκ : PTime e κ)
  (hZ : Offers e Z O) (hG : OTime (ext e fun a => Password (κ a)) (fun p => G p.1 p.2) fun p => O p.1)
  (hEve : OPPT (ext e fun a => View (κ a)) (fun p => Eve p.1 p.2) fun p => O p.1)
include hκ hZ hEve

theorem oppt_findKey :
    OPPT (ext e fun a => MainPart (κ a)) (fun p => findKey (Z p.1) (Eve p.1) p.2) fun p => O p.1 := by oracletime

include hG

omit hEve in
theorem oTime_mainPart : OTime (ext e fun a => Keys (κ a)) (fun p => mainPart (Z p.1) (G p.1) p.2) fun p => O p.1 := by
  oracletime

omit hEve in
theorem oTime_padded : OTime (ext e fun a => Keys (κ a) × Table (κ a) × (Index (κ a) → Block (κ a)))
    (fun p => padded (Z p.1) (G p.1) p.2.1 p.2.2.1 p.2.2.2) fun p => O p.1 := by
  oracletime

theorem oppt_findTable :
    OPPT (ext e fun a => Session (κ a)) (fun p => findTable (Z p.1) (G p.1) (Eve p.1) p.2) fun p => O p.1 := by
  have := oTime_mainPart hκ hZ hG
  oracletime

theorem oppt_distinguisher : OPPT (ext e fun a => Index (κ a) → Block (κ a))
    (fun p => distinguisher (Z p.1) (G p.1) (Eve p.1) p.2) fun p => O p.1 := by
  have := oppt_findKey hκ hZ hEve
  have := oppt_findTable hκ hZ hG hEve
  have := oTime_padded hκ hZ hG
  oracletime

/-- The adversary flips all its coins first, so it can recompute its guess at the table in its last move. -/
theorem exists_attack :
    ∃ B : ∀ a, Law (Attack (κ a)), OffersRandom e B O ∧ ∀ a, (B a).ex (Z a).wins = winRate (Z a) (G a) (Eve a) := by
  have := oppt_findKey hκ hZ hEve
  obtain ⟨r, first, hr, hfirst, eq⟩ := (oppt_findTable hκ hZ hG hEve).common
    (f := fun a => findTable (Z a) (G a) (Eve a)) (by ptime)
  obtain ⟨r', last, hr', hlast, eq'⟩ := OPPT.common (e := e) (O := O)
    (X := fun a => (Session (κ a) × Reply (κ a)) × Table (κ a) × (Index (κ a) → Option (Block (κ a))))
    (f := fun a q => lastMove (Z a) (G a) (Eve a) q.1 q.2.1 q.2.2) (by oracletime) (by ptime)
  have coins : OPPT e (fun a => unif (Str (r a) × Str (r' a))) O := .unif (by ptime)
  refine ⟨_, coins.offersRandom (fun a ρ =>
    Attack.mk (fun c => first a ρ.1 c.1) fun q => last a ρ.2 (q.1, first a ρ.1 q.1.1, q.2)) (by oracletime),
    fun a => ?_⟩
  refine (Law.ex_comm (unif (Str (r a) × Str (r' a))) (unif (Keys (κ a))) _).trans (Law.ex_congr _ fun k => ?_)
  rw [ex_unif_pair, eq a, ex_law]
  refine Law.ex_congr _ fun ρ => ?_
  let guess := first a ρ ((Z a).session k.1 k.2)
  exact (congrArg (·.pr (· = k.2)) (eq' a ((Z a).challenge k.1 k.2, guess, (Z a).opened k.1 k.2 guess))).symm

end

/-! ## The three steps -/

variable (H : Generator) (c : ℕ) (hℓ : PTime e ℓ) (hκ : PTime e κ) (hf : Offers e f O) (hZ : Offers e Z O)
include hℓ hκ hf hZ

/-- An eavesdropper on the basic protocol that almost always succeeds. -/
theorem reduce_basic {Eve : ∀ a, View (κ a) → Law (SharedKey (κ a))}
    (hEve : OPPT (ext e fun a => View (κ a)) (fun p => Eve p.1 p.2) fun p => O p.1) :
    ∃ S : ∀ a, Law ((Str (ℓ a) → Str (ℓ a)) × Attack (κ a)), OffersRandom e S O ∧
      ∀ a, H.Suits c (ℓ a) (κ a) → (∃ θ, (Z a).HasTables θ) →
      1 - 1 / (10 * ((κ a).val : ℝ) ^ 8) ≤ success (Z a) (H.pad (f a) (κ a)) (Eve a) →
      1 ≤ 2 * ((κ a).val : ℝ) ^ 8 * (ℓ a : ℝ) ^ H.exponent c * (S a).ex (damage (f a) (Z a)) := by
  have hG := H.oTime_pad hℓ hκ hf
  obtain ⟨I, hI, inverted⟩ := H.exists_inverter c hℓ hκ hf
    (D := fun a => distinguisher (Z a) (H.pad (f a) (κ a)) (Eve a))
    (oppt_distinguisher (G := fun a => H.pad (f a) (κ a)) hκ hZ hG hEve)
  obtain ⟨B, hB, wins⟩ := exists_attack (G := fun a => H.pad (f a) (κ a)) hκ hZ hG hEve
  refine ⟨fun a => (I a).prod (B a), hI.prod hB, fun a suits ⟨θ, valid⟩ strong => ?_⟩
  have sum : ((I a).prod (B a)).ex (damage (f a) (Z a)) = (I a).ex (inverts (f a)) + (B a).ex (Z a).wins := by
    simp only [Law.ex_prod, damage, Law.ex_add, Law.ex_const]
  have either := wins_or_distinguishes _ _ valid strong
  have loss : (1 : ℝ) ≤ ((κ a).val : ℝ) ^ 8 * (ℓ a : ℝ) ^ H.exponent c :=
    one_le_mul_of_one_le_of_one_le (κ a).one_le_cells (one_le_pow₀ (Nat.one_le_cast.2 suits.large.pos))
  have first : 0 ≤ (I a).ex (inverts (f a)) := Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..
  have second : 0 ≤ (B a).ex (Z a).wins := Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..
  rw [sum]
  rw [← wins] at either
  rcases le_or_gt (1 / 2) ((B a).ex (Z a).wins) with won | lost
  · linarith [mul_le_mul loss (le_add_of_nonneg_of_le first won) (by norm_num) (by linarith)]
  · linarith [inverted a suits (by linarith), mul_nonneg (zero_le_one.trans loss) second]

/-- An eavesdropper on the copies that sometimes succeeds. -/
theorem reduce_parallel (hM : PTime e M) (posM : ∀ a, 0 < M a)
    {E : ∀ a, (Fin ((κ a).val ^ 9) → View (κ a)) → Fin ((κ a).val ^ 9) → SharedKey (κ a)}
    (hE : OTime (ext e fun a => Fin ((κ a).val ^ 9) → View (κ a)) (fun p => E p.1 p.2) fun p => O p.1) :
    ∃ S : ∀ a, Law ((Str (ℓ a) → Str (ℓ a)) × Attack (κ a)), OffersRandom e S O ∧
      ∀ a, H.Suits c (ℓ a) (κ a) → (∃ θ, (Z a).HasTables θ) →
      Puzzles.solveAllRate (law (protocol (Z a) (H.pad (f a) (κ a))).run) (fun q => decide (q.2 = q.1.2)) (E a) -
        slack (κ a) (M a) ≤ 4 * ((κ a).val : ℝ) ^ 26 * (ℓ a : ℝ) ^ H.exponent c * (S a).ex (damage (f a) (Z a)) := by
  have copies : PTime e fun a => (κ a).val ^ 9 := by ptime
  have puzzle : OPPT e (fun a => law (protocol (Z a) (H.pad (f a) (κ a))).run) O :=
    .law (by ptime) (efficient (G := fun a => H.pad (f a) (κ a)) hκ hZ (H.oTime_pad hℓ hκ hf)).run
  have solver := Puzzles.oppt_solver (ok := fun _ q => decide (q.2 = q.1.2)) (k₀ := fun _ => (none, 0)) puzzle
    (PTime.oTime (by ptime)) hE copies hM (by ptime)
  -- a pair of adversaries for each place and each choice of the later puzzles
  obtain ⟨S, hS, works⟩ := reduce_basic
    (e := ext (ext e fun a => Fin ((κ a).val ^ 9)) fun p => Fin ((κ p.1).val ^ 9) → View (κ p.1) × SharedKey (κ p.1))
    (Eve := fun p => Puzzles.solver (law (protocol (Z p.1.1) (H.pad (f p.1.1) (κ p.1.1))).run)
      (fun q => decide (q.2 = q.1.2)) (E p.1.1) (M p.1.1) (none, 0) p.1.2 p.2)
    H c hℓ.weaken.weaken hκ.weaken.weaken ((hf.weaken _).weaken _) ((hZ.weaken _).weaken _) solver
  have later := OPPT.iid (e := ext e fun a => Fin ((κ a).val ^ 9)) (Listed.fin copies.weaken)
    (puzzle.pull Sigma.fst ptree_ext)
  refine ⟨_, (oppt_guessIndex copies).bind_offersRandom (Ω := fun a => (Str (ℓ a) → Str (ℓ a)) × Attack (κ a))
    (later.bind_offersRandom (Ω := fun p => (Str (ℓ p.1) → Str (ℓ p.1)) × Attack (κ p.1)) hS), fun a suits valid => ?_⟩
  have cells := (κ a).one_le_cells
  obtain ⟨i, often⟩ := Puzzles.exists_good_solver (law (protocol (Z a) (H.pad (f a) (κ a))).run)
    (fun q => decide (q.2 = q.1.2)) (E a) (posM a) (none, 0) (δ := 1 - 1 / (10 * ((κ a).val : ℝ) ^ 8))
    (sub_nonneg.2 (div_le_one_of_le₀ (by linarith) (by linarith))) (sub_le_self _ (by positivity))
  let φ (i : Fin ((κ a).val ^ 9)) : ℝ := ((law (protocol (Z a) (H.pad (f a) (κ a))).run).iid (Fin ((κ a).val ^ 9))).ex
    fun z => (S ⟨⟨a, i⟩, z⟩).ex (damage (f a) (Z a))
  have guessed := le_ex_guessIndex (φ := φ) (fun _ => Law.ex_nonneg _ _ fun _ => ex_damage_nonneg ..) i
  rw [Nat.cast_pow] at often guessed
  refine ((sub_sub ..).ge.trans often).trans ?_
  calc _
    _ ≤ ((κ a).val : ℝ) ^ 9 * (2 * ((κ a).val : ℝ) ^ 8 * (ℓ a : ℝ) ^ H.exponent c * φ i) := by
      refine mul_le_mul_of_nonneg_left (le_of_le_of_eq ?_ (Law.ex_const_mul ..)) (by positivity)
      exact Law.pr_le_ex _ (fun _ => mul_nonneg (by positivity) (ex_damage_nonneg ..)) fun z good =>
        works ⟨⟨a, i⟩, z⟩ suits valid (good.le.trans_eq (by simp only [Puzzles.solveRate, success, decide_eq_true_eq]))
    _ ≤ ((κ a).val : ℝ) ^ 9 * (2 * ((κ a).val : ℝ) ^ 8 * (ℓ a : ℝ) ^ H.exponent c *
        (2 * ((κ a).val : ℝ) ^ 9 * (guessIndex _).ex φ)) := by gcongr
    _ = 4 * ((κ a).val : ℝ) ^ 26 * (ℓ a : ℝ) ^ H.exponent c * (guessIndex _).ex φ := by ring

/-- **A randomized eavesdropper on the full protocol.** -/
theorem reduce_full (hM : PTime e M) (posM : ∀ a, 0 < M a) {E : α → Law Eavesdropper} (hE : OffersRandom e E O) :
    ∃ S : ∀ a, Law ((Str (ℓ a) → Str (ℓ a)) × Attack (κ a)), OffersRandom e S O ∧
      ∀ a, H.Suits c (ℓ a) (κ a) → (∃ θ, (Z a).HasTables θ) →
      (E a).ex (full H (f a) (Z a)).guessed - slack (κ a) (M a) ≤
        4 * ((κ a).val : ℝ) ^ 26 * (ℓ a : ℝ) ^ H.exponent c * (S a).ex (damage (f a) (Z a)) := by
  obtain ⟨r, g, hr, hg, eq⟩ := hE
  replace hg := offers_eavesdropper.1 hg
  obtain ⟨S, hS, works⟩ := reduce_parallel (e := ext e fun a => Str (r a)) H c hℓ.weaken hκ.weaken (hf.weaken _)
    (hZ.weaken _) hM.weaken (fun p => posM p.1)
    (E := fun p t => (ofPrefix _ (g p.1 p.2 (ThreeMessages.write (ThreeMessages.collate t)))).getD fun _ => (none, 0))
    (by oracletime)
  have coins : OPPT e (fun a => unif (Str (r a))) O := .unif (by ptime)
  refine ⟨_, coins.bind_offersRandom (Ω := fun a => (Str (ℓ a) → Str (ℓ a)) × Attack (κ a)) hS, fun a suits valid => ?_⟩
  rw [eq, ex_law, Law.ex_bind, ← Law.ex_const_mul, ← (unif (Str (r a))).ex_const (slack _ _), ← Law.ex_sub]
  refine Law.ex_mono _ fun ρ => (sub_le_sub_right ?_ _).trans (works ⟨a, ρ⟩ suits valid)
  exact (ThreeMessages.guessed_toExchange_le _ _ _ fun _ => (none, 0)).trans_eq (ThreeMessages.guessed_parallel ..)

/-- The full protocol is efficient. -/
theorem offers_full : Offers e (fun a => full H (f a) (Z a)) O :=
  ((efficient (G := fun a => H.pad (f a) (κ a)) hκ hZ (H.oTime_pad hℓ hκ hf)).parallel
    (r := fun a => (κ a).val ^ 9) (by ptime)).offers (format_efficient.pull κ hκ) (by ptime) (by ptime) (by ptime)

end OneWayHelp.Basic
