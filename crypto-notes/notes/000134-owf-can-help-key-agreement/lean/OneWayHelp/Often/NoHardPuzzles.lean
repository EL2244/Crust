import OneWayHelp.Often.Universal
import OneWayHelp.Often.TwoInversions
import Shared.LinearAlgebra.GrowthTactic

/-!
# If the universal function is inverted, then everything is

Suppose that the universal function is not even infinitely-often one-way. The program that draws a puzzle occurs in it
many times, so Yao's theorem gives an efficient algorithm that almost always finds a possible solution, at all large
lengths.
-/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography Filter

section
variable {α Q A : Type} [Coded Q] [Coded A] {e : α → Tree} {O : α → Q → A} {K k : α → ℕ}

theorem Universal.oppt_onBlocks {B : ∀ a, Law (Str (K a * k a) → Str (K a * k a))} (hB : OffersRandom e B O)
    (hK : PTime e K) (hk : PTime e k) :
    OPPT (ext e fun a => Fin (K a) → Str (k a)) (fun p => onBlocks (B p.1) p.2) fun p => O p.1 := by
  obtain ⟨r, g, hr, hg, draws⟩ := hB
  replace hg := offers_function.1 hg
  simp only [onBlocks, draws, law_map]
  oracletime

theorem Yao.oppt_retry {M : α → ℕ} {f : ∀ a, Fin (K a) → Str (k a) → Str (k a)}
    {B : ∀ a, (Fin (K a) → Str (k a)) → Law (Fin (K a) → Str (k a))} {place : ∀ a, Fin (k a) → Fin (K a)}
    (hf : OTime (ext (ext e fun a => Fin (K a)) fun p => Str (k p.1)) (fun p => f p.1.1 p.1.2 p.2) fun p => O p.1.1)
    (hB : OPPT (ext e fun a => Fin (K a) → Str (k a)) (fun p => B p.1 p.2) fun p => O p.1)
    (hplace : PTime (ext e fun a => Fin (k a)) fun p => place p.1 p.2)
    (hK : PTime e K) (hk : PTime e k) (hM : PTime e M) :
    OPPT (ext e fun a => Str (k a)) (fun p => retry (f p.1) (B p.1) (place p.1) (M p.1) p.2) fun p => O p.1 := by
  unfold retry attempt
  oracletime [pick]

/-- A sampler may be given its coins as a list that is longer than it needs. -/
theorem exists_on_lists {Y : α → Type} [∀ a, Coded (Y a)] {μ : ∀ a, Law (Y a)} (h : OPPT e μ O) :
    ∃ (c : ℕ) (g : ∀ a, List F2 → Y a), (OTime (ext e fun _ => List F2) (fun p => g p.1 p.2) fun p => O p.1) ∧
      ∀ a k, ((e a).size + 1) ^ c ≤ k → μ a = law fun x : Str k => g a ((List.ofFn x).take (((e a).size + 1) ^ c)) := by
  obtain ⟨r, g, hr, hg, draws⟩ := h
  have time : OTime (ext e fun _ => List F2) (fun p => g p.1 fun i => p.2.getD i.val 0) fun p => O p.1 := by oracletime
  obtain ⟨c, few⟩ := hr.pbound
  refine ⟨c, fun a l => g a fun i => l.getD i.val 0, time, fun a k le => ?_⟩
  rw [draws, ← law_comp (law_coordinates (Fin.castLE_injective ((few a).trans le)))]
  exact law_congr fun x => congrArg _ (funext fun i => by
    simp [i.2.trans_le (few a), i.2.trans_le ((few a).trans le), Fin.castLE])

end

variable {Ω : Type} [Oracle Ω] {Y K : ℕ → Type} [∀ n, Coded (Y n)] [∀ n, Coded (K n)] {μ : Ω → ∀ n, Law (Y n × K n)}

/-- With blocks of `k n` bits, the universal function computes the public string of the puzzle in `k n` places. -/
structure Occurs (μ : Ω → ∀ n, Law (Y n × K n)) (k : ℕ → ℕ) where
  /-- The puzzle that is drawn with a block as coins. -/
  draw : ∀ p : Ω × ℕ, Str (k p.2) → Y p.2 × K p.2
  draw_time : OTime (ext (fun p : Ω × ℕ => enc p.2) fun p => Str (k p.2)) (fun p => draw p.1 p.2) fun p => ask p.1.1
  law_draw : ∀ O n, μ O n = law (draw (O, n))
  fits : ∀ O n x, (enc (draw (O, n) x).1).size ≤ k n
  place : ∀ n, Fin (k n) → Fin (k n ^ 7)
  place_time : PTime (ext enc fun n => Fin (k n)) fun p => place p.1 p.2
  distinct : ∀ n, Function.Injective (place n)
  runs : ∀ O n j, Universal.program O (k n) (place n j) = fun x => padCode (k n) (draw (O, n) x).1

/-- Every efficient puzzle occurs in the universal function, once the blocks are long enough. -/
theorem exists_occurs (hΩ : ShortAnswers Ω fun r => r)
    (hμ : OPPT (fun p : Ω × ℕ => enc p.2) (fun p => μ p.1 p.2) fun p => ask p.1) :
    ∃ b : ℕ → ℕ, PBound enc b ∧ ∀ k : ℕ → ℕ, PTime enc k → (∀ n, b n < k n) → Nonempty (Occurs μ k) := by
  obtain ⟨c, g, time, draws⟩ := exists_on_lists hμ
  let r (n : ℕ) : ℕ := (2 * n + 1 + 1) ^ c
  have hr : PTime enc r := by unfold r; polytime
  have public_time :
      OTime (fun p : Ω × ℕ × List F2 => enc p.2) (fun p => enc (g (p.1, p.2.1) p.2.2).1) fun p => ask p.1 :=
    oTree_fst (time.pull (fun p : Ω × ℕ × List F2 => ⟨(p.1, p.2.1), p.2.2⟩) .self)
  obtain ⟨w, limit, hlimit, simulates⟩ :=
    Simulator.exists_program hΩ (f := fun O (p : ℕ × List F2) => enc (g (O, p.1) p.2).1) public_time
  obtain ⟨d, short⟩ := public_time.size
  obtain ⟨b, hb, enough⟩ := ((hlimit.add ((PBound.size.add (.const 1)).pow d)).pull
    (e' := ext enc fun n => {l : List F2 // l.length ≤ r n}) (fun p => (p.1, p.2.1)) .self).exists_forall_le
    ((Bounded.const F2).list hr.pbound)
  refine ⟨fun n => w + n + r n + b n, (((PBound.const w).add PTime.self.pbound).add hr.pbound).add hb,
    fun k hk large => ?_⟩
  dsimp only at large
  have room (n : ℕ) (x : Str (k n)) :
      limit (n, (List.ofFn x).take (r n)) + ((enc (n, (List.ofFn x).take (r n))).size + 1) ^ d ≤ k n :=
    (enough ⟨n, _, List.length_take_le ..⟩).trans (by have := large n; dsimp only; omega)
  have digits (n : ℕ) : w < k n ∧ n < k n ∧ r n < k n := by have := large n; omega
  have coins : PTime (ext enc fun n => Str (k n)) fun p => (List.ofFn p.2).take (r p.1) := by polytime
  have number : PTime (ext enc fun n => Fin (k n)) fun p => w + k p.1 * (p.1 + k p.1 * (r p.1 + k p.1 * p.2.val)) := by
    polytime
  exact ⟨{
    draw p x := g p ((List.ofFn x).take (r p.2))
    draw_time := time.pull (fun q : Σ p : Ω × ℕ, Str (k p.2) => ⟨q.1, (List.ofFn q.2).take (r q.1.2)⟩)
      (ptree_ext.node (coins.pull (fun q : Σ p : Ω × ℕ, Str (k p.2) => ⟨q.1.2, q.2⟩) .self))
    law_draw O n := by
      have := draws (O, n) (k n)
      simp only [size_enc_nat] at this
      exact this (digits n).2.2.le
    fits O n x := (short (O, n, _)).trans ((Nat.le_add_left ..).trans (room n x))
    place n j := ⟨w + k n * (n + k n * (r n + k n * j.val)),
      calc _ < _ := Nat.add_mul_lt_mul_of_lt_of_lt (digits n).1 <| Nat.add_mul_lt_mul_of_lt_of_lt (digits n).2.1 <|
            Nat.add_mul_lt_mul_of_lt_of_lt (digits n).2.2 j.2
        _ = k n ^ 4 := by ring
        _ ≤ k n ^ 7 := Nat.pow_le_pow_right j.pos (by omega)⟩
    place_time := number
    distinct n i j h := Fin.ext (by simpa [i.pos.ne'] using h)
    runs O n j := funext fun x => by
      obtain ⟨h₁, h₂, h₃⟩ := digits n
      simp only [Universal.program, Nat.add_mul_div_left _ _ j.pos, Nat.add_mul_mod_self_left, Nat.zero_add,
        Nat.div_eq_of_lt h₁, Nat.div_eq_of_lt h₂, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂, Nat.mod_eq_of_lt h₃]
      exact congrArg (padCode (k n)) (simulates O _ _ ((Nat.le_add_right ..).trans (room n x))) }⟩

namespace Occurs
variable {k : ℕ → ℕ} (P : Occurs μ k) (B : Ω → ∀ ℓ, Law (Str ℓ → Str ℓ)) (M : ℕ → ℕ)

/-- Plant a string in each place of the puzzle, `M` times over, and ask the inverter `B` for coins that draw it. -/
def findCoins (p : Ω × ℕ) : Str (k p.2) → Law (Str (k p.2)) :=
  Yao.retry (Universal.program p.1 (k p.2)) (Universal.onBlocks (B p.1 (k p.2 ^ 7 * k p.2))) (P.place p.2) (M p.2)

/-- These coins draw a solution as well. -/
def solver (p : Ω × ℕ) (y : Y p.2) : Law (K p.2) := (P.findCoins B M p (padCode _ y)).map fun x => (P.draw p x).2

/-- The solver fails only if the coins are wrong. -/
theorem failureRate_solver (O : Ω) (n : ℕ) : failureRate (μ O n) (P.solver B M (O, n)) ≤
    (unif (Str (k n))).ex fun x => (P.findCoins B M (O, n) (padCode (k n) (P.draw (O, n) x).1)).pr fun x' =>
      padCode (k n) (P.draw (O, n) x').1 ≠ padCode (k n) (P.draw (O, n) x).1 := by
  rw [failureRate, P.law_draw, ex_law]
  refine Law.ex_mono _ fun x => (Law.pr_map ..).trans_le (Law.pr_mono _ fun x' impossible same => ?_)
  refine impossible (mem_support_law.2 ⟨x', Prod.ext ?_ rfl⟩)
  simpa only [unpadCode_padCode _ (P.fits ..)] using congrArg (unpadCode (P.draw (O, n) x).1) same

variable {B M} (hΩ : ShortAnswers Ω fun r => r) (hB : BlackBoxPPT B) (hk : PTime enc k) (hM : PTime enc M)
include hΩ hB hk hM

theorem oppt_findCoins : OPPT (ext (fun p : Ω × ℕ => enc p.2) fun p => Str (k p.2))
    (fun p => P.findCoins B M p.1 p.2) fun p => ask p.1.1 := by
  have width : PTime (fun p : Ω × ℕ => enc p.2) fun p => k p.2 := hk.pull Prod.snd .self
  have blocks : PTime (fun p : Ω × ℕ => enc p.2) fun p => k p.2 ^ 7 := width.powConst 7
  have oracle := hΩ.offers (fun p : Ω × ℕ => enc p.2) Prod.fst
  have inverter := Universal.oppt_onBlocks (K := fun p : Ω × ℕ => k p.2 ^ 7) (k := fun p => k p.2)
    (hB.offersRandom oracle (blocks.mulNat width) :) blocks width
  have programs := Universal.oTime_program hΩ oracle width
  have places := P.place_time.pull (e' := ext (fun p : Ω × ℕ => enc p.2) fun p => Fin (k p.2))
    (fun j => ⟨j.1.2, j.2⟩) .self
  unfold findCoins
  exact (Yao.oppt_retry (O := fun p : Ω × ℕ => ask p.1) (f := fun p => Universal.program p.1 (k p.2))
    (B := fun p => Universal.onBlocks (B p.1 (k p.2 ^ 7 * k p.2))) (place := fun p => P.place p.2)
    programs inverter places blocks width (hM.pull Prod.snd .self) :)

theorem oppt_solver :
    OPPT (ext (fun p : Ω × ℕ => enc p.2) fun p => Y p.2) (fun p => P.solver B M p.1 p.2) fun p => ask p.1.1 :=
  have width : PTime (fun p : Ω × ℕ => enc p.2) fun p => k p.2 := hk.pull Prod.snd .self
  have coins : OPPT (ext (fun p : Ω × ℕ => enc p.2) fun p => Y p.2) (fun y => P.findCoins B M y.1 (padCode _ y.2))
      fun y => ask y.1.1 :=
    ((P.oppt_findCoins hΩ hB hk hM).pull (fun y : Σ p : Ω × ℕ, Y p.2 => ⟨y.1, padCode _ y.2⟩)
      (ptree_ext.node (ptime_padCode width.weaken .var)) :)
  have draw := P.draw_time.pull (e' := ext (ext (fun p : Ω × ℕ => enc p.2) fun p => Y p.2) fun y => Str (k y.1.2))
    (fun x => ⟨x.1.1, x.2⟩) (PTree.self.fst.fst.node PTree.self.snd)
  coins.map (f := fun (y : Σ p : Ω × ℕ, Y p.2) (x : Str (k y.1.2)) => (P.draw y.1 x).2) (by exact (oTree_snd draw :))

end Occurs

/-- Relative to `O`, every efficient puzzle has an efficient solver that fails with probability at most `1 / (4 t n)` at
all large lengths `n`, for any given polynomial `t`. -/
def NoHardPuzzles (O : Ω) : Prop :=
  ∀ ⦃Y K : ℕ → Type⦄ [∀ n, Coded (Y n)] [∀ n, Coded (K n)] (μ : Ω → ∀ n, Law (Y n × K n)) {t : ℕ → ℕ},
    (OPPT (fun p : Ω × ℕ => enc p.2) (fun p => μ p.1 p.2) fun p => ask p.1) → PBound enc t →
    ∃ ν : ∀ p : Ω × ℕ, Y p.2 → Law (K p.2),
      (OPPT (ext (fun p : Ω × ℕ => enc p.2) fun p => Y p.2) (fun p => ν p.1 p.2) fun p => ask p.1.1) ∧
      ∀ᶠ n in atTop, t n * failureRate (μ O n) (ν (O, n)) ≤ 1 / 4

/-- **The theorems of Levin and Yao.** -/
theorem noHardPuzzles_of_inverted (hΩ : ShortAnswers Ω fun r => r) {O : Ω}
    (inverted : ¬(OWF .infinitelyOften).SecureRelativeTo O (universal O)) : NoHardPuzzles O := by
  intro Y K _ _ μ t hμ ht
  obtain ⟨B, hB, d, inverts⟩ : ∃ B, BlackBoxPPT B ∧ ∃ d, (OWF .infinitelyOften).Breaks (universal O) (B O) d := by
    by_contra none
    exact inverted fun B hB d breaks => none ⟨B, hB, d, breaks⟩
  obtain ⟨b, hb, occurs⟩ := exists_occurs hΩ hμ
  obtain ⟨q, hq, large⟩ := (((hb.add ((PBound.const 8).mul ht)).add PTime.self.pbound).add (.const 1)).exists_ptime
  let k (n : ℕ) : ℕ := q n ^ 2
  have hk : PTime enc k := hq.powConst 2
  have square (n : ℕ) : q n ≤ k n := Nat.le_self_pow two_ne_zero _
  obtain ⟨P⟩ := occurs k hk fun n => by have := large n; have := square n; omega
  refine ⟨P.solver B fun n => q n ^ (16 * d + 3) * q n, P.oppt_solver hΩ hB hk ((hq.powConst _).mulNat hq), ?_⟩
  have grows : Tendsto q atTop atTop :=
    tendsto_atTop_mono (fun n => by have := large n; dsimp only [id]; omega) tendsto_id
  have lengths : Tendsto (fun q : ℕ => (q ^ 2) ^ 7 * q ^ 2) atTop atTop := by growth
  have gap : ∀ᶠ q : ℕ in atTop, (1 - 1 / q : ℝ) ^ q ^ 2 ≤ 1 / q ^ (16 * d + 1) := by generalize 16 * d + 1 = c; growth
  filter_upwards [grows.eventually (lengths.eventually inverts), grows.eventually gap, grows.eventually_ge_atTop 3]
    with n inverts gap three
  have three' : (3 : ℝ) ≤ q n := mod_cast three
  have yao := Yao.retry_inverts (Universal.onBlocks (B O (k n ^ 7 * k n))) (P.distinct n) (P.runs O n)
    (m := q n ^ (16 * d + 3)) (q := q n) (by positivity) (by omega) <| by
      rw [Universal.invertsAll_onBlocks, ← universal_eq]
      refine (add_le_add gap le_rfl).trans_lt (lt_of_lt_of_le ?_ inverts)
      calc _ = 2 / q n * (1 / (q n : ℝ) ^ (16 * d)) := by simp only [k]; push_cast; field_simp; ring
        _ < 1 * (1 / (q n : ℝ) ^ (16 * d)) :=
          mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).2 (by linarith)) (by positivity)
        _ = _ := by rw [one_mul, pow_mul]; congr 2; push_cast; ring
  have fails := (P.failureRate_solver B (fun n => q n ^ (16 * d + 3) * q n) O n).trans yao
  have : 8 * (t n : ℝ) ≤ q n := mod_cast (by have := large n; omega : 8 * t n ≤ q n)
  refine (mul_le_mul_of_nonneg_left fails (Nat.cast_nonneg _)).trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

end OneWayHelp
