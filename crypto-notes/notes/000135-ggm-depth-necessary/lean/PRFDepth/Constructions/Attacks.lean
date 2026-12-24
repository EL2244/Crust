import PRFDepth.PolyTime.Rules
import PRFDepth.Background.RandomFunctions
/-!
# What a machine can turn into an attack on the generator

A hybrid argument writes an adversary's advantage as a sum of terms, each of which is an advantage against the generator.
The reduction picks one term at random. This file makes that a calculus: `Exploits e Δ w k` says that `Δ` is a polynomial
multiple of the advantage of a machine, and such quantities can be added and averaged.

Everything depends on a parameter `a`, which includes the world `w a` and the length `k a` under attack. The machine is given
only the code `e a`, and learns about the world by its calls. This is what makes the reduction fully black-box.
-/
noncomputable section
namespace PRFDepth
open Complexity Cryptography Shared Finset

variable {α α' : Type} {m : ℕ → ℕ} {G : Game m} [∀ n, Coded (G.Input n)] [∀ n, Coded (G.Output n)] {e : α → Tree}
  {e' : α' → Tree} {w : α → G.World} {k B : α → ℕ} {Δ Δ' : α → ℝ} {Z : α → Type} [∀ a, Coded (Z a)]

/-- The advantage of a test against the generator. -/
abbrev Game.World.advantage {G : Game m} (w : G.World) (k : ℕ) (D : Str (m k) → Bool) : ℝ :=
  gap (law (w.oracle.at k)) (unif _) D

/-- `Δ` is the advantage of a machine that makes a random choice and then runs a test, all in polynomial time. -/
def IsAdvantage (e : α → Tree) (Δ : α → ℝ) (w : α → G.World) (k : α → ℕ) : Prop :=
  ∃ (Z : α → Type) (_ : ∀ a, Coded (Z a)) (μ : ∀ a, Law (Z a)) (D : ∀ a, Z a → Str (m (k a)) → Bool), PSample e μ ∧
    OTime (ext (ext e Z) fun p => Str (m (k p.1))) (fun p => D p.1.1 p.1.2 p.2) (fun p => (w p.1.1).both) ∧
    ∀ a, Δ a = (μ a).ex fun z => (w a).advantage (k a) (D a z)

/-- `Δ` is the advantage of such a machine, times a positive number that can be computed in unary. -/
def Exploits (e : α → Tree) (Δ : α → ℝ) (w : α → G.World) (k : α → ℕ) : Prop :=
  ∃ B : α → ℕ, PTime e B ∧ IsAdvantage e (fun a => Δ a / (B a + 1)) w k

/-! ## Choosing a term with fair coins -/

/-- Fair coins give a die with any polynomial number of faces, rounded up to a power of two. -/
theorem exists_die (hB : PBound e B) :
    ∃ N : α → ℕ, PTime e N ∧ (∀ a, B a ≤ N a) ∧ PSample e fun a => unif (Fin (N a + 1)) := by
  obtain ⟨b, hb, le⟩ := hB.exists_ptime
  have few : PBound e fun a => 2 ^ ((b a).log2 + 1) :=
    (hb.pbound.two_pow_of_le_log (m := fun a => (b a).log2) 1 (by simp)).mul (.const 2)
  have hN : PTime e fun a => 2 ^ ((b a).log2 + 1) - 1 := by ptime
  have card (a : α) : Nat.card (Str ((b a).log2 + 1)) = 2 ^ ((b a).log2 + 1) - 1 + 1 := by
    simp [Nat.sub_add_cancel Nat.one_le_two_pow]
  have listed : Listed e fun a => Str ((b a).log2 + 1) := .words (by ptime) few
  exact ⟨_, hN, fun a => Nat.le_sub_one_of_lt ((le a).trans_lt Nat.lt_log2_self),
    PSample.congr (ν := fun a => law fun coins => numbering (card a) coins) (by ptime)
      fun a => (law_bijective (numbering (card a)).bijective).symm⟩

theorem ex_die {B N : ℕ} (le : B ≤ N + 1) (φ : ℕ → ℝ) :
    ((unif (Fin (N + 1))).ex fun i => if i.val < B then φ i else 0) = (∑ i ∈ range B, φ i) / (N + 1) := by
  have total := sum_eq_card_mul_ex_unif fun i : Fin (N + 1) => if i.val < B then φ i else 0
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < B then φ i else 0), ← sum_filter,
    show (range (N + 1)).filter (· < B) = range B by ext; simp; omega] at total
  rw [total, Fintype.card_fin, Nat.cast_succ, mul_div_cancel_left₀ _ (by positivity)]

/-! ## Machines -/

namespace IsAdvantage

theorem congr (h : IsAdvantage e Δ w k) (same : ∀ a, Δ' a = Δ a) : IsAdvantage e Δ' w k := funext same ▸ h

theorem test {D : ∀ a, Str (m (k a)) → Bool}
    (h : OTime (ext e fun a => Str (m (k a))) (fun p => D p.1 p.2) fun p => (w p.1).both) :
    IsAdvantage e (fun a => (w a).advantage (k a) (D a)) w k :=
  ⟨fun _ => Unit, inferInstance, fun _ => .pure (), fun a _ => D a, by ptime, by ptime, by simp⟩

theorem zero : IsAdvantage e (fun _ => 0) w k :=
  (test (D := fun _ _ => false) (PTime.const false).oTime).congr (by simp [gap])

theorem pull (h : IsAdvantage e Δ w k) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    IsAdvantage e' (fun a => Δ (φ a)) (fun a => w (φ a)) fun a => k (φ a) :=
  let ⟨Z, _, μ, D, hμ, hD, eq⟩ := h
  have test := hD.pull (e' := ext (ext e' fun a => Z (φ a)) fun p => Str (m (k (φ p.1)))) (fun p => ⟨⟨φ p.1.1, p.1.2⟩, p.2⟩)
    (((hφ.ext_map Z).pull _ ptree_ext).node PTree.self.snd)
  ⟨fun a => Z (φ a), inferInstance, fun a => μ (φ a), fun a => D (φ a), hμ.pull φ hφ, test, fun a => eq (φ a)⟩

theorem ex {ζ : ∀ a, Law (Z a)} {Δ : ∀ a, Z a → ℝ} (hζ : PSample e ζ)
    (h : IsAdvantage (ext e Z) (fun p => Δ p.1 p.2) (fun p => w p.1) fun p => k p.1) :
    IsAdvantage e (fun a => (ζ a).ex (Δ a)) w k := by
  obtain ⟨Y, _, μ, D, hμ, hD, eq⟩ := h
  have pair : PTime (ext (ext e Z) Y) fun p => (⟨p.1.2, p.2⟩ : Σ z, Y ⟨p.1.1, z⟩) := PTree.self.fst.snd.node PTree.self.snd
  have both := hμ.map (Y := fun p => Σ z, Y ⟨p.1, z⟩) (f := fun p y => ⟨p.2, y⟩) pair
  have test := hD.pull (e' := ext (ext e fun a => Σ z, Y ⟨a, z⟩) fun p => Str (m (k p.1)))
    (fun p => ⟨⟨⟨p.1.1, p.1.2.1⟩, p.1.2.2⟩, p.2⟩)
    (((PTree.self.fst.fst.node PTree.self.fst.snd.fst).node PTree.self.fst.snd.snd).node PTree.self.snd)
  exact ⟨fun a => Σ z, Y ⟨a, z⟩, inferInstance, fun a => (ζ a).bind fun z => (μ ⟨a, z⟩).map (⟨z, ·⟩),
    fun a z => D ⟨a, z.1⟩ z.2, hζ.bind both, test, fun a => (ζ a).ex_congr fun z => eq ⟨a, z⟩⟩

theorem ite {c : α → Prop} [DecidablePred c] (hc : PDec e c) (h : IsAdvantage e Δ w k) (h' : IsAdvantage e Δ' w k) :
    IsAdvantage e (fun a => if c a then Δ a else Δ' a) w k := by
  obtain ⟨⟨Y, _, μ, D, hμ, hD, eq⟩, Y', _, μ', D', hμ', hD', eq'⟩ := And.intro h h'
  have both : OTime (ext (ext e fun a => Y a × Y' a) fun p => Str (m (k p.1)))
      (fun p => (D p.1.1 p.1.2.1 p.2, D' p.1.1 p.1.2.2 p.2)) fun p => (w p.1.1).both := .pair (by ptime) (by ptime)
  refine ⟨fun a => Y a × Y' a, inferInstance, _, fun a z y => if c a then D a z.1 y else D' a z.2 y, hμ.prod hμ',
    both.apply fun p v => if c p.1.1 then v.1 else v.2, fun a => ?_⟩
  by_cases holds : c a <;> simp [holds, eq, eq', Law.ex_prod]

end IsAdvantage

/-! ## The calculus -/

namespace Exploits

theorem congr (h : Exploits e Δ w k) (same : ∀ a, Δ' a = Δ a) : Exploits e Δ' w k := funext same ▸ h

theorem pull (h : Exploits e Δ w k) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Exploits e' (fun a => Δ (φ a)) (fun a => w (φ a)) fun a => k (φ a) :=
  let ⟨_, hB, h⟩ := h
  ⟨_, hB.pull φ hφ, IsAdvantage.pull h φ hφ⟩

theorem test (D : ∀ a, Str (m (k a)) → Bool)
    (h : OTime (ext e fun a => Str (m (k a))) (fun p => D p.1 p.2) fun p => (w p.1).both) :
    Exploits e (fun a => (w a).advantage (k a) (D a)) w k := ⟨_, .const 0, (IsAdvantage.test h).congr (by simp)⟩

theorem zero : Exploits e (fun _ => 0) w k := ⟨_, .const 0, IsAdvantage.zero.congr (by simp)⟩

theorem ite {c : α → Prop} [DecidablePred c] (hc : PDec e c) (h : Exploits e Δ w k) (h' : Exploits e Δ' w k) :
    Exploits e (fun a => if c a then Δ a else Δ' a) w k :=
  let ⟨⟨_, hB, h⟩, _, hB', h'⟩ := And.intro h h'
  ⟨_, .ite hc hB hB', (h.ite hc h').congr fun a => by by_cases holds : c a <;> simp [holds]⟩

theorem scale (h : Exploits e (fun a => Δ a / (B a + 1)) w k) (hB : PTime e B) : Exploits e Δ w k := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨fun a => B a * C a + B a + C a, by ptime, h.congr fun a => by rw [div_div]; congr 1; push_cast; ring⟩

/-- **Averaging.** The machine makes the random choice itself. It sometimes gives up, so that the loss is the same for all
choices. -/
theorem ex {ζ : ∀ a, Law (Z a)} {Δ : ∀ a, Z a → ℝ}
    (h : Exploits (ext e Z) (fun p => Δ p.1 p.2) (fun p => w p.1) fun p => k p.1)
    (hζ : PSample e ζ := by ptime) (hZ : Bounded e Z := by ptime) : Exploits e (fun a => (ζ a).ex (Δ a)) w k := by
  obtain ⟨B, hB, h⟩ := h
  obtain ⟨b, hb, below⟩ := hB.pbound.exists_forall_le hZ
  obtain ⟨N, hN, enough, die⟩ := exists_die hb
  have even : IsAdvantage (ext e Z) (fun p => Δ p.1 p.2 / (N p.1 + 1)) (fun p => w p.1) fun p => k p.1 := by
    refine (IsAdvantage.ex (Δ := fun p (i : Fin (N p.1 + 1)) => if i.val < B p + 1 then Δ p.1 p.2 / (B p + 1) else 0)
      (die.pull Sigma.fst ptree_ext) (.ite (by ptime) (by ptime) .zero)).congr fun p => ?_
    rw [ex_die (Nat.succ_le_succ ((below p).trans (enough _))) fun _ => Δ p.1 p.2 / (B p + 1), sum_const, card_range,
      nsmul_eq_mul, Nat.cast_succ, mul_div_cancel₀ _ (by positivity)]
  exact ⟨N, hN, (IsAdvantage.ex (Δ := fun a z => Δ a z / (N a + 1)) hζ even).congr fun a => (Law.ex_div_const ..).symm⟩

/-- **Summing.** The machine picks one of the terms at random. -/
theorem sum {Δ : α → ℕ → ℝ} (h : Exploits (ext e fun _ => ℕ) (fun p => Δ p.1 p.2) (fun p => w p.1) fun p => k p.1)
    (hB : PTime e B) : Exploits e (fun a => ∑ i ∈ range (B a), Δ a i) w k := by
  obtain ⟨N, hN, enough, die⟩ := exists_die hB.pbound
  exact ((ex (Δ := fun a (i : Fin (N a + 1)) => if i.val < B a then Δ a i else 0)
    (.ite (by ptime) (by ptime) .zero) die).congr fun a => (ex_die (Nat.le_succ_of_le (enough a)) (Δ a)).symm).scale hN

theorem add (h : Exploits e Δ w k) (h' : Exploits e Δ' w k) : Exploits e (fun a => Δ a + Δ' a) w k :=
  (sum (Δ := fun a i => if i = 0 then Δ a else Δ' a) (.ite (by ptime) (by ptime) (by ptime)) (.const 2)).congr
    (by simp [sum_range_succ])

/-- **The hybrid argument.** -/
theorem hybrid (H : α → ℕ → ℝ) {Δ : (Σ _ : α, ℕ) → ℝ} (h : Exploits (ext e fun _ => ℕ) Δ (fun p => w p.1) fun p => k p.1)
    (hB : PTime e B) (step : ∀ a, ∀ i < B a, Δ ⟨a, i⟩ = H a i - H a (i + 1)) :
    Exploits e (fun a => H a 0 - H a (B a)) w k := by
  refine (sum (Δ := fun a i => Δ ⟨a, i⟩) h hB).congr fun a => ?_
  rw [sum_congr rfl fun i hi => step a i (mem_range.1 hi), sum_range_sub']

/-- **Squaring.** The machine runs the test both on the challenge and on a sample of its own, as in Remark 6.3. -/
theorem square (D : ∀ a, Str (m (k a)) → Bool) (hk : PTime e k) (hm : PTime e fun a => m (k a))
    (h : OTime (ext e fun a => Str (m (k a))) (fun p => D p.1 p.2) fun p => (w p.1).both) :
    Exploits e (fun a => (w a).advantage (k a) (D a) ^ 2) w k := by
  have own {Z : α → Type} [∀ a, Coded (Z a)] (sample : ∀ a, Z a → Str (m (k a))) (real : Bool)
      (hs : OTime (ext e Z) (fun p => sample p.1 p.2) fun p => (w p.1).both) :
      Exploits (ext e Z) (fun p => (w p.1).advantage (k p.1) fun y => real == (D p.1 (sample p.1 p.2) && D p.1 y))
        (fun p => w p.1) fun p => k p.1 :=
    have verdict := hs.bind (fun p => D p.1) (by ptime)
    test _ ((OTime.pair (g := fun p => D p.1.1 p.2) (verdict.pull _ (ptree_ext (ι := fun p => Str (m (k p.1)))))
      (by ptime)).apply fun _ v => real == (v.1 && v.2))
  have real := ex (ζ := fun a => unif (Str (k a))) (Δ := fun a z => (w a).advantage (k a) fun y =>
    true == (D a ((w a).oracle.at (k a) z) && D a y)) (own (fun a => (w a).oracle.at (k a)) true (by ptime))
  have uniform := ex (ζ := fun a => unif (Str (m (k a)))) (Δ := fun a u => (w a).advantage (k a) fun y =>
    false == (D a u && D a y)) (own (fun _ u => u) false PTime.var.oTime)
  refine (real.add uniform).congr fun a => ?_
  have yes (a b : Bool) : indicator (true == (a && b)) = indicator a * indicator b := by
    cases a <;> cases b <;> simp [indicator]
  have no (a b : Bool) : indicator (false == (a && b)) = 1 - indicator a * indicator b := by
    cases a <;> cases b <;> simp [indicator]
  simp only [gap_eq, ex_law, yes, no, Law.ex_sub, Law.ex_const, Law.ex_const_mul, Law.ex_mul_const]
  ring

end Exploits
end PRFDepth
