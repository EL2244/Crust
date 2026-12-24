import PRFDepth.Background.Reductions
import PRFDepth.Background.RandomFunctions
import Shared.Cryptography.Asymptotics
/-!
# A generator that adds one bit is a one-way function

So a lower bound for constructions from such generators is also one for constructions from one-way functions.
-/
noncomputable section
namespace PRFDepth
open Cryptography Shared Filter

/-- The length-preserving function that ignores one bit and applies the generator to the others. -/
def padded (f : Oracle (· + 1)) : Oracle fun k => k
  | ⟨0, z⟩ => z
  | ⟨k + 1, z⟩ => f ⟨k, Fin.tail z⟩

/-- A construction from one-way functions, applied to a generator. -/
abbrev Construction.onGenerator (F : Construction fun k => k) : Construction (· + 1) :=
  { F with eval n f := F.eval n (padded f) }

/-- A game for such a construction. -/
abbrev Game.onGenerator (G : Game fun k => k) : Game (· + 1) := { G with advantage f := G.advantage (padded f) }

theorem padded_single_call (p : Point) :
    ∃ (p' : Point) (post : Str (p'.1 + 1) → Str p.1), p'.1 ≤ p.1 ∧ ∀ f : Oracle (· + 1), post (f p') = padded f p :=
  match p with
  | ⟨0, z⟩ => ⟨⟨0, z⟩, fun _ => z, le_rfl, fun _ => rfl⟩
  | ⟨k + 1, z⟩ => ⟨⟨k, Fin.tail z⟩, id, k.le_succ, fun _ => rfl⟩

theorem Construction.HasRounds.onGenerator {F : Construction fun k => k} {r : ℕ → ℕ} (h : F.HasRounds r) :
    F.onGenerator.HasRounds r := by
  obtain ⟨w, l, hw, hl, within⟩ := h
  refine ⟨w, l, hw, hl, fun n key x => (within n key x).simulate padded fun p short => ?_⟩
  obtain ⟨p', post, shorter, answer⟩ := padded_single_call p
  exact ⟨p', post, shorter.trans short, answer⟩

/-- An inverter, checked by one call, is a distinguisher: every image is at least twice as likely under the generator as
under the uniform law. -/
theorem pr_inverts_le_gap {k : ℕ} (g : Str k → Str (k + 1)) (I : Str (k + 1) → Str k) :
    ((unif (Str k)).pr fun z => g (I (g z)) = g z) ≤ 2 * gap (law g) (unif _) fun y => decide (g (I y) = y) := by
  have count : ((Finset.univ.filter fun y => g (I y) = y).card : ℝ) ≤ (Finset.univ.filter fun z => g (I (g z)) = g z).card := by
    refine Nat.cast_le.2 (Finset.card_le_card_of_injOn I (fun y hy => ?_) fun y hy y' hy' same => ?_)
    · have : g (I y) = y := by simpa using hy
      simp [this]
    · exact (Finset.mem_filter.1 hy).2.symm.trans ((congrArg g same).trans (Finset.mem_filter.1 hy').2)
  have half : 2 * ((unif (Str (k + 1))).pr fun y => g (I y) = y) ≤ (unif (Str k)).pr fun z => g (I (g z)) = g z := by
    rw [pr_unif, pr_unif, card_str, card_str, pow_succ]
    exact le_of_eq_of_le (by field_simp) (div_le_div_of_nonneg_right count (by positivity))
  simp only [gap, pr_law, decide_eq_true_eq]
  linarith

/-- **An adversary that does not help to distinguish does not help to invert.** -/
theorem Game.Defeats.oneWay {G : Game fun k => k} {c : ℕ} (h : G.onGenerator.Defeats c (pseudorandomness _)) :
    G.Defeats c oneWayness := by
  intro I hI
  have check (i : ℕ) : ∃ R : Reduction G.onGenerator (pseudorandomness _), R.IsPolynomial ∧
      ∀ f (A : G.Adversary) k, (I i).advantage (padded f) A (k + 1) ≤ 2 * R.advantage f A k := by
    obtain ⟨S, hS, within⟩ := hI i
    let invert (k : ℕ) c (y : Str (k + 1)) (O : ∀ q, G.onGenerator.Answer q) : Str (k + 1) :=
      ((I i).tree (k + 1) c y).run (G.answers (padded fun p => O (.oracle p)) fun n x => O (.adversary n x))
    have calls (k : ℕ) c y :
        InRounds (S (k + 1)) 1 (fun q : G.onGenerator.Call => q.length ≤ S (k + 1) + k + 1) (invert k c y) := by
      refine (within (k + 1) c y).inRounds.simulate _ ?_
      rintro (p | ⟨n, x⟩) short
      · obtain ⟨p', post, shorter, answer⟩ := padded_single_call p
        exact ⟨.oracle p', post, shorter.trans (short.trans (by omega)), fun O => answer fun p => O (.oracle p)⟩
      · exact ⟨.adversary n x, id, short.trans (by omega), fun _ => rfl⟩
    obtain ⟨R, polynomial, advantage⟩ := exists_reduction (G := G.onGenerator) (H := pseudorandomness _)
      (fun k => (I i).coins (k + 1))
      (fun k c y O => decide (O (.oracle ⟨k, Fin.tail (invert k c y O)⟩) = y)) (S := fun k => S (k + 1) + k + 1) (by fun_prop)
      fun k c y => ((calls k c y).bind fun z => (InRounds.call (R := G.onGenerator.Answer) (.oracle ⟨k, Fin.tail z⟩)
        (by show k ≤ _; omega)).map fun a => decide (a = y)).of_le (by omega)
    refine ⟨R, polynomial, fun f A k => ?_⟩
    rw [advantage, ← Law.ex_const_mul]
    refine Law.ex_mono _ fun c => le_of_eq_of_le ?_
      (pr_inverts_le_gap (fun z => f ⟨k, z⟩) fun y => Fin.tail (invert k c y (G.onGenerator.answers f A)))
    exact pr_unif_comp (law_restrict (Fin.succ_injective k)) fun z : Str k =>
      f ⟨k, Fin.tail (invert k c (f ⟨k, z⟩) (G.onGenerator.answers f A))⟩ = f ⟨k, z⟩
  choose R polynomial inverts using check
  obtain ⟨f, A, breaks, useless⟩ := h R polynomial
  refine ⟨padded f, A, breaks, fun i => not_not.2 ?_⟩
  refine (((not_not.1 (useless i)).poly_mul (.const 2)).comp (k := (· - 1)) (c := 2) ?_).of_le ?_
  · filter_upwards [eventually_ge_atTop 3] with k large
    exact le_trans (by omega) ((Nat.mul_le_mul_right (k - 1) (by omega : 2 ≤ k - 1)).trans (sq _).ge)
  · filter_upwards [eventually_ge_atTop 1] with k pos
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' pos
    have nonneg : 0 ≤ (I i).advantage (padded f) A (k + 1) := Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..
    simpa [abs_of_nonneg nonneg] using inverts i f A k

end PRFDepth
