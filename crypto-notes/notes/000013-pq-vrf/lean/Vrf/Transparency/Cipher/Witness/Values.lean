import Vrf.Transparency.Cipher.Witness.FormPins
import Vrf.Transparency.Quantum.Witness.Primitive
import Vrf.Transparency.Quantum.Witness.Modes
import Vrf.Transparency.Quantum.Proof.Hidden.Lifts
/-! # Pins that read the ideal values and the lifts at a quantum attacker -/
noncomputable section
namespace Vrf.Transparency.Post.Reading
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Fintype Pins
attribute [-simp] Threshold.Witness.Pg.pure_eq Threshold.Witness.call_bind Threshold.Witness.sample_bind
set_option exponentiation.threshold 400

/-- Pin: the first bound of `Valued` at two and three points to a coset, which is below `2^-10` at the work `2^100` and `2^40` requests. -/
theorem valued (μ : ℕ) (hμ : μ = 2 ∨ μ = 3) {K F : Type} [AddCommGroup K] [AddCommGroup F] [Fintype K] [Fintype F] (inn out : K →+ F)
    (z : Ideal.Sized 128 inn out) (q d h q' d' h' : ℕ) (x : ℝ) (v : Valued inn out inn out 1 q d h q' d' h' (2 ^ 40) x) :
    |x| ≤ keyedBound 1 μ (2 ^ 40) (2 ^ 128) (2 ^ 128) (2 ^ 320) (work q (max d (2 ^ 40 + 1 : ℕ)) h) (work q' d' (h' + 1 : ℕ)) ∧
    √(16 * 2 ^ 100 / 2 ^ 128) ≤ keyedBound 1 μ (2 ^ 40) (2 ^ 128) (2 ^ 128) (2 ^ 320) (2 ^ 100) (2 ^ 100) ∧
    keyedBound 1 μ (2 ^ 40) (2 ^ 128) (2 ^ 128) (2 ^ 320) (2 ^ 100) (2 ^ 100) ≤ 1 / 2 ^ 10 := by
  have a : Nat.card inn.range = 2 ^ 128 := by
    rw [← z.key, ← Nat.card_eq_fintype_card]; exact (Nat.card_congr (AddMonoidHom.ofInjective z.inj).toEquiv).symm
  have := v.1 μ (by omega)
  rw [a, z.image, z.block] at this
  refine ⟨by exact_mod_cast this, ?_⟩
  have lo (e : ℝ) (he : 2 / 2 ^ 128 ≤ e) : √(16 * 2 ^ 100 / 2 ^ 128) ≤ √(8 * 2 ^ 100 * e) := Real.sqrt_le_sqrt (by linarith)
  have hi (e : ℝ) (he : e ≤ 3 / 2 ^ 128) : √(8 * 2 ^ 100 * e) ≤ 1 / 2 ^ 11 := Real.sqrt_le_iff.2 ⟨by positivity, by linarith⟩
  rcases hμ with rfl | rfl
  · have e : max ((2 : ℕ) / 2 ^ 128 : ℝ) (2 / 2 ^ 128) = 2 / 2 ^ 128 := by norm_num
    have := lo _ le_rfl; have := hi (2 / 2 ^ 128) (by norm_num)
    simp only [keyedBound, e]; generalize √(8 * 2 ^ 100 * _ : ℝ) = y at *; generalize √(16 * 2 ^ 100 / _ : ℝ) = y' at *
    constructor <;> norm_num at * <;> linarith
  · have e : max ((3 : ℕ) / 2 ^ 128 : ℝ) (2 / 2 ^ 128) = 3 / 2 ^ 128 := by norm_num
    have := lo (3 / 2 ^ 128) (by norm_num); have := hi _ le_rfl
    simp only [keyedBound, e]; generalize √(8 * 2 ^ 100 * _ : ℝ) = y at *; generalize √(16 * 2 ^ 100 / _ : ℝ) = y' at *
    constructor <;> norm_num at * <;> linarith
/-- Pin: with one quantum query on each side and one request, the values for the anchored generation and for entry keys are below `2^-58`. -/
theorem oneQuery (X K S F C Sd Pf Z : Type) (V : Z → Type) [Field F] [AddCommGroup K] [Fintype F] [Fintype K] [Fintype S] [Nonempty S]
    [Fintype Sd] [Nonempty Sd] (inn out : K →+ F) (z : Ideal.Sized 136 inn out) (E₀ : Env Z V) (hE : Whole E₀) :
    let W := anchoredWorld (X := X) (S := S) (F := F) (C := C) (P := Pf) (Sd := Sd) E₀
    (∀ j D, Budget Prober.oracle isTest isInput isLabel D 1 1 0 1 1 1 1 →
      |Ideal.ideally fun P => fresh (Anchored.labelling (Ideal.keyed inn out P)) W j (Ideal.fixing P D)| ≤ 1 / 2 ^ 58) ∧
    ∀ D, Budget Sum.isLeft (fun _ => false) (· matches .inl (.inl (.inl (.inr (.inl _))))) Sum.isRight D 1 1 0 1 1 1 1 →
      |Ideal.ideally fun P => sealing W further (fun k => Ideal.keyed inn out P k) (Ideal.fixing P D)| ≤ 1 / 2 ^ 58 := by
  have w (d h : ℝ) (hd : d ≤ 2) (hh : h ≤ 2) : work (1 : ℕ) d h ≤ 25 := by
    have a : √h ≤ 1.5 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    have b : √((1 : ℕ) * d) ≤ 1.5 := Real.sqrt_le_iff.2 ⟨by norm_num, by push_cast; linarith⟩
    exact (pow_le_pow_left₀ (by positivity) (show √h + 2 * √((1 : ℕ) * d) ≤ (5 : ℝ) by generalize √((1 : ℕ) * d : ℝ) = y at *; generalize √h = x at *; linarith) 2).trans (by norm_num)
  have fig (r : ℕ) (hr : r ≤ 4) (W : ℝ) (h0 : 0 ≤ W) (h : W ≤ 25) : modeFigure r W ≤ 1 / 2 ^ 58 := by
    have r4 : (r : ℝ) ≤ 4 := by exact_mod_cast hr
    have a : √(16 * W / 2 ^ 128) ≤ 20 / 2 ^ 64 := Real.sqrt_le_iff.2 ⟨by positivity, by linarith⟩
    have b : (r ^ 2 * W / 2 ^ 128) ^ 3 + r ^ 2 * W / 2 ^ 184 ≤ (4 ^ 2 * 25 / 2 ^ 128) ^ 3 + 4 ^ 2 * 25 / 2 ^ 184 := by gcongr
    unfold modeFigure; norm_num at *; linarith
  have m := max_le (w (max (1 : ℕ) (1 + 1 : ℕ)) (0 : ℕ) (by norm_num) (by norm_num)) (w (1 : ℕ) (1 + 1 : ℕ) (by norm_num) (by norm_num))
  exact ⟨fun j D b => ((modeAnchored X K S F C Sd Pf Z V inn out E₀ j 1 1 0 1 1 1 1 D hE b).2 (.inr z) (by norm_num)).trans
      (fig 1 (by norm_num) _ (le_max_of_le_left (sq_nonneg _)) m),
    fun D b => ((modeSealing X K S F C Sd Pf Z V inn out E₀ 1 1 0 1 1 1 1 D hE (by
      convert b using 2 with x)).2 (.inr z) (by norm_num)).trans
      (fig 4 le_rfl _ (le_max_of_le_left (sq_nonneg _)) m)⟩
/-- Witness: a quantum query to the permutation, followed by a request, meets such budgets, and none with no round and one classical query. -/
theorem budgetMet {Q : Type} {A : Q → Type} [∀ x, Nonempty (A x)] (a t u r : Q → Bool) (x : Q) (hx : r x = true) (ht : t x = false) :
    let D : Prog ((Bool × ZMod 2) ⊕ Q) (Two (fun _ => ZMod 2) A) Prop := differ.via fun y => call (Sum.inl (true, y))
    Budget a t u r (D >>= fun p => (fun _ => p) <$> call (Sum.inr x)) 1 1 0 1 1 1 1 ∧ ∀ q q' d' h' n, (∀ x, t x = false) →
      ¬ Budget a t u r D q 0 1 q' d' h' n := by
  intro D
  have one o (ho : ∀ y, Reads (Sum.elim all a) o (call (R := Two (fun _ => ZMod 2) A) (Sum.inl (true, y))) 1) : Counted (Sum.elim all a) o 1 1 1 0 D :=
    ((Qrom.counting.2.1 _ _ _ differ all all).2 1 1 1 0 (Witness.oneQuery.1.map _)).2.2.2 _ _ _ _ o 1 ho
  refine ⟨⟨?_, ?_, ?_⟩, fun q q' d' h' n hn b => ?_⟩
  · exact ((Qrom.counting.2.1 _ _ _ D _ _).2 1 1 1 0 (one _ fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩)).2.2.1 _ _ 0 fun _ => by
      simp [Law.Calls, call, ht, Functor.map, Prog.bind]
  · exact ((Qrom.counting.2.1 _ _ _ D _ _).2 1 1 1 0 (one _ fun _ => ⟨rfl, zero_le_one, fun _ => trivial⟩)).2.2.1 _ _ 1 fun _ => by
      simp [Law.Calls, call, hx, Functor.map, Prog.bind]
  · exact Hop.calls_add (n := 0) (m := 1) (calls_via_zero (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) differ) fun _ => by
      simp [Law.Calls, call, hx, Functor.map, Prog.bind]
  · refine (differ_needs (A := Two (fun _ : Bool × ZMod 2 => ZMod 2) A) (fun y => call (Sum.inl (true, y))) (fun | .inl c => call c.2 | .inr y => pure (Classical.arbitrary (A y))) (Sum.elim all a) (Sum.elim all t)
      (fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩) (fun y => ?_) fun _ => rfl).2 q b.perm
    rcases y with _ | _
    exacts [⟨rfl, le_rfl, fun _ => trivial⟩, trivial]
end Vrf.Transparency.Post.Reading
