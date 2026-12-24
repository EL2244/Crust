import OneWayActions.Statements
import OneWayActions.Vectors.Hardness
import OneWayActions.Actions.Basic
import OneWayActions.OneOracle.Operations
import OneWayActions.Background.Symmetry

/-!
# Encoding is a homomorphic one-way function

This is Corollary 7.4, with `N = n`. A vote adds two encodings, because every voter can add their hashes. And no small
circuit decodes, because it effectively has one short hash to work from, which exponentially many vectors share.
-/

noncomputable section
namespace OneWayActions.Vectors
open Complexity Cryptography Filter Matrix Shared

/-- Add two vectors, or their hashes. -/
def add (n : ℕ) : Operation (Str n) Unit
  | r, some u, some v => .inr (r (u + v))
  | _, _, _ => .inl ()

theorem passes_add (n : ℕ) : (towers.tower n).Passes (add n) := fun j _ _ => RandomHash.passes_of_forall <| by
  rintro W (_ | u) (_ | v)
  case some.some =>
    have hash (z) : W *ᵥ ((towers.tower n).level j).rep W z = W *ᵥ z := RandomHash.hash_rep _ W z
    exact congrArg Sum.inr ((RandomHash.rep_eq_rep _ W).2 (show W *ᵥ _ = W *ᵥ (u + v) by simp only [mulVec_add, hash]))
  all_goals rfl

/-- The player sees the encoding of a uniform vector, and has to write down the vector. -/
@[reducible] def decodingGame (n : ℕ) : Game (Str n) (Str (towers.length n)) where
  Challenge := Str n
  Slot := Unit
  Input := Idx (Str (towers.length n))
  Output := Idx (Str n)
  draw := unif (Str n)
  shown v _ := v
  input _ y := bitsOf (y ())
  wins v output := output = bitsOf v

theorem fits_decodingGame (n : ℕ) : (decodingGame n).Fits (towers.length n + n + 1) :=
  ⟨by simp, show len (Str _) ≤ _ by simp [len_fun, len_F2]; omega, show len (Str n) ≤ _ by simp [len_fun, len_F2]; omega⟩

/-- In the quotient, adding a vector whose hash is zero changes nothing that the player sees, and there are many of these. -/
theorem valueAtMost_decodingGame {n j : ℕ} {N : ℝ} (pos : 0 < N) (le : N ≤ 2 ^ (n / 10)) (low : j ≤ 2 * n / 5) :
    (decodingGame n).ValueAtMost ((towers.tower n).level j).keys ((towers.tower n).level j).hash (1 / N) := by
  refine fun encode A => Law.ex_le_const _ fun W => ?_
  refine pr_guess_le (fun k : {v // W *ᵥ pad v = 0} => Equiv.addLeft (pad k.1)) ?distinct bitsOf_injective ?blind pos
    (le.trans ?many)
  case distinct => exact fun v k k' eq => Subtype.ext (pad_injective (add_right_cancel eq))
  case blind => exact fun k v => by simp [mulVec_add, k.2]
  case many => exact_mod_cast many_in_kernel low W

/-- In almost all worlds, encodings are hard to decode. -/
theorem eventually_hard_to_decode : ∀ᶠ w in towers.hashing.worlds, ∀ᶠ n in atTop,
    w.oracle.HardToSolve (hardness n) (law (towers.encode w n)) fun y v => towers.encode w n v = y := by
  have hard := resists.eventually_hardToWin (fun n (_ : Unit) => decodingGame n) (size := fun n => towers.length n + n + 1)
    (by fun_prop) (fun _ => by simpa using Nat.one_le_two_pow) (fun n _ => fits_decodingGame n)
    (eventually_two_mul_hardness_le.mono fun n le _ _ => valueAtMost_decodingGame (mul_pos two_pos (hardness_pos n)) le)
  refine hard.mono fun w hard => hard.mono fun n hard A circuit => le_trans ?_ (hard () A circuit)
  exact (unif (Str n)).pr_mono fun v ⟨u, output, same⟩ => by rwa [towers.encode_injective w n same] at output

/-- **Corollary 7.4 and Theorem 1.1(b).** -/
theorem eventually_hasHomomorphicOneWayFunction :
    ∀ᶠ w in towers.hashing.worlds, w.oracle.HasHomomorphicOneWayFunction hardness := by
  have encodes := towers.eventually_encodes (α := Σ n, Str n) PTime.self.sigmaFst
    (bounded_str (towers.ptime_length PTime.self.sigmaFst)) Sigma.snd fun _ y => y
  have adds := towers.eventually_operates (α := Σ n, Str (towers.length n) × Str (towers.length n))
    PTime.self.sigmaFst (bounded_str (towers.ptime_length PTime.self.sigmaFst)) (fun a => passes_add a.1)
    (fun a => a.2.1) (fun a => a.2.2) fun _ => Sum.elim 0 id
  filter_upwards [encodes, adds, eventually_hard_to_decode] with w encodes adds hard
  exact ⟨towers.length, towers.encode w,
    fun n y => Sum.elim 0 id ((add n id (towers.decode w n y.1) (towers.decode w n y.2)).map id (towers.encode w n)),
    (towers.ptime_length .self).polyTime, encodes, adds, towers.encode_injective w, fun n u v => by simp [add], hard⟩

end OneWayActions.Vectors
