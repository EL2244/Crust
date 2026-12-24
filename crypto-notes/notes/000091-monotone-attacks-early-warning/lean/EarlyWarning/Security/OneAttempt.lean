import EarlyWarning.Security.Listing

/-!
# To recognize the key, an attacker has to ask for it

This is Step 2 of the proof of Theorem 9.1. The games with the real and with a uniform key are both identical to the ideal
game until the attacker asks for `F` at `(pk, ct₀, P)`.
-/

noncomputable section
namespace EarlyWarning

theorem abs_ex_le_ex {α : Type} (μ : Law α) {φ ψ : α → ℝ} (h : ∀ a, |φ a| ≤ ψ a) : |μ.ex φ| ≤ μ.ex ψ :=
  (μ.abs_ex_le φ).trans (μ.ex_mono h)

/-- For an attempt with the coins `c`, how much more often `A` accepts with the real key than with a uniform one. -/
def keyGap (A : Hashes → Shown → Law Bool) (c : AttemptCoins) : ℝ :=
  (unif Hashes).ex fun O => (unif Key).ex fun other =>
    (A O (shown (c.point O) (O.F (c.point O)))).pr (· = true) -
      (A O (shown (c.point O) ((O.F (c.point O)).1, other))).pr (· = true)

theorem Simulator.abs_keyGap_le {ops} {A : Hashes → Shown → Law Bool} {Q T : ℝ} (S : Simulator ops A Q T) (guess : Bool → Secret)
    (c : AttemptCoins) : |keyGap A c| ≤ (unif Hashes).ex fun O => S.lists guess O (c.point O) := by
  rw [keyGap, c.ex_hash_last fun O p hash => (unif Key).ex fun other =>
    (A O (shown p hash)).pr (· = true) - (A O (shown p (hash.1, other))).pr (· = true)]
  refine abs_ex_le_ex _ fun O => ?_
  generalize c.point O = p
  rw [lists, ex_unif_pair, ex_unif_pair]
  refine abs_ex_le_ex _ fun tag => ?_
  -- `accepts stored key` is the probability of accepting when `F` has the key `stored` and the attacker is shown `key`.
  let accepts (stored key : Key) : ℝ := (A (O.withHash p (tag, stored)) (shown p (tag, key))).pr (· = true)
  have swap : ((unif Key).ex fun key => (unif Key).ex fun other => accepts key key - accepts key other) =
      (unif Key).ex fun key => (unif Key).ex fun other => accepts key key - accepts other key := by
    simp only [Law.ex_sub]
    rw [Law.ex_comm _ _ accepts]
  refine (congrArg abs swap).trans_le (abs_ex_le_ex _ fun key => Law.abs_ex_le_const _ fun other => ?_)
  exact (S.abs_sub_le ..).trans (Law.pr_mono _ fun _ => .inr)

end EarlyWarning
