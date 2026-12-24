import Vrf.Lattice.Proof.Altered.Game
import Vrf.Lattice.Proof.Altered.Keys
import Vrf.Lattice.Proof.Altered.Coding
import Vrf.Lattice.Proof.Altered.Masked
import Vrf.Lattice.Proof.Altered.Wild
import Vrf.Lattice.Proof.Altered.Absorbs
import Vrf.Lattice.Proof.Altered.Tests
import Vrf.Lattice.Proof.Altered.Fair
import Vrf.Lattice.Proof.Lifts.Main
import Vrf.Lattice.Proof.Unpred.Steps
import Vrf.Lattice.Proof.Unpred.Draws
/-! # Theorem 5 -/
namespace Vrf.Lattice.Altered
open Claims

theorem KeyBound.mono {P : Params} [NeZero P.q] {e e' : ℕ} (h : KeyBound P e) (l : e' ≤ e) : KeyBound P e' :=
  have m : (2⁻¹ : ENNReal) ^ e ≤ 2⁻¹ ^ e' := pow_le_pow_right_of_le_one' (by simp) l
  ⟨h.1.trans m, fun y hy => (h.2 y hy).trans m⟩
/-- From the distance to the game after step 6. -/
theorem unalteredWith_of {S : Step6} [NeZero S.P.q] {ψ : PMF ℤ} {root last : ℕ} (hP : S.P.Sized) (keys : KeyBound S.P (S.P.T + 12))
    (wild : Wild S.P (S.P.T + 12)) (near : Secrecy.ReachedWith S ψ root last) : S.UnalteredWith ψ root last :=
  fun rule pr A q d h N cA sA n => by
  have a := (abs_le.1 (near rule pr _ q d (h + 10) N (fair cA sA) n).1).2
  have b := (after6 S.P hP A q d h N cA sA n).trans (absorbs S.P q d h N keys wild)
  have c := tests S.P rule A.shadow
  rw [show h + 10 + 2 * N + 8 = h + 2 * N + 18 by omega, Secrecy.realGame] at a
  linarith
theorem unaltered_of {S : Step6} [NeZero S.P.q] {root last : ℕ} (hP : S.P.Sized) (keys : KeyBound S.P (S.P.T + 12))
    (wild : Wild S.P (S.P.T + 12)) (near : Secrecy.Reached S root last) : S.Unaltered root last :=
  (Secrecy.claims_tern S).2.2 ▸ unalteredWith_of hP keys wild near
theorem keyBounds : KeyBounds := keyBounds_of mirror sameBody maskedGiven Unpred.small Unpred.cutRange Unpred.floorStep
  Unpred.fanStep Unpred.bindStep Unpred.drawn Unpred.redraw
theorem theorem5_of (near : Moduli fun S _ root last => Secrecy.Reached S root last) : Theorem5 := by
  obtain ⟨k1, k3, k5, kt⟩ := keyBounds
  obtain ⟨w1, w3, w5, wt⟩ := wilds
  obtain ⟨s1, s3, s5, st⟩ := allSized
  obtain ⟨a, b, c, d, e, f, g⟩ := near
  exact ⟨⟨unaltered_of s1 (k1.mono (by decide)) w1 a, Lifts.lifts _⟩, ⟨unaltered_of s1 (k1.mono (by decide)) w1 b, Lifts.lifts _⟩,
    ⟨unaltered_of s3 (k3.mono (by decide)) w3 c, Lifts.lifts _⟩, ⟨unaltered_of s3 (k3.mono (by decide)) w3 d, Lifts.lifts _⟩,
    ⟨unaltered_of s5 (k5.mono (by decide)) w5 e, Lifts.lifts _⟩, ⟨unaltered_of s5 (k5.mono (by decide)) w5 f, Lifts.lifts _⟩,
    unaltered_of st (kt.mono (by decide)) wt g, Lifts.lifts _⟩
theorem wide_of {ψ : PMF ℤ} (near : WideModuli fun S _ root last => Secrecy.ReachedWith S ψ root last) :
    WideModuli fun S _ root last => S.UnalteredWith ψ root last := by
  obtain ⟨k1, k3, k5, kt⟩ := keyBounds
  obtain ⟨w1, w3, w5, wt⟩ := wilds
  obtain ⟨s1, s3, s5, st⟩ := allSized
  obtain ⟨a, b, c, d, e, f, g⟩ := near
  exact ⟨unalteredWith_of s1 (k1.mono (by decide)) w1 a, unalteredWith_of s1 (k1.mono (by decide)) w1 b,
    unalteredWith_of s3 (k3.mono (by decide)) w3 c, unalteredWith_of s3 (k3.mono (by decide)) w3 d,
    unalteredWith_of s5 (k5.mono (by decide)) w5 e, unalteredWith_of s5 (k5.mono (by decide)) w5 f,
    unalteredWith_of st (kt.mono (by decide)) wt g⟩
end Vrf.Lattice.Altered
