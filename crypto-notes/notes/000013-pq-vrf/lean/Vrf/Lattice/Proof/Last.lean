import Vrf.Lattice.Proof.Gaps.Sets
import Vrf.Lattice.Proof.Secrecy.Main
import Vrf.Lattice.Proof.Altered.Main
import Vrf.Lattice.Proof.Many.Main
/-! # Theorems 4 and 5 from Theorem 3, and several keys from one -/
namespace Vrf.Lattice
theorem rates (h : Theorem3) : Secrecy.Rates :=
  have ⟨a, b, c, d⟩ := h.2.1.2.2
  ⟨Rate.mono a (by norm_num), Rate.mono b (by norm_num), Rate.mono c (by norm_num), Rate.mono d (by norm_num)⟩
theorem reached (h : Theorem3) : Moduli fun S _ root last => Secrecy.Reached S root last := Secrecy.reached_of (rates h)
theorem wideNoise_of (h : Theorem3) : WideNoise := by
  have r := Secrecy.wide_of (rates h)
  obtain ⟨a', b', c', d', e', f', g'⟩ := Altered.wide_of r
  obtain ⟨a, b, c, d, e, f, g⟩ := r
  have one {S : Claims.Step6} [NeZero S.P.q] {ψ root last} (r : Secrecy.ReachedWith S ψ root last) (u : S.UnalteredWith ψ root last) :=
    And.intro r.secrecy (And.intro (r.pseudorandom (Lifts.testLifts _)) (And.intro u (And.intro (Lifts.lifts S) (Lifts.testLifts S.P))))
  exact ⟨one a a', one b b', one c c', one d d', one e e', one f f', one g g'⟩
theorem manyKeys_of (h : Theorem4) (h' : Theorem5) : ManyKeys := by
  obtain ⟨a, b, c, d, e, f, g⟩ := h
  obtain ⟨a', b', c', d', e', f', g'⟩ := h'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine ⟨Many.manyPseudorandom _ ?_, Many.manyUnaltered _ ?_, Many.manyLifts _⟩
  exacts [a.2.1, a'.1, b.2.1, b'.1, c.2.1, c'.1, d.2.1, d'.1, e.2.1, e'.1, f.2.1, f'.1, g.2.1, g'.1]
end Vrf.Lattice
