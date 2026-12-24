import Vrf.Hash.SelfSalt.Proof.Single
import Vrf.Hash.SelfSalt.Witness.Pins
/-! # Bias on late inputs below the cost of a fork: the theorems -/
namespace Vrf.Hash.SelfSalt
open Classical Common Quantum.Textbook Vrf.Core Vrf.Hash.Bias
theorem Main.unbiasedOne : UnbiasedOne := SelfSalt.unbiasedOne
theorem Main.feed : Feed := by
  intro m L D _ i t d T want
  have one ε : AllowedOne L want ε ↔ mass (unif Node) T ≤ ε := by
    refine ⟨fun h => ?_, fun h k β C hC => le_trans ?_ h⟩
    · refine le_trans ?_ (h (fun _ => ⟨0, 0, 0⟩) 0 (fun _ => {List.replicate (t + 1) 0}) fun _ _ => by
        rintro x ⟨_, rfl, a⟩ y ⟨_, rfl, b⟩; exact Option.some.inj (a.symm.trans b))
      refine (pr_coord (i, t, (0 : Str 17), d) (· ∈ T)).ge.trans (pr_mono _ fun R hR => ⟨[(i, t, 0, d)], ?_, _, hR, .head _⟩)
      rintro _ (_ | ⟨_, ⟨⟩⟩)
      exact ⟨_, rfl, by simp⟩
    · let a : Str 17 := if h : (values (C i) t).Nonempty then h.choose else 0
      refine (pr_mono _ (E' := fun R : Fin m × Fin L × Str 17 × D → Node => R (i, t, a, d) ∈ T) ?_).trans
        (pr_coord (i, t, a, d) (· ∈ T)).le
      rintro R ⟨l, v, y, hy, b⟩
      obtain ⟨⟨i', t', x, d'⟩, hc, e⟩ := List.mem_map.1 b
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      have ne : (values (C i') t').Nonempty := ⟨x, v _ hc⟩
      have : a = x := hC _ _ (by simp only [a, dif_pos ne]; exact ne.choose_spec) (v _ hc)
      exact this ▸ hy
  refine ⟨one, fun X Msg e s inp A hm hL hs n a b => ?_⟩
  refine (SelfSalt.unbiasedOne 17 X Msg D e m L s _ _ inp want _ A hL n ((one _).2 le_rfl) a b).trans ?_
  have hm : (m : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hm
  have hs : (s : ℝ) + 1 ≤ 2 ^ 60 := by exact_mod_cast hs
  have : (m : ℝ) * (((2 ^ 60 : ℕ) : ℝ) + s + 1) / 256 ^ 17 ≤ 2 ^ 20 * (((2 ^ 60 : ℕ) : ℝ) + 2 ^ 60) / 256 ^ 17 := by
    rw [add_assoc]; gcongr
  rw [add_assoc, add_assoc]
  exact add_le_add_right ((add_le_add_right (add_le_add_right this _) _).trans (by norm_num)) _
end Vrf.Hash.SelfSalt
