import Vrf.Transparency.Quantum.Proof.Histories
import Vrf.Transparency.Quantum.Witness.Audit
import Vrf.Transparency.Witness.Sums
/-! # Witnesses, controls and pins for Theorem 3 without extraction -/
noncomputable section
namespace Vrf.Transparency.Post.Small
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Toy Anchored Anchored.Small
theorem single (x) : ¬ Double (gives c) x := fun ⟨_, _, n, a, b⟩ => n (F8.E_key _ _ _ (a.trans b.symm))
instance {H : Hash F8 Bool F8 F8 Unit} (x) : Decidable (Clash H x) := by unfold Clash; infer_instance
/-- Pin: the points that must bind a key are the two public keys and the seals of the six entries that the clients rebuild, and
each of these entries is compared with twelve. -/
theorem bound_pin : bound c H₀ before = [(0, 1), (0, 3), (2, 3), (7, 3), (2, 3), (7, 3), (0, 1), (3, 1)] ∧
    (clashes c H₀ before).length = 6 * 12 := by decide +kernel
/-- Witness: the honest directory with a rotation passes, and names no point with two keys, no collision and no bad challenge. -/
theorem honest_history : (∃ w : Proved c Bool, w.shown = before.proofs.map (·.1) ∧ before.Passes c H₀ w.shown fun _ => (γ₀, ())) ∧
    Setting F8 F8 ∧ (¬ ∃ x ∈ bound c H₀ before, Double (gives c) x) ∧ (¬ ∃ x ∈ clashes c H₀ before, Clash H₀ x) ∧
    (∀ i γ, ¬ Cancels c H₀ (before.closing i) γ) ∧ before.Agrees c H₀ :=
  let ⟨⟨w, e, p, _⟩, b, _, a, _⟩ := Anchored.Small.honest
  ⟨⟨w, e, (lax_nothing ..).1 p⟩, Anchored.Small.setting, fun ⟨x, _, d⟩ => single x d, by decide +kernel, b, a⟩
/-- Control: the term for sums is needed. Under one challenge a fork passes with true statements, single keys and no collision. -/
theorem sums_needed : (∃ w : Proved c Bool, w.shown = late.proofs.map (·.1) ∧ late.Passes c H₀ w.shown fun _ => (γ₀, ())) ∧
    (¬ ∃ x ∈ bound c H₀ late, Double (gives c) x) ∧ (¬ ∃ x ∈ clashes c H₀ late, Clash H₀ x) ∧ ¬ late.Agrees c H₀ :=
  let ⟨⟨w, e, p, _⟩, a⟩ := late_links
  ⟨⟨w, e, (lax_nothing ..).1 p⟩, fun ⟨x, _, d⟩ => single x d, by decide +kernel, a⟩
/-- Control: with a digest that forgets the commitment the game is won, and only the collider wins with it. The term for sums is 3/4. -/
theorem clash_needed (E d₀) : let B : World (Others (fun _ : Empty => Unit) Bool F8 F8 Unit Unit) (fun _ : Empty => Unit) _ := pure twoFaced
    forks c H₂ (sent _) E B 2 = 1 ∧ (sent c.rel).sound E (liar c.rel d₀ (·.proofs) B) = 0 ∧ doubles (gives c) E (bound c H₂ <$> B) = 0 ∧
    E.Pr ((·.isSome) <$> collider (clashes c H₂) (Clash H₂) B) = 1 ∧ c.Sums 2 (3 / 4) ∧ work 0 0 (0 + 0 + 1) * (3 / 4) = 3 / 4 := by
  refine ⟨game_won E, sent_sound _ _, pr_zero E fun ⟨x, _, d⟩ => single x d, ?_, ?_, by simp [work]⟩; swap
  · have := sums_inv F8.E id 2
    rwa [show Fintype.card F8 = 8 by decide +kernel, show (3 * (2 : ℕ) / (8 : ℕ) : ℝ) = 3 / 4 by norm_num] at this
  rw [pr_collider]; exact pr_one E (show ∃ x ∈ clashes c H₂ twoFaced, Clash H₂ x by decide +kernel)
/-- The key 4 agrees with the key 7 of the entry at label 3 on all points but the one that gives its pointer and one more. -/
def c' : Cipher F8 F8 F8 := { c with E := fun k => if k = 4 then (Equiv.swap 4 5).trans (F8.E 7) else F8.E k }
instance (s w) : Decidable (c'.rel (S := Bool) s w) := by
  cases s <;> unfold Cipher.rel Cipher.opens <;> simp only [Cipher.anchorOk, Cipher.carryOk] <;> infer_instance
instance (x) : Decidable (Double (gives c') x) := by unfold Double gives; infer_instance
def reopened : Fk 0 := ⟨![old], 1, [anchorsOf H₀ old], 1, 0, 0, 1, 1, .present 3 0 [⟨4, .registered, 1, 0⟩] [], before.a, false⟩
/-- Control: with a second key for the seal of an entry a client misses an update. The public key has one key, and nothing collides. -/
theorem seal_needed (E) : forks (G := Empty) (R := fun _ => Unit) c' H₀ (sent _) E (pure reopened) 6 = 1 ∧
    ¬ Double (gives c') (0, 1) ∧ (¬ ∃ x ∈ clashes c' H₀ reopened, Clash H₀ x) ∧ (2, 3) ∈ bound c' H₀ reopened ∧ Double (gives c') (2, 3) := by
  have a := audited (H := H₀) (z := .nothing) (g := old) (stop := 2) (shown := [(anchorsOf H₀ old).1]) (.head _) (by decide +kernel)
  refine ⟨wins_one E ⟨by decide +kernel, by unfold Fork.Small; decide +kernel,
    ⟨⟨rfl, ⟨a.1 nofun, a.2, a.3, a.4, a.5⟩, nofun⟩, le_rfl, le_rfl, by decide +kernel, by decide +kernel,
      ⟨by decide +kernel, by decide +kernel, fun z => absurd (congrArg List.length z) (by decide +kernel), _, _, rfl, by decide +kernel, nofun, ?_, ?_, ?_⟩,
      ⟨by decide +kernel, by decide +kernel, fun z => absurd (congrArg List.length z) (by decide +kernel), _, _, rfl, by decide +kernel,
        by decide +kernel, ?_, ?_, ?_⟩⟩, ?_⟩, by decide +kernel⟩
  any_goals rw [if_neg (by decide +kernel)]
  any_goals simp only [at_eq]; decide +kernel
  unfold Fork.Agrees; decide +kernel
end Vrf.Transparency.Post.Small
