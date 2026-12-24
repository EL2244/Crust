import WalkingOut.Oracle.Eve.Coupling.Calm
import WalkingOut.Oracle.Eve.Coupling.TwoTapes

/-!
# Coupling the ideal experiment with a random oracle (Section 10.5, step 3)

The paper draws the oracle first and reads the parties' tapes off it. We go the other way: run the ideal experiment,
and merge the two tapes with a third one. If the experiment is calm, the result is as good as a uniform configuration.
So an event of the ideal experiment is hardly more likely than what it implies about a real session.
-/

noncomputable section
namespace WalkingOut.Oracle.Ideal
open Finset Forest
variable {W : Forest} {Cn M : Type} {n N B : ℕ} {σ : ℝ}

/-- An event that maps one-to-one into another is no more likely than the other. -/
theorem pr_le_of_injOn {Ω : Type} [Finite Ω] [Nonempty Ω] {E F : Ω → Prop} (f : Ω → Ω) (maps : ∀ ω, E ω → F (f ω))
    (injective : Set.InjOn f {ω | E ω}) : (unif Ω).pr E ≤ (unif Ω).pr F := by
  rw [pr_unif', pr_unif']
  gcongr
  exact Set.ncard_le_ncard_of_injOn (t := {ω | F ω}) f maps injective

/-- Exchange the values that each party has read with those of the third tape, which then holds the merged values. -/
def exchange (D : Bool → Notes W) (p : (Bool → Cn × W.Config) × W.Config) : (Bool → Cn × W.Config) × W.Config :=
  (fun S => ((p.1 S).1, mix (Reads (D S)) p.2 (p.1 S).2), merge (fun S => (p.1 S).2) D p.2)

/-- If the parties have read different places, a second exchange undoes the first. -/
theorem TapesApart.exchange_exchange {b : Table W} {y : Bool → W.Config} {D : Bool → Notes W} (apart : TapesApart b y D)
    (p : (Bool → Cn × W.Config) × W.Config) : exchange D (exchange D p) = p := by
  refine Prod.ext (funext fun S => Prod.ext rfl (funext fun j => ?_)) (funext fun j => ?_)
  · by_cases read : Reads (D S) j
    · simp [exchange, mix_pos read, apart.merge_of_reads read]
    · simp [exchange, mix_neg read]
  · by_cases! read : ∃ S, Reads (D S) j
    · obtain ⟨S, read⟩ := read
      simp [exchange, mix_pos read, apart.merge_of_reads read]
    · simp [exchange, merge_of_unread read]

namespace Attack
variable [Finite Cn] [Nonempty Cn] (T : Attack W Cn M)

/-- **The merged values are as good as uniform.** The exchange is one-to-one on calm experiments: if both parties had
the merged values on their tapes, they would make the same notes, so we can tell which places to exchange back. -/
theorem merged_is_uniform (E : W.Config → (Bool → Cn) → Prop) :
    ((unif _).pr fun ((ω, z) : (Bool → Cn × W.Config) × W.Config) =>
      T.Calm ω ∧ E (merge (fun S => (ω S).2) (T.finalNotes ω) z) fun S => (ω S).1) ≤
    (unif (W.Config × (Bool → Cn))).pr fun p => E p.1 p.2 := by
  let regroup : (Bool → Cn × W.Config) × W.Config ≃ (W.Config × (Bool → Cn)) × (Bool → W.Config) :=
    { toFun := fun (ω, z) => ((z, fun S => (ω S).1), fun S => (ω S).2)
      invFun := fun ((z, coins), tapes) => (fun S => (coins S, tapes S), z) }
  refine le_of_le_of_eq (pr_le_of_injOn (fun p => exchange (T.finalNotes p.1) p) (fun _ => And.right) ?_)
    (pr_unif_comp (law_fst_of_bijective regroup.bijective) fun p => E p.1 p.2)
  refine Set.LeftInvOn.injOn (f₁' := fun p => exchange (T.finalNotes fun S => ((p.1 S).1, p.2)) p) ?_
  rintro ⟨ω, z⟩ ⟨calm, -⟩
  have same_notes : (T.finalNotes fun S => ((ω S).1, merge (fun S => (ω S).2) (T.finalNotes ω) z)) = T.finalNotes ω :=
    funext (T.finalNotes_congr fun _ _ read => calm.apart.merge_of_reads read _)
  exact (congrArg (exchange · (exchange (T.finalNotes ω) (ω, z))) same_notes).trans (calm.apart.exchange_exchange _)

/-- **From the ideal experiment to a real session.** Suppose that in a calm experiment the event `I` implies `E`, for
the parties' coins and any configuration that merges their entries. Then `E` is almost as likely for a random oracle as
`I` is in the ideal experiment. -/
theorem pr_ideal_le_real (sparse : W.Sparse B σ) (few : T.AtMost n) (total : T.totalQueries n ≤ N) (γ : ℕ)
    {I : (Bool → Cn × W.Config) → Prop} (E : W.Config → (Bool → Cn) → Prop)
    (implies : ∀ ω x R, T.Calm ω → (∀ j : W.Cell × Bool, Fixed T.U j.1 → x j = T.x₀ j) → T.MergesInto x R γ ω → I ω →
      E x fun S => (ω S).1) :
    (unif _).pr I ≤ ((unif (W.Config × (Bool → Cn))).pr fun p => E (patch T.U T.x₀ p.1) p.2) +
      ((unif _).pr fun ω => ¬T.Calm ω) + ((4 * N + 2 * #T.U) * σ + 2 * N / 2 ^ γ) := by
  let Ω := (Bool → Cn × W.Config) × W.Config
  let oracle (p : Ω) := merged T.start.table (fun S => (p.1 S).2) (T.finalNotes p.1) p.2
  let Unmerged (p : Ω) := T.Calm p.1 ∧ ¬T.MergesInto (oracle p) (Truncated (T.finalNotes p.1)) γ p.1
  have unmerged : (unif Ω).pr Unmerged ≤ (4 * N + 2 * #T.U) * σ + 2 * N / 2 ^ γ := by
    refine (pr_unif_prod _).trans_le (Law.ex_le_const _ fun ω => ?_)
    by_cases calm : T.Calm ω
    · exact (Law.pr_mono _ fun _ => And.right).trans <|
        calm.apart.merging_succeeds sparse (fun S => (T.card_seen_le few ω S).trans (by omega)) γ
    · have := sparse.nonneg
      exact (Law.pr_eq_zero _ fun _ bad => calm bad.1).trans_le (by positivity)
  have three_cases (p : Ω) (event : I p.1) :
      ((T.Calm p.1 ∧ E (oracle p) fun S => (p.1 S).1) ∨ ¬T.Calm p.1) ∨ Unmerged p := by
    have := fun calm => implies p.1 (oracle p) (Truncated (T.finalNotes p.1)) calm fun j fixed => patch_fix fixed j.2
    tauto
  rw [← pr_unif_fst (Ξ := W.Config) I, ← pr_unif_fst (Ξ := W.Config) fun ω => ¬T.Calm ω]
  exact (Law.pr_le_add _ three_cases).trans (add_le_add ((Law.pr_or_le ..).trans
    (add_le_add (T.merged_is_uniform fun z => E (patch T.U T.x₀ z)) le_rfl)) unmerged)

end Attack
end WalkingOut.Oracle.Ideal
