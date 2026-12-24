import Shared.Probability.Entropy.Conditional

/-!
# The entropy of a two-step experiment

Draw `a` from `ρ`, and then `b` from `f a`. The law of `b` is the mixture `ρ.bind f`, and the law of the pair is
`ρ.bind fun a => (f a).map (a, ·)`.
-/

noncomputable section

open Real

namespace Law

variable {α β γ δ ε : Type*} (ρ : Law α) (f : α → Law β)

/-- The chain rule for a two-step experiment. -/
theorem entropy_bind_pair : (ρ.bind fun a => (f a).map (a, ·)).entropy = ρ.entropy + ρ.ex fun a => (f a).entropy := by
  have joint (a : α) (b : β) : (ρ.bind fun a => (f a).map (a, ·)).mass (a, b) = ρ.mass a * (f a).mass b := by
    classical
    rw [mass_bind, ρ.mass_def, ρ.pr_eq, ← ex_mul_const]
    exact ρ.ex_congr fun c => by by_cases h : c = a <;> simp [mass, h]
  rw [entropy, entropy, ex_bind, ← ex_add]
  refine ρ.ex_congr_support fun a ha => ?_
  rw [ex_map, entropy, ← (f a).ex_const (-logb 2 (ρ.mass a)), ← ex_add]
  exact ex_congr_support _ fun b hb => by rw [joint, logb_mul (mass_pos ha).ne' (mass_pos hb).ne', neg_add]

/-- Conditioning on the first step is averaging over it. -/
theorem condEntropy_bind_fst (X : α × β → γ) :
    (ρ.bind fun a => (f a).map (a, ·)).condEntropy X Prod.fst = ρ.ex fun a => ((f a).map fun b => X (a, b)).entropy := by
  have first : (ρ.bind fun a => (f a).map (a, ·)).map Prod.fst = ρ := by simp
  rw [condEntropy, entropy_pair_comm, first]
  exact sub_eq_of_eq_add' (ρ.entropy_bind_pair fun a => (f a).map fun b => X (a, b))
theorem condEntropy_bind_pair_fst (X : α × β → γ) (Y : α × β → δ) :
    ((ρ.bind fun a => (f a).map (a, ·)).condEntropy X fun w => (Y w, w.1)) =
      ρ.ex fun a => (f a).condEntropy (fun b => X (a, b)) fun b => Y (a, b) := by
  rw [eq_sub_of_add_eq' (condEntropy_pair' _ X Y Prod.fst).symm, condEntropy_bind_fst, condEntropy_bind_fst, ← ex_sub]
  rfl
theorem condMutualInfo_bind_fst (X : α × β → γ) (Y : α × β → δ) :
    (ρ.bind fun a => (f a).map (a, ·)).condMutualInfo X Y Prod.fst =
      ρ.ex fun a => (f a).mutualInfo (fun b => X (a, b)) fun b => Y (a, b) := by
  rw [condMutualInfo, condEntropy_bind_fst, condEntropy_bind_pair_fst, ← ex_sub]
  rfl
theorem condMutualInfo_bind_pair_fst (X : α × β → γ) (Y : α × β → δ) (Z : α × β → ε) :
    ((ρ.bind fun a => (f a).map (a, ·)).condMutualInfo X Y fun w => (Z w, w.1)) =
      ρ.ex fun a => (f a).condMutualInfo (fun b => X (a, b)) (fun b => Y (a, b)) fun b => Z (a, b) := by
  simp only [condMutualInfo_eq, ex_sub, ex_add, condEntropy_bind_pair_fst]
/-- The information that the output of a channel has about its input. -/
theorem mutualInfo_bind_pair : (ρ.bind fun a => (f a).map (a, ·)).mutualInfo Prod.fst Prod.snd =
    (ρ.bind f).entropy - ρ.ex fun a => (f a).entropy := by
  rw [mutualInfo_comm, mutualInfo, condEntropy_bind_fst]
  rfl

/-- Entropy is concave. -/
theorem ex_entropy_le_entropy_bind : (ρ.ex fun a => (f a).entropy) ≤ (ρ.bind f).entropy :=
  sub_nonneg.1 (ρ.mutualInfo_bind_pair f ▸ mutualInfo_nonneg _ _ _)
theorem entropy_bind_le : (ρ.bind f).entropy ≤ ρ.entropy + ρ.ex fun a => (f a).entropy :=
  ρ.entropy_bind_pair f ▸ (ρ.bind fun a => (f a).map (a, ·)).entropy_map_le Prod.snd
/-- Conditional entropy is concave. -/
theorem ex_condEntropy_le_condEntropy_bind (X : β → γ) (Y : β → δ) :
    (ρ.ex fun a => (f a).condEntropy X Y) ≤ (ρ.bind f).condEntropy X Y :=
  (ρ.condEntropy_bind_pair_fst f (fun w => X w.2) fun w => Y w.2).ge.trans (condEntropy_given_pair_le_fst _ _ _ _)
theorem condEntropy_bind_le (X : β → γ) (Y : β → δ) :
    (ρ.bind f).condEntropy X Y ≤ ρ.entropy + ρ.ex fun a => (f a).condEntropy X Y := by
  simp only [condEntropy, bind_map, ex_sub]
  linarith [ρ.entropy_bind_le fun a => (f a).map fun b => (X b, Y b), ρ.ex_entropy_le_entropy_bind fun a => (f a).map Y]

/-- Sending `Y` through a channel `K` does not lower the entropy of `X` given it. -/
theorem condEntropy_le_channel (X : α → γ) (Y : α → δ) (K : δ → Law β) :
    ρ.condEntropy X Y ≤ (ρ.bind fun a => (K (Y a)).map (X a, ·)).condEntropy Prod.fst Prod.snd := by
  refine le_trans (le_of_eq ?_) ((ρ.bind fun a => (K (Y a)).map (a, ·)).condEntropy_given_pair_le_snd
    (fun w => X w.1) (fun w => Y w.1) Prod.snd)
  rw [condEntropy, condEntropy, ← entropy_pair_assoc]
  exact (add_sub_add_right_eq_sub _ _ (ρ.ex fun a => (K (Y a)).entropy)).symm.trans (congrArg₂ (· - ·)
    ((ρ.map fun a => (X a, Y a)).entropy_bind_pair fun w => K w.2) ((ρ.map Y).entropy_bind_pair K)).symm
/-- The data processing inequality for a channel. -/
theorem mutualInfo_channel_le (X : α → γ) (Y : α → δ) (K : δ → Law β) :
    (ρ.bind fun a => (K (Y a)).map (X a, ·)).mutualInfo Prod.fst Prod.snd ≤ ρ.mutualInfo X Y := by
  have first : (ρ.bind fun a => (K (Y a)).map (X a, ·)).map Prod.fst = ρ.map X := ext' fun φ => by simp
  rw [mutualInfo, first]
  exact sub_le_sub_left (ρ.condEntropy_le_channel X Y K) _

/-- The same facts for two independent samples. -/
theorem condEntropy_prod_fst (ν : Law β) (X : α × β → γ) :
    (ρ.prod ν).condEntropy X Prod.fst = ρ.ex fun a => (ν.map fun b => X (a, b)).entropy :=
  ρ.condEntropy_bind_fst (fun _ => ν) X
theorem condEntropy_prod_pair_fst (ν : Law β) (X : α × β → γ) (Y : α × β → δ) :
    ((ρ.prod ν).condEntropy X fun w => (Y w, w.1)) = ρ.ex fun a => ν.condEntropy (fun b => X (a, b)) fun b => Y (a, b) :=
  ρ.condEntropy_bind_pair_fst (fun _ => ν) X Y

end Law
