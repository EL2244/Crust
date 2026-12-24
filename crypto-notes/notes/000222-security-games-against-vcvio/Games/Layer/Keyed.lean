import Games.Layer
/-! Standard assumptions and ideal objects; `Games/VCVio/Keyed.lean` ties those that VCVio has. -/
open Sylvanite
namespace Games
variable {K D A X W α : Type}

/-- `B` asks the function `F k` for a key `k` that it does not see. -/
noncomputable def prfReal (key : PMF K) (F : K → D → A) (B : Comp D (fun _ => A) α) : PMF α := key.bind fun k => B.eval (F k)

/-- `B` asks a random function. -/
noncomputable def prfIdeal [DecidableEq D] [Fintype A] [Nonempty A] (B : Comp D (fun _ => A) α) : PMF α := rom (unif _) B

/-- `B` asks a uniform permutation. -/
noncomputable def prpIdeal [DecidableEq D] [Fintype D] (B : Comp D (fun _ => D) α) : PMF α :=
  (PMF.uniformOfFintype (Equiv.Perm D)).bind fun π => B.eval π

/-- The ideal cipher: a uniform family of permutations. -/
noncomputable def idealCipher (K D : Type) [DecidableEq K] [Fintype K] [DecidableEq D] [Fintype D] : PMF (K → Equiv.Perm D) :=
  PMF.uniformOfFintype _

/-- `I` finds a witness for a generated instance. -/
noncomputable def hardRelation (gen : PMF (X × W)) (r : X → W → Bool) (I : X → PMF W) : PMF Bool :=
  gen.bind fun p => (I p.1).map (r p.1)

/-- `B` finds a collision of `f`. -/
noncomputable def collision [DecidableEq X] [DecidableEq A] (f : X → A) (B : PMF (X × X)) : PMF Bool :=
  B.map fun p => decide (p.1 ≠ p.2 ∧ f p.1 = f p.2)

end Games
