import Games.Layer.Monad
/-! Indistinguishability of a key encapsulation mechanism under chosen ciphertexts. `Games/VCVio/Kem.lean` ties it to VCVio. -/
open Sylvanite
namespace Games
variable {Q K PK SK C St σ : Type} {R : Q → Type}

structure Kem (Q : Type) (R : Q → Type) (K PK SK C : Type) where
  keygen : Comp Q R (PK × SK)
  encaps : PK → Comp Q R (C × K)
  decaps : SK → C → Comp Q R (Option K)

variable [DecidableEq C] [Fintype K] [Nonempty K] (X : Kem Q R K PK SK C)

/-- Passes queries on and opens each ciphertext but `barred`. -/
def Kem.opener (sk : SK) (barred : Option C) : ∀ q : Q ⊕ C, Comp Q R (SumR R (fun _ => Option K) q)
  | .inl q => .query q .pure
  | .inr c => if some c = barred then .pure none else X.decaps sk c

/-- The game in two phases, with a hidden bit to guess. -/
noncomputable def Kem.cca (pre : PK → Comp (Q ⊕ C) (SumR R fun _ => Option K) St)
    (post : St → C → K → Comp (Q ⊕ C) (SumR R fun _ => Option K) Bool) : Comp Q R Bool :=
  X.keygen.bind fun k => ((pre k.1).subst (X.opener k.2 none)).bind fun st => .sample (PMF.uniformOfFintype Bool) fun b =>
    (X.encaps k.1).bind fun c => .sample (PMF.uniformOfFintype K) fun u =>
      ((post st c.1 (if b then c.2 else u)).subst (X.opener k.2 (some c.1))).bind fun b' => .pure (b == b')

/-- One phase, with the real key or a uniform one. -/
noncomputable def Kem.world (D : PK → C → K → Comp (Q ⊕ C) (SumR R fun _ => Option K) Bool) (real : Bool) : Comp Q R Bool :=
  X.keygen.bind fun k => (X.encaps k.1).bind fun c => .sample (PMF.uniformOfFintype K) fun u =>
    (D k.1 c.1 (if real then c.2 else u)).subst (X.opener k.2 (some c.1))

/-- With an empty first phase, the bias of the guess is the distance between the two worlds. -/
theorem Kem.cca_bias (D) (h : ∀ q, σ → PMF (R q × σ)) (s : σ) : let out (c : Comp Q R Bool) := (c.run h s).map Prod.fst
    |(out (X.cca .pure D) true).toReal - (out (X.cca .pure D) false).toReal| = (adv (out (X.world D true)) (out (X.world D false))).toReal := by
  intro out
  have e : out (X.cca .pure D) = (PMF.uniformOfFintype Bool).bind fun b => (out (X.world D b)).map (b == ·) := by
    simp only [out, Kem.cca, Kem.world, Comp.subst, Comp.bind, run_bind, Comp.run, PMF.map_bind, PMF.pure_map, PMF.map_comp]
    rw [PMF.bind_comm]; rfl
  have one (p : PMF Bool) : (p false).toReal = 1 - (p true).toReal := by
    have := congrArg ENNReal.toReal p.tsum_coe
    rw [tsum_fintype, Fintype.sum_bool, ENNReal.toReal_add (p.apply_ne_top _) (p.apply_ne_top _)] at this
    simp at this; linarith
  rw [one, e, adv_toReal, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
    ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)) (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))]
  simp [PMF.map_apply, one]
  congr 1; ring

end Games
