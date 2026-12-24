import OneHardCode.Rules.Pseudorandom

/-!
# Opening some of many errors

The proof uses one matrix with many errors. It reveals some of the errors, and needs the syndromes of the others to look uniform.
This holds if the errors can be sampled from public information. Once it is known, the sampler is never mentioned again.
-/

noncomputable section
namespace OneHardCode
open Complexity Fintype

variable {C P X E V Y : Type} [AddCommGroup P] [AddCommGroup X] [AddCommGroup E] [AddCommGroup V] [Finite V] [Fintype Y]
  {ε : ℝ} {n : ℕ}

/-- What the attacker sees of a matrix with a list of errors: the matrix, the opened errors with their syndromes, and `U` in place
of the other syndromes. -/
def opening (syndrome : X → E → V) (opened : Y → Bool) (p : X × (Y → E)) (U : Y → V) : X × (Y → E) × (Y → V) :=
  (p.1, fun y => if opened y then p.2 y else 0, fun y => if opened y then syndrome p.1 (p.2 y) else U y)

/-- Whichever errors are opened, the syndromes of the others look uniform. -/
def SurvivesOpening (ε : ℝ) (μ : Law (X × (Y → E))) (syndrome : X → E → V) : Prop :=
  ∀ opened, (μ.map fun p => opening syndrome opened p fun y => syndrome p.1 (p.2 y)) ∼[ε]
    μ.bind fun p => law (opening syndrome opened p)

theorem SurvivesOpening.mono {ε' : ℝ} {μ : Law (X × (Y → E))} {syndrome : X → E → V} (h : SurvivesOpening ε μ syndrome)
    (le : ε ≤ ε') : SurvivesOpening ε' μ syndrome := fun opened => (h opened).mono le

namespace Pseudorandom
variable {ζ : Law P} {ω : Law C} {value : P → C → V}

/-- Many samples with a common public part are jointly pseudorandom, if a circuit computes them from that part and their coins. -/
theorem iid_of_ands (h : Pseudorandom ε (ζ.prod ω) (fun p => p.1) fun p => value p.1 p.2) (Y : Type) [Fintype Y]
    (cheap : ∀ c, Ands (fun σ => value σ c) n) :
    Pseudorandom (card Y * (((card Y * n : ℕ) + 1) * ε)) (ζ.prod (ω.iid Y)) (fun p => p.1) fun p y => value p.1 (p.2 y) := by
  classical
  refine chain (fun _ => 0) fun i => ?_
  rw [Law.iid, ← Law.pi_resample_one _ i]
  refine bind_right _ fun c _ => ?_
  have others := (Ands.pi (f := fun (x : P × V) y => value x.1 (c y)) fun y => (cheap (c y)).pre fun x : P × V => x.1).share
    (.affine fun x : (P × V) × (Y → V) => ((x.1.1, fun y => if y ≠ i then x.2 y else 0), x.1.2))
  have step : Pseudorandom _ (ζ.prod ω) (fun p => (p.1, fun y => if y ≠ i then value p.1 (c y) else 0)) fun p => value p.1 p.2 :=
    h.near.map_ands (others.mono (zero_add _).le)
  refine step.of_eq (ζ.bind_congr fun σ => ω.map_congr fun c' => ?_)
  simp +contextual

/-- Such samples stay pseudorandom when the coins of some of them are used to make opened errors. -/
theorem opening (many : Pseudorandom ε (ζ.prod (ω.iid Y)) (fun p => p.1) fun p y => value p.1 (p.2 y))
    (syndrome : X → E → V) (opened : Y → Bool) (matrix : P → X) (error : P → Y → C → E)
    (cheap : ∀ c : Y → C, Ands (fun σ => (matrix σ, fun y => (error σ y (c y), syndrome (matrix σ) (error σ y (c y))))) n) :
    ((ζ.prod (ω.iid Y)).map fun p =>
        opening syndrome opened (matrix p.1, fun y => error p.1 y (p.2 y)) fun y => value p.1 (p.2 y)) ∼[(n + 1) * ε]
      (ζ.prod (ω.iid Y)).bind fun p => law (opening syndrome opened (matrix p.1, fun y => error p.1 y (p.2 y))) := by
  have circuit (c : Y → C) := (((cheap c).pre fun x : P × (Y → V) => x.1).share
    (.affine fun x : (P × (Y → V)) × X × (Y → E × V) => (x.2.1, fun y => if opened y then (x.2.2 y).1 else 0,
      fun y => if opened y then (x.2.2 y).2 else x.1.2 y))).mono (zero_add n).le
  -- The reduction draws the coins of the opened errors itself.
  refine (Near.bind (ω.iid Y) fun c _ => Near.map_ands many (circuit c)).congr ?_ (by reorder)
  conv_rhs => rw [Law.iid, ← Law.pi_resample (fun _ => ω) fun y => ¬opened y]
  reorder using simp +contextual [OneHardCode.opening]

end Pseudorandom
end OneHardCode
