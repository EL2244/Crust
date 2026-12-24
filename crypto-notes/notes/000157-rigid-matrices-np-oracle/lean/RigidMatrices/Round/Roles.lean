import RigidMatrices.Round.Batches
import RigidMatrices.Round.Wiring

/-!
# The equations of the old system, as one condition

The equations with one number involve a fixed list of registers. They hold if, for every member of the families, the
matrices in these registers satisfy one fixed condition. That condition can be tested in batches. This is the paper's
initial list of claims.
-/

noncomputable section

set_option synthInstance.maxSize 2000

namespace RigidMatrices.Round

/-- The places at which a family can occur among the equations with one number. -/
inductive Role (φ : Format)
  | sum (i : Fin 3)
  | product (i : Fin 3)
  | member (c : CodeName) (k : Fin φ.length)
  | translate
  | translated
  | known
  | value

variable {K : Type} [Field K] {φ : Format} {ν W V : ℕ} {S : Stage K φ ν}

/-- The register that plays the role in the equations with the number `i`. -/
def Role.register {n j : ℕ} (s : System K φ ν n j W V) (i : Fin W) : Role φ → Fin 3 × Fin W
  | sum k => (0, (s.equations i).sum k)
  | product k => (0, (s.equations i).product k)
  | member c k => (0, (s.equations i).member c k)
  | translate => (0, (s.equations i).translate)
  | translated => (1, i)
  | known => (0, (s.equations i).known)
  | value => (2, i)

variable (S) in
/-- One equation of each kind, between the matrices that play the roles. -/
def Role.Equations (x : Role φ → S.Matrix) : Prop :=
  x (sum 0) + x (sum 1) = x (sum 2) ∧ x (product 0) * x (product 1) = x (product 2) ∧
    (∀ c, S.tables.Member c fun k => x (member c k)) ∧ x translate = x translated ∧ x known = x value

/-- The families in the registers solve the old system exactly if they satisfy that condition throughout. -/
theorem Wired.solves_iff {s : System K φ ν S.n (S.j + S.κ) W V} {H} {X : Fin W → Family K ν S.n (S.j + S.κ)}
    (wired : Wired s H) (holds : ∀ i, (H (0, i)).Holds (X i)) :
    s.Solves S.tables X ↔ ∀ i σ ℓ, Role.Equations S fun r => (H (r.register s i)).value σ ℓ := by
  have unknown (i σ) : (H (0, i)).value σ = fun ℓ => X i (ℓ ++ σ) := holds i σ
  have translated (i σ) := (wired.1 i).1.holds (holds _) σ
  have value (i σ ℓ) : (H (2, i)).value σ ℓ = ((s.equations i).value (ℓ ++ σ)).toMatrix := by
    simp [Register.value, (wired.1 i).2]
  have everywhere {P : BitVec (S.j + S.κ) → Prop} (h : ∀ (σ : BitVec S.κ) (ℓ : BitVec S.j), P (ℓ ++ σ)) (x) : P x := by
    obtain ⟨ℓ, σ, rfl⟩ := exists_append x
    exact h σ ℓ
  simp only [Role.Equations, Role.register, unknown, translated, value]
  refine ⟨fun solves i σ ℓ => ?_, fun h => ⟨fun i => ?_, fun i => funext (everywhere fun σ => ?_)⟩⟩
  · have h := solves.equations i
    exact ⟨congrFun h.sum (ℓ ++ σ), congrFun h.product (ℓ ++ σ), fun c => h.member c _, h.translate _, h.known _⟩
  · choose sum product member translate known using h i
    exact ⟨funext (everywhere sum), funext (everywhere product), fun c => everywhere (member · · c),
      everywhere translate, everywhere known⟩
  · exact congrFun ((holds _ σ).symm.trans (wired.2 i σ))

/-- The registers hold a solution of the old system. -/
def SolvedBy (s : System K φ ν S.n (S.j + S.κ) W V) (H : Fin 3 × Fin W → Register S) : Prop :=
  Wired s H ∧ ∀ i σ ℓ, Role.Equations S fun r => (H (r.register s i)).value σ ℓ

theorem SolvedBy.satisfiable {s : System K φ ν S.n (S.j + S.κ) W V} {H} (h : SolvedBy s H) :
    s.Satisfiable S.tables := by
  choose X holds using fun i => (H (0, i)).exists_holds
  exact ⟨X, (h.1.solves_iff holds).2 h.2⟩

variable [Fintype K]

/-- **The equations of a system can be tested in batches.** -/
theorem batched_equations (claims : FewClaims K) : Batched claims fun _ => Role.Equations := by
  have sum := (Batched.of_reduces claims.sum).comp (Role.sum (φ := claims.φ))
  have product := (Batched.of_reduces claims.product).comp (Role.product (φ := claims.φ))
  have member (c) := (Batched.of_reduces (claims.member c)).comp (Role.member c)
  have members : Batched claims fun _ S (x : Role claims.φ → _) => ∀ c, S.tables.Member c fun k => x (.member c k) :=
    ((member .factor).and ((member .product).and ((member .short).and (member .vanishing)))).congr fun _ _ _ =>
      ⟨fun h => ⟨h _, h _, h _, h _⟩, fun ⟨_, _, _, _⟩ c => by cases c <;> assumption⟩
  exact sum.and <| product.and <| members.and <|
    (Batched.equality.comp ![Role.translate, .translated]).and (Batched.equality.comp ![Role.known, .value])

/-! ## The prover finds such registers -/

variable {Γ : Type} [Context Γ] {S : Stages K φ Γ} {W V : Γ → ℕ}
  {s : ∀ γ, System K φ (logOrder γ) (S γ).n ((S γ).j + (S γ).κ) (W γ) (V γ)} (hS : PolyAccessible S)
include hS

@[checkable] theorem holds_inNP {H : ∀ γ, Register (S γ)} {X : ∀ γ, Family K (logOrder γ) (S γ).n ((S γ).j + (S γ).κ)}
    (hH : PolyAccessible H) (hX : PolyAccessible X) : InNP fun γ => (H γ).Holds (X γ) := by checkable

@[checkable] theorem translates_inNP {c : ∀ γ, BitVec ((S γ).j + (S γ).κ)} {H Z : ∀ γ, Register (S γ)}
    (hc : PolyAccessible c) (hH : PolyAccessible H) (hZ : PolyAccessible Z) :
    InNP fun γ => Translates (c γ) (H γ) (Z γ) := by checkable

variable (hs : PolyAccessible s) (hW : PolyAccessible W) (hV : PolyAccessible V) (few : PolySize W)
  (few_dense : PolySize V)
include hs hW hV few few_dense

@[checkable] theorem wired_inNP {H : ∀ γ, Fin 3 × Fin (W γ) → Register (S γ)} (hH : PolyAccessible H) :
    InNP fun γ => Wired (s γ) (H γ) := by checkable

@[checkable] theorem solves_inNP {X : ∀ γ, Fin (W γ) → Family K (logOrder γ) (S γ).n ((S γ).j + (S γ).κ)}
    (hX : PolyAccessible X) : InNP fun γ => (s γ).Solves (S γ).tables (X γ) := by checkable

@[checkable] theorem solvedBy_inNP {H : ∀ γ, Fin 3 × Fin (W γ) → Register (S γ)} (hH : PolyAccessible H) :
    InNP fun γ => SolvedBy (s γ) (H γ) := by
  dsimp only [SolvedBy, Role.Equations, Role.register]
  checkable

/-- The oracle finds a solution, and the prover decomposes it. -/
theorem attains_solvedBy : Attains S fun γ => (s γ).Satisfiable (S γ).tables → ∃ H, SolvedBy (s γ) H := by
  refine .search (fun γ => (s γ).Solves (S γ).tables) (.mono
    (P := fun x => ∀ i (σ : BitVec (S x.1).κ) (ℓ : BitVec (S x.1).j), Splits (S x.1).κ (x.2 i (ℓ ++ σ)))
    (.loop (.splits_old _)) fun x split solves => ?_)
  obtain ⟨H, wired, holds⟩ := exists_wired (s x.1) solves.boundary split
  exact ⟨H, wired, (wired.solves_iff holds).1 solves⟩

end RigidMatrices.Round
