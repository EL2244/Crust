import ThreeXors.PublicKeys.PathHiding.PolynomialTimeTreePrograms

/-! # Writing states and coins as strings

The states and outputs of a tree program, and the coins and values of an encoding, can be renamed along bijections
(`recode`). This preserves correctness, path hiding and polynomial time. So it is enough to encode programs whose states
are strings (`Encoding.pullback`), and the encodings may be taken to be strings as well. -/

open scoped Classical

noncomputable section

namespace Pke.Path

section One
variable {St Out R E St' Out' R' E' : Type} {d : ℕ}

/-- The program with its states and outputs renamed. -/
def Program.recode (P : Program St Out) (φ : St ≃ St') (ψ : Out ≃ Out') : Program St' Out' :=
  ⟨fun a b => φ (P.next (φ.symm a) b), fun a => ψ (P.out (φ.symm a))⟩

namespace Program
variable {P : Program St Out} (φ : St ≃ St') (ψ : Out ≃ Out')

theorem node_recode (a : St) (p : List F2) : (P.recode φ ψ).node (φ a) p = φ (P.node a p) :=
  List.foldl_hom φ fun a b => by simp only [recode, Equiv.symm_apply_apply]

theorem value_recode (a : St) (z : V d) : (P.recode φ ψ).value (φ a) z = ψ (P.value a z) := by
  rw [value, node_recode]
  simp only [recode, Equiv.symm_apply_apply, value]

/-- Renaming preserves agreement off a path. -/
theorem AgreeOff.recode {a a' : St} {z : V d} (h : P.AgreeOff a a' z) : (P.recode φ ψ).AgreeOff (φ a) (φ a') z :=
  ⟨by rw [value_recode, value_recode, h.1], funext fun i => by
    simp only [leaving, node_recode]
    exact congrArg φ (congrFun h.2 i)⟩

end Program

/-- An encoding of the renamed program, viewed as an encoding of the original program. -/
def Encoding.pullback (B : Encoding St' Out' R E d) (φ : St ≃ St') (ψ : Out ≃ Out') : Encoding St Out R E d :=
  ⟨fun a => B.enc (φ a), fun y z => ψ.symm (B.read y z)⟩

section Pullback
variable [Finite R] [Nonempty R] {B : Encoding St' Out' R E d} {P : Program St Out} {φ : St ≃ St'} {ψ : Out ≃ Out'}

/-- A perfectly correct encoding of the renamed program is perfectly correct for the original one. -/
theorem Encoding.correct_pullback (exact : ∀ x ρ z, B.read (B.enc x ρ) z = (P.recode φ ψ).value x z) :
    (B.pullback φ ψ).Correct P 0 := fun x => by
  simp [Encoding.pullback, exact, Program.value_recode, Law.pr]

/-- A path-hiding encoding of the renamed program is path hiding for the original one. -/
theorem Encoding.Hiding.pullback [Bits E] {s : ℕ} {ε : ℝ} (h : B.Hiding (P.recode φ ψ) s ε) :
    (B.pullback φ ψ).Hiding P s ε :=
  fun _ _ z agree => h _ _ z (agree.recode φ ψ)

end Pullback

/-- The encoding after its coins and values are renamed. -/
def Encoding.recode (B : Encoding St Out R E d) (φ : R ≃ R') (ψ : E ≃ E') : Encoding St Out R' E' d :=
  ⟨fun a ρ => ψ (B.enc a (φ.symm ρ)), fun y => B.read (ψ.symm y)⟩

/-- Renaming the coins, and renaming the values by a projection, preserves path hiding. -/
theorem Encoding.Hiding.recode [Finite R] [Nonempty R] [Finite R'] [Nonempty R'] [Bits E] [Bits E']
    {B : Encoding St Out R E d} {P : Program St Out} {s : ℕ} {ε : ℝ} (h : B.Hiding P s ε) (φ : R ≃ R') {ψ : E ≃ E'}
    (hψ : IsProj ψ) : (B.recode φ ψ).Hiding P s ε := fun a a' z agree => by
  have := (h a a' z agree).map_proj hψ
  rwa [law_map, law_map, ← law_equiv φ.symm, ← law_equiv φ.symm fun ρ => ψ _] at this

end One

open Unif

universe u

theorem Encoding.Computed.recode {α : Type u} {e : α → Unif.Tree} {St Out R E R' E' : α → Type} {d : α → ℕ}
    [∀ a, Coded (St a)] [∀ a, Coded (Out a)] [∀ a, Coded (R a)] [∀ a, Coded (E a)] [∀ a, Coded (R' a)]
    [∀ a, Coded (E' a)] [∀ a, Bits (R a)] [∀ a, Bits (E a)] [∀ a, Bits (R' a)] [∀ a, Bits (E' a)]
    {B : ∀ a, Encoding (St a) (Out a) (R a) (E a) (d a)} (h : Encoding.Computed e B) {φ : ∀ a, R a ≃ R' a}
    {ψ : ∀ a, E a ≃ E' a} (hφ : URenaming e φ) (hψ : URenaming e ψ) :
    Encoding.Computed e fun a => (B a).recode (φ a) (ψ a) :=
  ⟨hψ.ptime (h.enc.substAlong (f := fun a (p : _ × _) => (B a).enc p.1 p.2) _ ptree_ext
      (PTime.var.fst.pair (hφ.symm.ptime PTime.var.snd))),
    h.read.substAlong (f := fun a (p : _ × _) => (B a).read p.1 p.2) _ ptree_ext
      ((hψ.symm.ptime PTime.var.fst).pair PTime.var.snd)⟩

section States
variable {α : Type u} {e : α → Unif.Tree} {St Out St' Out' R E : α → Type} {d : α → ℕ} [∀ a, Coded (St a)]
  [∀ a, Coded (Out a)] [∀ a, Coded (St' a)] [∀ a, Coded (Out' a)] [∀ a, Coded (R a)] [∀ a, Coded (E a)]
  [∀ a, Bits (St a)] [∀ a, Bits (Out a)] [∀ a, Bits (St' a)] [∀ a, Bits (Out' a)] {φ : ∀ a, St a ≃ St' a}
  {ψ : ∀ a, Out a ≃ Out' a}

theorem Program.Computed.recode {P : ∀ a, Program (St a) (Out a)} (h : Program.Computed e P) (hφ : URenaming e φ)
    (hψ : URenaming e ψ) : Program.Computed e fun a => (P a).recode (φ a) (ψ a) := by
  unfold Program.recode
  constructor <;> ptime [h.next, h.out, hφ.fwd, hφ.bwd, hψ.fwd]

theorem Encoding.Computed.pullback {B : ∀ a, Encoding (St' a) (Out' a) (R a) (E a) (d a)} (h : Encoding.Computed e B)
    (hφ : URenaming e φ) (hψ : URenaming e ψ) : Encoding.Computed e fun a => (B a).pullback (φ a) (ψ a) := by
  unfold Encoding.pullback
  constructor <;> ptime [h.enc, h.read, hφ.fwd, hψ.bwd]

end States

end Pke.Path
