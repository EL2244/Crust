import Reproof.Model
/-! The Ligero variant of Section 6, a five-move IOP. -/
open Finset Classical Polynomial
noncomputable section
namespace Reproofs
open Law

/-- uniform law on a finite non-empty set (a point mass otherwise; coins_ok shows it is not used) -/
def unifOn {α : Type} [Inhabited α] (S : Set α) : Law α :=
  if h : S.Finite ∧ S.Nonempty then (@unif S h.1.to_subtype h.2.to_subtype).map Subtype.val
  else ret default

section
variable {F ι : Type} [Field F] (Code : Submodule F (ι → F))
/-- y agrees with a codeword off B -/
def Agree (B : Finset ι) (y : ι → F) : Prop := ∃ c ∈ Code, ∀ i ∉ B, y i = c i
/-- y is within Δ of the code -/
def Close (Δ : ℕ) (y : ι → F) : Prop := ∃ B : Finset ι, B.card ≤ Δ ∧ Agree Code B y
/-- the distance is above d: a codeword that lives on d positions is 0 -/
def DistAbove (d : ℕ) : Prop := ∀ c ∈ Code, ∀ B : Finset ι, B.card ≤ d → (∀ i ∉ B, c i = 0) → c = 0
end

/-- rows 1..2κ are indexed by Fin 2 × κ, rows 1..3κ by Fin 3 × κ; the third block holds products -/
def ext3 {κ R : Type} [Mul R] (w : Fin 2 × κ → R) : Fin 3 × κ → R :=
  fun p => ![w (0, p.2), w (1, p.2), w (0, p.2) * w (1, p.2)] p.1

/-- rows and matrix blocks are functions on F of which only the values on I are read -/
structure Inst (F κ : Type) where
  I : Finset F
  L : Finset F
  t : ℕ
  nM : ℕ
  M : Fin nM → Fin 3 × κ → F → F

namespace Inst
variable {F κ : Type} [Field F] [Fintype κ] (S : Inst F κ)
def lam0 : ℕ := S.I.card + S.t
def lam1 : ℕ := 2 * S.lam0 + S.I.card - 2

/-- M (w_1, .., w_3κ) = x̂, for any right-hand side x̂ -/
def Rel (x : Fin S.nM → F) (w : Fin 2 × κ → F → F) : Prop :=
  ∀ ρ, ∑ p, ∑ a ∈ S.I, S.M ρ p a * ext3 w p a = x ρ

abbrev Coins (F κ : Type) [Field F] := (Fin 2 × κ → F[X]) × F[X] × F[X]   -- (ŵ, φ₀, φ₁)
abbrev Col (F κ : Type) := (Fin 2 × κ → F) × F × F
def coinSet (w : Fin 2 × κ → F → F) : Set (Coins F κ) := {r |
  (∀ i, (r.1 i).degree < S.lam0 ∧ ∀ a ∈ S.I, (r.1 i).eval a = w i a) ∧
  r.2.1.degree < S.lam0 ∧ r.2.2.degree < S.lam1 ∧ ∑ a ∈ S.I, r.2.2.eval a = 0}
def col (r : Coins F κ) (ζ : F) : Col F κ := (fun i => (r.1 i).eval ζ, r.2.1.eval ζ, r.2.2.eval ζ)

def Mhat (ξ : F) (p : Fin 3 × κ) : F[X] :=
  Lagrange.interpolate S.I id fun a => ∑ ρ : Fin S.nM, ξ ^ ((ρ : ℕ) + 1) * S.M ρ p a
def psi0 (r : Coins F κ) (α : Fin 2 × κ → F) : F[X] := r.2.1 + ∑ i, C (α i) * r.1 i
def psi1 (r : Coins F κ) (ξ : F) : F[X] := r.2.2 + ∑ p, S.Mhat ξ p * ext3 r.1 p

/-- one type for all challenges: move 2 uses (α, ξ), move 4 uses the t points -/
abbrev Chal := ((Fin 2 × κ → F) × F) × (Fin S.t → S.L)
/-- one type for all messages: (ψ₀, ψ₁) and the opened columns (0 elsewhere) -/
abbrev Mes := (F[X] × F[X]) × (S.L → Col F κ)

def msg (r : Coins F κ) : List S.Chal → S.Mes
  | [c] => ((psi0 r c.1.1, S.psi1 r c.1.2), 0)
  | [c, _] => (0, fun ζ => if ζ ∈ Set.range c.2 then col r ζ else 0)
  | _ => 0

def iop : IOP (Fin S.nM → F) (Fin 2 × κ → F → F) (Coins F κ) S.Mes S.Chal S.L (Col F κ) where
  R := S.Rel
  n := 3
  rnd _ := 0
  coins _ w := unifOn (S.coinSet w)
  msg _ _ := S.msg
  leaf _ _ r _ ζ := col r ζ
  opened _ _ c ζ := ∃ c₂ c₁, c = [c₂, c₁] ∧ ζ ∈ Set.range c₂.2
  ans _ m _ ζ := (m.headD 0).2 ζ
  honest := by
    rintro x w r c ζ - - ⟨c₂, c₁, rfl, h⟩
    simp only [msg, List.headD_cons, h, ite_true]

/-- the verifier, on messages m₂ = (ψ₀, ψ₁) and m₃ = columns -/
def Accept (x : Fin S.nM → F) (c₁ c₂ : S.Chal) (ψ : F[X] × F[X]) (cols : S.L → Col F κ) : Prop :=
  ψ.1.degree < S.lam0 ∧ ψ.2.degree < S.lam1 ∧
  ∑ a ∈ S.I, ψ.2.eval a = ∑ ρ : Fin S.nM, c₁.1.2 ^ ((ρ : ℕ) + 1) * x ρ ∧
  ∀ ζ ∈ Set.range c₂.2, ψ.1.eval ζ.1 = (cols ζ).2.1 + ∑ i, c₁.1.1 i * (cols ζ).1 i ∧
    ψ.2.eval ζ.1 = (cols ζ).2.2 + ∑ p, (S.Mhat c₁.1.2 p).eval ζ.1 * ext3 (cols ζ).1 p

/-- unique decoding: the sealed rows agree with the ŵ_i off one set of at most Δ points -/
def Decodes (Δ : ℕ) (f : S.L → Col F κ) (ŵ : Fin 2 × κ → F[X]) : Prop :=
  ∃ B : Finset S.L, B.card ≤ Δ ∧ ∀ i, (ŵ i).degree < S.lam0 ∧ ∀ ζ ∉ B, (f ζ).1 i = (ŵ i).eval ζ.1

/-- the oracle verifier on two moves (leaves; ψ), and the extractor, in the round-by-round format -/
def Acc (x : Fin S.nM → F) (tr : List ((S.Mes × (S.L → Col F κ)) × S.Chal)) : Prop :=
  ∃ e₁ e₂, tr = [e₂, e₁] ∧ S.Accept x e₁.2 e₂.2 e₂.1.1.1 e₁.1.2
def Ext (Δ : ℕ) (tr : List ((S.Mes × (S.L → Col F κ)) × S.Chal)) : Fin 2 × κ → F → F :=
  fun i a => (Classical.epsilon (S.Decodes Δ (tr.getLast?.elim 0 fun e => e.1.2)) i).eval a
end Inst
end Reproofs
