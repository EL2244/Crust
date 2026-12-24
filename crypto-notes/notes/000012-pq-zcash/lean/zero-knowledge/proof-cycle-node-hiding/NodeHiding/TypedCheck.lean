import NodeHiding.ViewDefinitions
import NodeHiding.NodeToyFamily
/-! Check typed from the proof system, with f₁ in clear in place of the tail. -/
open Finset Classical Polynomial
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding
variable {K F : Type} [Field K] [Field F] [Algebra K F] (S : Setup K F) (P : Circ F)
local notation "ι" => algebraMap K F

abbrev Rc (K F Z : Type) (e : ℕ) := PRec (Option (Vw K F)) (Coin F) (Fin n0) K Z 55 e
/-- the view, put together from the messages -/
def asm (ms : List (Option (Vw K F))) : Vw K F :=
  let g := fun i => ms.reduceOption.reverse.getD i ⟨0, 0, 0, 0, 0, 0⟩
  ⟨fun k => (g (rnd k)).m k, (g 33).s, (g 40).E0, (g 40).E2, (g 41).f1, (g 42).U⟩
/-- the part of ⟨𝖶', f₁⟩ that reads the matrices M -/
def mpart (c : ℕ → Coin F) (f : Fin k0 → F) (M : ℕ → ℕ → ℕ → ℕ → F) : F := (∏ e ∈ range 8, ℓ c e) *
  dot (fun p => ext 6 (ϑ c) (fun ν => gam S c fun s r => row (M s r) ν p) 0) (nat f)
def Circ.bare (P : Circ F) : Circ F := {P with M := 0}

variable {Id Rt Dt Z As : Type} {e : ℕ}
/-- V°: hashed coins, both equations (val stands for the part with matrices), opened columns against digests -/
def VTyped (h : Hsh (Fin 8 → K) (Option (Vw K F)) (Coin F) (Fin n0) K Z 55 e) (x : Fin 8 → K) (π : Rc K F Z e) (val : F) : Prop :=
  let v := asm π.2.2.1.1
  let c := feed π.2.2.1.2.tail
  chal (h.Γ x π.1 π.2.1) π.2.2.1.1 = π.2.2.1.2 ∧ ∃ t, (c 41).t = some t ∧
    dot (W1 S P c) (nat v.f1) + lam3 c * val = v.E0 + lam3 c * runc S P x c v.m (nat v.s) + lam3 c ^ 2 * v.E2 ∧
    Eq2 S c t v ∧ ∀ j, ∃ s, π.2.2.2 (t j) = some s ∧ π.2.1 (t j) = h.H (t j) s (S.col (v.U j) + hankel π.1 s)

/-- 𝖬 holds the matrices (entry q at the places B i q), V° is VTyped without them, a proof is the record -/
structure NodeFormat.Tied (N : NodeFormat K F Id Rt (Rc K F Z e) Dt Z As e) (B : Id → ℕ → ℕ → ℕ → ℕ → ℕ → F) : Prop where
  M : ∀ i, (N.circ i).M = fun s r u j => ∑ q ∈ range (2 ^ N.R.n i), B i q s r u j * N.R.tab (N.R.n i) q
  V : ∀ i x π v, N.R.V i x π v ↔ VTyped S (N.circ i).bare (N.h i) x π (v false)
  wt : ∀ i x π, N.R.wt i x π false = fun q => mpart S (feed π.2.2.1.2.tail) (asm π.2.2.1.1).f1 (B i q)
  out : ∀ i x π, N.out i x π = if InCut S π.2.2.1.2.tail then some π else none

def vals' {Pf : Type} (R : Reg K F Bool K Pf (K × K) Z e) (st : Bool × K) (inp : Inp Bool K F Pf (K × K)) (d : Pads K F e)
    (s : ℕ) : F :=
  let o := R.fold st inp d
  if st.1 then [ext (R.n st.1) o.2.1 o.1 0, ext (R.n st.1) o.2.1 (R.tab (R.n st.1)) 0, o.2.2.2].getD s 0
  else ι ([inp.2.1, inp.2.2, st.2].getD s 0)
/-- the toy family with this verifier; 𝖬[0] = 1 scales the circuit -/
def tied (b : Module.Basis (Fin 3) K F) (R₀ : Reg K F Bool K (Rc K F Z e) (K × K) Z e) (hn : R₀.n false ≤ R₀.n true)
    (h : Bool → Hsh (Fin 8 → K) (Option (Vw K F)) (Coin F) (Fin n0) K Z 55 e) :
    NodeFormat K F Bool K (Rc K F Z e) (K × K) Z Unit e :=
  let R : Reg K F Bool K (Rc K F Z e) (K × K) Z e := { R₀ with
    rank := Bool.toNat
    slots := fun i => if i then [Set.univ] else []
    hides := fun _ => True
    wt := fun _ _ π _ q => mpart S (feed π.2.2.1.2.tail) (asm π.2.2.1.1).f1 (if q = 0 then (Toy.circ b).M else 0)
    V := fun i x π v => VTyped S (Toy.circ b).bare (h i) x π (v false)
    app := fun i rs d r => if i then rs = [r] else r = d.1 * d.2
    slot_le := by rintro (_ | _) S h (_ | _) - <;> simp_all }
  let v := vals' R
  ⟨fun _ => Toy.circ b, R,
    ⟨fun i _ => if i then .final else .applies, fun st inp d _ => v st inp d 0 * v st inp d 1 = v st inp d 2,
      fun st inp d => Toy.table b (R.pub st inp d) (v st inp d)⟩,
    h, fun _ _ π => if InCut S π.2.2.1.2.tail then some π else none⟩
end NodeHiding
