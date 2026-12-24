import MaskedHiding.QuantumSeededLeafDefs
import MaskedHiding.OracleAlgorithmDefs
import Reproof.Model
/-! The small case of the page's Section 1 as a protocol, with switches that break it, and one quantum query that is read out.
DEFINITIONS ONLY. -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law

/-- The register holds an answer and starts at b.  One query puts the answer at p there. -/
def swapQry {Pt Val : Type} (b : Val) (p : Pt) : Qry Val Pt Val where
  s := 1
  pts _ := [p]
  act h := Equiv.swap b (h p)
  len _ := le_rfl
  loc h h' _ e := by rw [e p (by simp)]

/-- the projector on the basis vector a -/
def onBasis {B : Type} [Fintype B] (a : B) : Vec B →ₗ[ℂ] Vec B :=
  (EuclideanSpace.proj (𝕜 := ℂ) a).toLinearMap.smulRight (EuclideanSpace.single a 1)

/-- one quantum query at p, then a measurement of the register -/
def QAdv.read {Pt Val Rq Rc Out : Type} [Fintype Val] (b : Val) (p : Pt) (k : Val → QAdv Val Pt Val Rq Rc Out) :
    QAdv Val Pt Val Rq Rc Out :=
  .query (swapQry b p) (.meas _ (fun i => onBasis ((Fintype.equivFin Val).symm i))
    (fun v => by
      rw [Equiv.sum_comp (Fintype.equivFin Val).symm fun a => ‖onBasis a v‖ ^ 2, EuclideanSpace.norm_sq_eq]
      simp [onBasis, norm_smul])
    fun i => k ((Fintype.equivFin Val).symm i))

namespace SmallCase
variable {F : Type} [Field F] [Finite F]
/-- The mask is μ.  The prover sends ⟨α, μ⟩ + e for α = (1, 1), and then ψ + βμ.  Its one column is μ₁. -/
def prover (e : F) (ψ : F × F) : Prover (F × F) (F × F) F Unit F where
  mask := unif _
  msg μ cs := cs.head?.elim (μ.1 + μ.2 + e, 0) fun β => ψ + β • μ
  col μ _ := μ.1

/-- The statement is ⟨α, ψ⟩ = v.  P* runs on ψ = 0 with e = -v/β, so it sends ⟨α, μ⟩ - v/β.  The challenge must pass `test`, there is one nonce, salts lie in F³, and the column stays closed. -/
def iop (test : F → Prop) (t1 : test 1) (key : Law ((Fin 3 → F) →+ F)) (v : F) :
    Iop (F × F) (F × F) (F × F) F Unit Unit F Unit F (Fin 3 → F) where
  R ψ := ψ.1 + ψ.2 = v
  P := prover 0
  Ps β := prover (-(v / β)) 0
  n := 1
  s := 0
  opens _ _ := none
  cap _ _ := True
  pass _ := test
  go _ := True
  ps := test
  y0 := ⟨1, t1⟩
  num _ := ()
  nxt := id
  key := key
  salt := unif _

variable (F) in
/-- a Hankel key on three words -/
def hankelKey : Law ((Fin 3 → F) →+ F) :=
  (unif (Fin (1 + 3 - 1) → F)).map fun θ => (Pi.evalAddMonoidHom (fun _ : Fin 1 => F) 0).comp (hankel θ)

variable (F) in
abbrev Rc := Rcd (F × F) F Unit Unit F (Fin 3 → F) F
/-- The column hash copies the first half of its input.  The chain starts at v, its call absorbs the first message if `abs` is
set and nothing otherwise, and the whole record is shown. -/
def layout (abs : Bool) (_ : Empty → F) (v : F) : Hsh (F × F) F Unit F F Unit F (Fin 3 → F) F (Rc F) where
  h _ a := a.1
  init := v
  ab _ _ ms _ := if abs then (ms.headD 0).1 else 0
  out := id

variable (F) in
/-- the sound choices -/
abbrev good := iop (F := F) (· ≠ 0) one_ne_zero (hankelKey F)

/-- one request for v = 0 on the inputs (0, 0) and (1, -1); the guess is read off the record -/
def oneRequest {test : F → Prop} {t1 key} (guess : Rc F → Bool) :
    Adv (Pts Empty F F Unit Unit) F (Σ v, Bool → {ψ // (iop test t1 key v).R ψ}) (Rc F) Bool :=
  .req ⟨0, fun b => if b then ⟨(1, -1), add_neg_cancel 1⟩ else ⟨0, add_zero 0⟩⟩ fun r => .done (guess r)
end SmallCase

/-! A proof system for the empty language: a proof is a word, and it is accepted if the hash of statement and word is that word. -/
namespace Echo
variable {X Val : Type} [Nonempty Val]
/-- no input is valid; P* sends the answer that it expects -/
def iop (_ : X) : Iop Empty Unit Val Val Unit Unit (X ⊕ Val) Empty Unit Unit where
  R _ := False
  P := Empty.elim
  Ps y := ⟨ret (), fun _ _ => y, fun _ _ => ()⟩
  n := 1
  s := 0
  opens _ _ := none
  cap _ _ := True
  pass _ _ := True
  go _ := True
  ps _ := True
  y0 := ⟨Classical.arbitrary _, trivial⟩
  num _ := ()
  nxt := .inr
  key := ret 0
  salt := ret ()
def layout (_ : Empty → Val) (x : X) : Hsh Val Val Unit (X ⊕ Val) Val Empty Unit Unit Unit Val where
  h _ _ := ()
  init := .inl x
  ab _ _ ms _ := ms.headD (Classical.arbitrary _)
  out r := r.2.2.1.headD (Classical.arbitrary _)
def verifier (_ : Empty → Val) (_ : X) (π : Val) : Ver Val Unit Val := ⟨fun _ => π, fun _ => (), fun as => as = [π]⟩
end Echo
end MaskedHiding
