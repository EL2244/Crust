import Vrf.Transparency.Cipher.Statement.Forms
/-! # Completeness of the forms against quantum queries -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Fintype Vrf.Nizk Vrf.Vole Vrf.Qrom
/-- In each form an honest proof of a listed shape fails only if no counter passes. An attacker who picks the statement and the
witness after `q` quantum queries in `d` rounds and `h` classical ones finds such a transcript at the work times `stuck`. -/
def FormsComplete : Prop := ∀ (F : Whole) (Key Pub U Y S I : Type) [Fintype I] (C : Keys F.G.K Key Pub U Y) (e : C.Exact (F.dm + 1))
    (rel : S → Key × Key → Prop) (J : I → Job C rel) (r : ℕ) (φ : Form F J) (G : Type) (RG : G → Type) (E : Env G RG) a B (q d h : ℕ),
  Covered F → (∀ i, Finite (J i).A.St ∧ Nonempty ((J i).live F).St) → Nonempty (S × Key × Key) → Quantum.Tabled E a →
  let Ψ := φ.suite e r
  Counted (Sum.elim a all) Sum.isRight 1 q d h B → Leaves (fun x => ∃ i, ∃ t : ((J i).live F).St, (J i).claim t.1 = x.1) B →
  Ψ.Γ.incomplete (Core.beside E Ψ.E₀) B ≤ card I * (Core.work q d (h + 1) * F.faker.stuck)
end Vrf.Transparency.Post
