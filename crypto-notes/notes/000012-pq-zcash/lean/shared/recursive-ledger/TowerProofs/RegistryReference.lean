import TowerProofs.RegistryBuild
import TowerProofs.ReferenceLink
/-! In the registry: bodies agree with the reference, the registered verifier follows the reference. -/
namespace TowerProofs.SlotProgramsModel.Rgs
open TowerProofs.BlakeCipher TowerProofs.ReferenceVerifier
variable {π : BlakeCipher.Par} {κ : FamilyFormats.Par} {n0 : Nat} {Cert : Type} {b : Build π n0 Cert} {r : Rgs b κ} [Fintype (NF.Cell0 n0)]
omit [Fintype (NF.Cell0 n0)] in
/-- the first case: b.p f = the body's tree with its output mapped -/
theorem ex_map {B f α β} {p : IOP _ _ _ α} (g : α → β) {st pe rd off rts a} (h : Ex B b.N f p st pe rd off rts a) : Ex B b.N f (p.bind fun x => .ret (g x)) st pe rd off rts (g a) := by
  induction h with
  | ret => exact .ret
  | send m l _ ih => exact .send m l ih
  | commit r o l _ ih => exact .commit r o l ih
  | coin a b c _ ih => exact .coin a b c ih
  | read a b _ ih => exact .read a b ih
/-- by format: b.p f accepts whenever the body's tree does (e.g. it is that tree), or the body agrees with ref f and b.p f follows ref f -/
theorem br_of_ref (Z : Zx r.tv) (ref : b.N.X → List ReferenceVerifier.Ins) (h : ∀ f, (∀ B a, Ex B b.N f (iop r.VT r.tv (r.ns f) (r.body f) (r.par f).toArray 0 []) (b.N.fd f) [] 0 [] [] a →
    ∃ a', Ex B b.N f (b.p f) (b.N.fd f) [] 0 [] [] a' ∧ b.st a' = toD a.1) ∨ (∃ vid th ptr V, agree r.VT vid th ptr V (r.ns f) n0 (r.par f).length (r.body f) (ref f) = true) ∧ (∀ t nw q v, .opn t nw q v ∈ ref f → nw % 4 = 0) ∧ ∃ nr v n, .stm nr v n ∈ ref f ∧
    ∀ ρ x, vals ρ 0 (r.par f).length = r.par f → ∃ C : Cx (List TowerField.K) (NF.Cell0 n0), StdCx C ∧ C.tv = r.tv ∧ C.ρ = ρ ∧ C.x = x ∧ ∃ a, C.Run (b.p f) (ref f) a ∧ b.st a = toD ((toQ x).take n)) : r.Br := fun B f a fn e => by
  obtain h | ⟨⟨_, _, _, _, g⟩, o, _, _, _, m, u⟩ := h f; exact h B a e
  obtain ⟨ρ, x, p, s, t⟩ := ref_ex fn Z g m o e
  obtain ⟨C, c1, c2, c3, c4, y, z, w⟩ := u ρ x p
  exact ⟨y, t C _ _ c1 c2 c3 c4 z, s ▸ w⟩
#print axioms br_of_ref
end TowerProofs.SlotProgramsModel.Rgs
