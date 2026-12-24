import Vrf.Vole.Complete.Main
/-! # The prover after its coins -/
noncomputable section
namespace Vrf.Vole.Ops
open Classical Common
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (O : Ops R Z V)
/-- The proof that the sent part of the salt and the coins give. -/
def made (x : R.St × R.Say) (w : Bits S.Wit) (r : O.Sent) (k : O.T.Tops × (S.Mask → Bits S.Spare)) : Option (Proof O) :=
  let σ := val g (O.salt x.1 r); let y := val g (O.draft x w r σ k)
  (val g (O.search y.1 (O.T.reveal σ k.1 (w ∘ .inl)) (List.finRange _))).map y.2
abbrev coined (r : O.Sent) (k : O.T.Tops × (S.Mask → Bits S.Spare)) : Ops R Z V :=
  { O with nonce := pure r, coins := fun _ _ _ => pure k }
theorem search_coined (r k h v l) : (O.coined r k).search h v l = O.search h v l := by
  induction l with
  | nil => rfl
  | cons i l ih => 
    rw [search, search, ih]
    refine bind_congr fun c => ?_
    rcases c with _ | c
    · rfl
    · exact if_congr Iff.rfl rfl (bind_congr fun o => by cases o <;> rfl)
theorem val_coined (x w r k) (f : Proof (O.coined r k) → Proof O) (hf : ∀ π, f π = { π with }) :
    (val g ((O.coined r k).prove x w)).map f = O.made g x w r k := by
  rw [prove_eq]
  simp only [val_bind, val_pure, val_map, search_coined, made, Option.map_map, draft, Function.comp_def, hf]
  rfl
variable {O} {short : S.Chal → Prop} (hT : O.T.Correct short) (hO : O.Plain)
include hT hO
theorem fixed_prove (x w) {μ ν} (hn : fixed g O.nonce = μ) (hc : ∀ σ, fixed g (O.coins x.1 σ w) = ν) :
    fixed g (O.prove x w) = μ.bind fun r => ν.map (O.made g x w r) := by
  rw [prove_eq, fixed_bind, hn]
  refine congrArg _ (funext fun r => ?_)
  rw [fixed_bind_val g (hO.salt ..), fixed_bind, hc]
  refine congrArg _ (funext fun k => ?_)
  rw [fixed_eq_val g (noDraw_bind (noDraw_draft hT hO ..) fun _ => noDraw_map _ (noDraw_search hO (hT.reveal _ _ _) _)),
    val_bind, val_map]; rfl
omit hO in
theorem made_verify (hS : S.Exact) (hR : R.Graded (S.dm + 1)) {x w} (hw : R.Holds x w) {r k π} (e : O.made g x w r k = some π) :
    val g (O.verify x.1 π) = true := by
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
  exact val_verify g hT hS hR hw r k hy
end Vrf.Vole.Ops
