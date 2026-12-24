import Vrf.Symmetric.Rows.Statement.QuantumKeys
import Vrf.Symmetric.Rows.Proof.Quantum
import Vrf.Symmetric.Quantum.Proof.Named
/-! # Rows whose hashes see names -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vrf.Core Vole Qrom
open Common hiding beside right
theorem plain_of {Q α : Type} {A : Q → Type} {p : Prog Q A α} {k} (n : NoDraw p) (c : Law.Calls all p k) : Law.Plain all p k := by
  induction p generalizing k with
  | ret => trivial
  | draw => exact n.elim
  | ask x f ih => exact ⟨rfl, c.1, fun r => ih r (n r) (c.2 r)⟩
theorem namedSecret : NamedSecret := by
  intro G RG _ _ t R Γ C d c z co y₀ E one ε ω η ρ k hx ho hE ρ0 sp hc hk N L
  refine ⟨rfl, fun hq μ A q l h n ct s => ?_⟩
  have f := hashedForms _ _ _ _ _ _ _ _ _ _ L.faker (L.tells (digests (S := L.S) _ _) _) (R.frame _)
    (Vole.Outer.fixed (S := L.S) C.rel ((), fun _ _ => ())).hiding ((), fun _ _ => ()) id (R.offset · ≠ 0) y₀
    ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl, ⟨calls_left_right _, fun _ => calls_left_right _⟩,
      ((R.framed _ Γ _ _ 4 C hx ho _).2.2 _ _ _ _).2, fun _ w h => ⟨h.1, h.2 (w, _) ((PMF.mem_support_pure_iff ..).2 rfl)⟩⟩
  have : ∀ x, Finite (Pt.Ans (R := C.rel) (X := L.X) x) := fun x => Finite.of_fintype (Pt.Ans (S := L.S) x)
  have : ∀ x, Nonempty (Pt.Ans (R := C.rel) (X := L.X) x) := fun x => ⟨(Pt.law (S := L.S) x).support_nonempty.some⟩
  have u : N.Ok Pt.law k := by
    refine ⟨hashedSubjects_law, fun _ _ => plain_of (Frame.noDraw_swap ..) (Law.calls_map.2 (Hop.calls_add (p := R.point _ _) (m := 0) (hk ..) fun _ => trivial)),
      fun _ σ s w e => ?_⟩
    exact .of_eq (renamings.1 L _ _ (.fixed (S := L.S) L.R ((), fun _ _ => ())) (.fixed (S := L.S) L.R ((), fun _ _ => ())) Stmt.name
      (Faker.naming (S := L.S) L.faker Stmt.name) co.once 0 σ s w rfl rfl rfl rfl e)
  have o := namedOutputs _ _ _ _ _ E Pt.law (f.2.1 hc) hE N k _ μ ω η ρ u ρ0 sp
  have := o.2 _ A 1 1 q l h h n (f.2.2.2 one _ hq).2 (fun k => counted_less (by rintro (((_ | _) | _) | _) u <;> first | rfl | cases u) (ct k))
    (fun k => counted_less (by rintro ((_ | _) | _) u <;> first | rfl | cases u) (ct k)) s
  simp only [hideAt, le_refl, implies_true, if_true, Nat.cast_one, one_mul] at this
  have z : (R.whole Γ C d c z co y₀).bad (Nizk.rom E Pt.law) = R.zero E := by
    rw [Told.bad, AsconVrf.rom_eq]; exact (pr_left ..).trans (congrArg (fun f => E.Pr (f <$> R.keygen)) (funext fun _ => propext not_not))
  exact ⟨o.1, z ▸ this⟩
end Vrf.Symmetric.Rows
