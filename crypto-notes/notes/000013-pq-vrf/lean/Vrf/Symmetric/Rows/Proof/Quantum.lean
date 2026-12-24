import Vrf.Symmetric.Rows.Statement.Quantum
import Vrf.Symmetric.Rows.Proof.Secret
import Vrf.Symmetric.Quantum.Proof.Ascon
/-! # The rows are cases of the quantum theorems on frames -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vrf.Core Vole Qrom
open Common hiding beside right
theorem quantumSecret : QuantumSecret := by
  intro G RG _ _ t R Γ C d c z co sa H dg n₀ y₀ E one ε ω η ρ hx ho hE ρ0 sp hq D Y μ A q l h n ct s
  let L := R.form Γ C d c z co sa
  have f := hashedForms _ _ _ _ _ _ _ _ _ _ (leanFaker Γ z H dg n₀ sa co) (L.tells H _) (R.frame _)
    (Vole.Outer.fixed (S := L.S) C.rel ((), fun _ _ => ())).hiding ((), fun _ _ => ()) id (R.offset · ≠ 0) y₀
    ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl, ⟨calls_left_right _, fun _ => calls_left_right _⟩,
      ((R.framed _ Γ _ _ 4 C hx ho _).2.2 _ _ _ _).2, fun _ w h => ⟨h.1, h.2 (w, _) ((PMF.mem_support_pure_iff ..).2 rfl)⟩⟩
  have : ∀ x, Finite (Pt.Ans (R := C.rel) (X := L.X) x) := fun x => Finite.of_fintype (Pt.Ans (S := L.S) x)
  have : ∀ x, Nonempty (Pt.Ans (R := C.rel) (X := L.X) x) := fun x => ⟨(Pt.law (S := L.S) x).support_nonempty.some⟩
  obtain ⟨a, b⟩ := outputs _ _ _ _ D E Pt.law f.1 hE Y μ ω η ρ ρ0 sp
  have := b _ A 1 1 q l h h n (f.2.2.2 one _ hq).1 (fun k => counted_less (by rintro (((_ | _) | _) | _) u <;> first | rfl | cases u) (ct k))
    (fun k => counted_less (by rintro ((_ | _) | _) u <;> first | rfl | cases u) (ct k)) s
  simp only [hideAt, le_refl, implies_true, if_true, Nat.cast_one, one_mul] at this
  have z : D.bad (Nizk.rom E Pt.law) = R.zero E := by
    rw [Told.bad, AsconVrf.rom_eq]; exact (pr_left ..).trans (congrArg (fun f => E.Pr (f <$> R.keygen)) (funext fun _ => propext not_not))
  exact ⟨a, z ▸ this⟩
end Vrf.Symmetric.Rows
