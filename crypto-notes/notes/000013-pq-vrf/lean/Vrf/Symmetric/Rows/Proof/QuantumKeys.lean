import Vrf.Symmetric.Rows.Statement.QuantumKeys
import Vrf.Symmetric.Rows.Proof.AnyKey
/-! # A running transcript under any key -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vrf.Core Vole Qrom Effort Fintype AsconVrf
open Common hiding beside right
theorem told_has {G Z W K P : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) {rel} (Γ : Nizk.System rel V P K) {e : Effort} {B}
    (u : e.Has all Sum.isRight B) (st : ∀ pk x y, Law.Calls Sum.isRight (F.stmt pk x y) 0) : e.Has all Sum.isRight (B >>= F.told Γ) :=
  e.add_zero ▸ u.bind (f := F.told Γ) fun _ => lawCalls_bind (b := 0) (st ..) fun _ => by trivial
theorem runningAnyKey : RunningAnyKey := fun G RG E Γ d c b z co o n ε hE => by
  have tE := Proof.whole_tabled hE all
  have nn (k : ℕ) (e : Effort) : 0 ≤ e.work k / 2 ^ 128 := div_nonneg (work_nonneg _) (by positivity)
  intro t R C sa e y₀ hx hp hb L
  rw [rom_eq]
  refine anyKey_of_firm (S := ((R.frame _).core ((L.running e).system (R.told Γ C d c z co sa (running (S := L.S) L.R L.X e) e rfl y₀).M (.fixed (S := L.S) L.R ((), fun _ _ => ())) co.once 0)).toVerifier)
    (Normal.tabled_beside tE _) (fun e' k A u l => ?_) _
  refine (R.toRow.wrong_le _ _ _ (Normal.tabled_beside tE _) (R.forces hx _ fun _ _ h => h) (fun _ _ => brief_verify (small_run L e) ..)
    (s := fun e => e.work (2 * nv L.S L.R) / 2 ^ 128) (nn _) (fun e' B u => ?_) e' k A u l).trans
    (add_le_add (by simp only [work_add, ← add_mul]; rfl) (hb.le (Quantum.Lifting.tabled_random ..) _ _ _ e' k A u l))
  exact running_sound L ⟨hp.field, rfl, card_chal (sets_pos _ hp.set) hp.lead hp.depth, hp.points, hp.exact.inj⟩
    (by rw [Form.Ground, Form.d, dm_eq hp.degree, mul_comm (2 ^ b)]; exact hp.ground) ⟨_, hp.set, rfl, by simp [L], hp.depth⟩ (card_fin _)
    (C.graded hx.graded) C.flat C.boolean _ tE e _ _ _ e' _ (told_has (R.frame _) _ u (R.toRow.stmt_free _ _))
end Vrf.Symmetric.Rows
