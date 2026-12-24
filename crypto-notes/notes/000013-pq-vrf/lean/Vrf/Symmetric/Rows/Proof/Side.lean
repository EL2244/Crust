import Vrf.Symmetric.Rows.Statement.Side
import Vrf.Symmetric.Proof.Ends
import Vrf.Core.Proof.Tables
/-! # Side oracles, run by the player -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vrf.Core Vrf.Core.Proof
open Common hiding beside right
open scoped ENNReal
variable {G Z M O α σ : Type} {RG : G → Type} {V : Z → Type} {RM : M → Type} (E : Env G RG) (E' : Env Z V)

theorem serve_hold {h : (c : G ⊕ M) → σ → Prog G RG (Two RG RM c × σ)} {h' : (c : (G ⊕ Z) ⊕ M) → σ → Prog _ (Two RG V) (Two (Two RG V) RM c × σ)}
    (a : ∀ g u, h' (.inl (.inl g)) u = left (h (.inl g) u)) (b : ∀ z u, h' (.inl (.inr z)) u = (·, u) <$> call (R := Two RG V) (.inr z))
    (c : ∀ m u, h' (.inr m) u = left (h (.inr m) u)) (p : Prog ((G ⊕ Z) ⊕ M) (Two (Two RG V) RM) α) (φ : α × σ → E.σ → ℝ≥0∞) (u s t) :
    mean (lawWith (both' E E') (p.serve h' u) (s, t)) (fun r => φ r.1 r.2.1) =
      mean (lawWith E.answer ((p.serve (holdHost E') t).serve h u) s) fun r => φ (r.1.1.1, r.1.2) r.2 := by
  induction p generalizing u s t with
  | ret a => exact (mean_pure ..).trans (Eq.symm (mean_pure ..))
  | draw d k ih => exact (mean_bind ..).trans ((congrArg _ (funext fun b => ih b u s t)).trans (mean_bind ..).symm)
  | ask x k ih =>
    rw [Prog.ask_eq]
    simp only [serve_seq, serve_call, mean_lawWith_seq]
    rcases x with (g | z) | m
    · simp only [a, lawWith_left, mean_map, holdHost, serve_map, serve_call, mean_lawWith_map, ih]
    · simp only [b, holdHost, serve_sample, mean_lawWith_map, mean_lawWith_sample, lawWith_call, ← ih]
      exact mean_map ..
    · simp only [c, lawWith_left, mean_map, holdHost, serve_map, serve_call, mean_lawWith_map, ih]
theorem early_beneath (C : Keyed G RG O) (l) : (beneath C V).Early l = C.Early l := by
  have a (l) : System.acts (S := (beneath C V).values.guessing) l = System.acts (S := C.values.guessing) l :=
    congrArg (List.filterMap · l) (funext fun ⟨c, _⟩ => by rcases c with _ | (_ | _) | _ <;> rfl)
  simp only [Keyed.Early, System.Fresh, System.Opened, a]
theorem held : Held := fun G Z O RG V C E' B => by
  refine ⟨fun E => congrArg ENNReal.toReal ?_, fun pk => ⟨fun o n h _ _ => Law.calls_map.2 (Nizk.calls_serve_le (fun
    | .inl (.inl g), _ | .inr _, _ => Law.calls_map.2 (Hop.calls_call _ le_rfl) | .inl (.inr z), _ => fun _ _ => trivial) h _),
    fun T h _ _ => (h.served _ _).map⟩⟩
  rw [← mean_ind_true, ← mean_ind_true, mean_beside, Env.mean_law]
  refine congrArg _ (funext fun s => ?_)
  simp only [Quantum.Code.run, System.game, mean_lawWith_seq, mean_lawWith_map, hold, serve_seq, serve_sample,
    mean_lawWith_sample, serve_map, Keyed.lists, mean_lawWith_pure, early_beneath]
  refine (congrArg _ (funext fun t => (congrArg (mean · _) (lawWith_left E E' C.keygen s t)).trans (mean_map ..))).trans
    ((mean_comm ..).trans (congrArg _ (funext fun y => congrArg _ (funext fun t => ?_))))
  exact serve_hold E E' (h := C.values.guessing.host) (h' := (beneath C V).values.guessing.host) (fun _ _ => rfl) (fun _ _ => rfl) (fun
    | .output _, _ => by simp only [System.host, left, via_map]
    | .act (.inr _), _ => rfl | .act (.inl a), _ => a.elim | .peek a, _ => a.elim) (B y.1.1)
    (fun r _ => ind (C.offset r.2.2.1 ∈ r.1 ∨ C.Early r.2.2.2)) (y.1.1, y.1.2, []) y.2 t
end Vrf.Symmetric.Rows
