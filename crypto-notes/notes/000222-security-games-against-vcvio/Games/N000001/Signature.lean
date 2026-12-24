import Common.Hardness
import Games.N000001.Prog
import Games.Layer.Coins
import Games.Layer.Monad
/-! UF-NMA, EUF-CMA and SUF-CMA of note 000001 are the standard games, in every environment. Because a signer of the note may
give up, a signature of the standard scheme is an `Option`, and `none` does not verify. -/
open Sylvanite Common Classical
namespace Games.N000001
variable {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type}

/-- `up` and `down` for two families of calls, which the notes join by two equal definitions. -/
def up₂ : Prog (Q ⊕ Q') (Two R R') α → Comp (Q ⊕ Q') (SumR R R') α
  | .ret a => .pure a
  | .draw p k => .sample p fun b => up₂ (k b)
  | .ask (.inl x) k => .query (.inl x) fun r => up₂ (k r)
  | .ask (.inr x) k => .query (.inr x) fun r => up₂ (k r)

def down₂ : Comp (Q ⊕ Q') (SumR R R') α → Prog (Q ⊕ Q') (Two R R') α
  | .pure a => .ret a
  | .sample p k => .draw p fun b => down₂ (k b)
  | .query (.inl x) k => .ask (.inl x) fun r => down₂ (k r)
  | .query (.inr x) k => .ask (.inr x) fun r => down₂ (k r)

@[simp] theorem up_down₂ (c : Comp (Q ⊕ Q') (SumR R R') α) : up₂ (down₂ c) = c := by
  induction c with
  | query x k ih => cases x <;> exact congrArg _ (funext ih)
  | _ => simp_all [up₂, down₂]

theorem down₂_calls (o : Q ⊕ Q' → Bool) (c : Comp (Q ⊕ Q') (SumR R R') α) (n) :
    (down₂ c).Calls o n ↔ c.Cost (fun x => (o x).toNat) n := by
  induction c generalizing n with
  | pure a => exact ⟨fun _ => .pure _ _, fun _ => trivial⟩
  | sample p k ih => rw [cost_sample]; exact forall_congr' fun b => ih b n
  | query x k ih => rw [cost_query]; cases x <;> exact and_congr_right' (forall_congr' fun r => ih r _)

theorem serve₂ {G σ} {RG : G → Type} (h : ∀ x, σ → Prog G RG (Two R R' x × σ)) (g : ∀ x, σ → Comp G RG (SumR R R' x × σ))
    (e₁ : ∀ x s, up (h (.inl x) s) = g (.inl x) s) (e₂ : ∀ x s, up (h (.inr x) s) = g (.inr x) s) (p : Prog _ _ α) (s : σ) :
    up (p.serve h s) = (up₂ p).sim g s := by
  induction p generalizing s with
  | ask x k ih => cases x <;> exact (up_bind _ _).trans (congrArg₂ _ (by simp only [e₁, e₂]) (funext fun r => ih _ _))
  | _ => simp_all [up, up₂, Prog.serve, Comp.sim]

variable (Γ : SigScheme Q R) (E : Env Q R)

noncomputable def scheme : Scheme Q R Bytes Γ.PK Γ.SK (Option Γ.Sig) where
  keygen := up Γ.keygen
  sign _ sk m := up (Γ.sign sk m)
  verify pk m s := s.elim (.pure false) fun s => bit (up (Γ.verify pk m s))

variable {Γ}
/-- A forger of the note as a standard one. -/
def forger (B : Γ.Forger (Bytes × Γ.Sig)) : Forger Q R Bytes Γ.PK (Option Γ.Sig) :=
  fun pk => (up₂ (B pk)).bind fun o => .pure (o.1, some o.2)

/-- A standard forger as one of the note; it outputs `s₀` in place of `none`. -/
def back (s₀ : Γ.Sig) (A : Forger Q R Bytes Γ.PK (Option Γ.Sig)) : Γ.Forger (Bytes × Γ.Sig) :=
  fun pk => down₂ ((A pk).bind fun o => .pure (o.1, o.2.getD s₀))

theorem played (P : List (Bytes × Option Γ.Sig) → Bytes × Option Γ.Sig → Prop) (fresh) (hP : ∀ l o, fresh l o = decide (P l o))
    (B : Γ.Forger (Bytes × Γ.Sig)) :
    bit (up do
      let k ← Γ.keygen; let ((m, s), log) ← (B k.1).serve (Γ.oracle k.2) []
      pure ((← Γ.verify k.1 m s) ∧ P log (m, some s))) = (scheme Γ).forge fresh (forger B) := by
  have e (k : Γ.PK × Γ.SK) : ∀ p : Prog _ _ (Bytes × Γ.Sig), up (p.serve (Γ.oracle k.2) []) = (up₂ p).sim ((scheme Γ).signer k.1 k.2) [] := fun p =>
    serve₂ _ _ (fun _ _ => rfl) (fun _ _ => up_map ..) p []
  simp only [bit, up_bind, up_pure, Scheme.forge, forger, bind_assoc, sim_bind, Comp.sim, Comp.bind, scheme, Option.elim] at e ⊢
  simp only [e, hP, Bool.decide_and, Bool.and_comm]

/-- EUF-CMA. -/
theorem euf_eq (B) : Γ.euf E B = (law E ((scheme Γ).euf (forger B)) true).toReal := by
  rw [SigScheme.euf, pr_eq]; exact congrArg (fun c => (law E c true).toReal) (played (fun l o => o.1 ∉ l.map Prod.fst) _ (by simp) B)

/-- SUF-CMA. -/
theorem suf_eq (B) : Γ.suf E B = (law E ((scheme Γ).suf (forger B)) true).toReal := by
  rw [SigScheme.suf, pr_eq]; exact congrArg (fun c => (law E c true).toReal) (played (fun l o => o ∉ l) _ (by simp) B)

/-- UF-NMA. -/
theorem nma_eq (B) : Γ.nma E B = (law E ((scheme Γ).nma fun pk => (up (B pk)).bind fun o => .pure (o.1, some o.2)) true).toReal := by
  rw [SigScheme.nma, pr_eq]
  simp only [bit, up_bind, Scheme.nma, bind_assoc, Comp.bind, scheme, Option.elim]

theorem forge_le (fresh) (s₀ : Γ.Sig) (A : Forger Q R Bytes Γ.PK (Option Γ.Sig)) :
    law E ((scheme Γ).forge fresh A) true ≤ law E ((scheme Γ).forge fresh (forger (back s₀ A))) true := by
  simp only [law, Scheme.forge, forger, back, up_down₂, bind_assoc, sim_bind, Comp.sim, Comp.bind, run_bind, PMF.map_bind]
  refine bind_le fun s => bind_le fun k => bind_le fun o => ?_
  obtain ⟨⟨⟨m, _ | σ⟩, l⟩, s⟩ := o
  · simp [scheme, Comp.run, PMF.pure_map]
  · rfl

/-- Each standard forger, VCVio's among them, does no better than its image in the note's game. -/
theorem euf_back (s₀ A) : (law E ((scheme Γ).euf A) true).toReal ≤ Γ.euf E (back s₀ A) :=
  (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (forge_le E _ s₀ A)).trans_eq (euf_eq ..).symm

/-- The same for the strong form. -/
theorem suf_back (s₀ A) : (law E ((scheme Γ).suf A) true).toReal ≤ Γ.suf E (back s₀ A) :=
  (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (forge_le E _ s₀ A)).trans_eq (suf_eq ..).symm

/-- The image makes the same calls. -/
theorem back_calls (s₀ : Γ.Sig) (A : Forger Q R Bytes Γ.PK (Option Γ.Sig)) (o : Q ⊕ Bytes → Bool) (pk n) :
    (back s₀ A pk).Calls o n ↔ (A pk).Cost (fun x => (o x).toNat) n := (down₂_calls ..).trans (cost_map ..)

end Games.N000001
