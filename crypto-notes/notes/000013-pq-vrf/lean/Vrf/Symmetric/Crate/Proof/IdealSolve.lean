import Vrf.Symmetric.Statement.CrateIdeal
import Vrf.Symmetric.Crate.Proof.Watch
/-! # Further calls, computed or passed on -/
noncomputable section
namespace Vrf.Symmetric
open Classical Common Vrf.Core Vole Vole.Cipher Qrom Quantum
variable {Q M G σ α β γ : Type} {R : Q → Type} {RM : M → Type} {RG : G → Type} {S : Regs} (π : (m : M) → RM m) {o : Q → Bool}

theorem left_solving (p : Prog G RG α) : (left p : Prog _ (Two RG RM) α).via (solving π) = p := by
  rw [left, via_via]; exact via_self p
theorem plain_solving {f : Prog (Q ⊕ M) (Two R RM) β} {j} (h : Law.Plain (Sum.elim o all) f j) : Law.Plain o (f.via (solving π)) j := by
  induction f generalizing j with
  | ret => trivial
  | draw => exact h.elim
  | ask c k ih =>
    rcases c with x | m
    · exact ⟨h.1, h.2.1, fun r => ih r (h.2.2 r)⟩
    · exact (ih _ (h.2.2 _)).mono (by omega)
theorem caps_solve {t : Tree S (Q ⊕ M) (Two R RM) α} {q d h} (c : t.Caps (Sum.elim o all) (Law.Plain (Sum.elim o all) · 1) q d h) :
    (solve π t).Caps o (Law.Plain o · 1) q d h := by
  induction t generalizing q d h with
  | ret => trivial
  | draw p k ih => exact fun b hb => ih b (c b hb)
  | ask x k ih =>
    rcases x with x | m
    · exact ⟨c.1, fun r => ih r (c.2 r)⟩
    · exact (ih _ (c.2 _)).mono (fun _ => id) le_rfl le_rfl (by omega)
  | act m op k ih => exact ⟨c.1, fun i => ih i (c.2 i)⟩
  | layer l f k ih => exact ⟨fun x => plain_solving π (c.1 x), c.2.1, c.2.2.1, ih c.2.2.2⟩
theorem calls_solve {t : Tree S (Q ⊕ M) (Two R RM) α} {n} (c : Law.Calls (Sum.elim o fun _ => false) t.skel n) :
    Law.Calls o (solve π t).skel n := by
  induction t generalizing n with
  | ret => trivial
  | draw p k ih => exact fun b hb => ih b (c b hb)
  | ask x k ih =>
    rcases x with x | m
    · exact ⟨c.1, fun r => ih r (c.2 r)⟩
    · exact ih _ (c.2 _)
  | act m op k ih => exact fun b hb => ih b (c b hb)
  | layer l f k ih => exact ih c
theorem serve_onward (h : (x : Q) → σ → Prog G RG (R x × σ)) (p : Prog (Q ⊕ M) (Two R RM) α) (s) :
    (p.serve (onward h) s).via (solving π) = (p.via (solving π)).serve h s := by
  rw [via_serve, serve_via]
  congr 1; funext c s
  rcases c with x | m
  · exact (left_solving π _).trans (bind_pure (h x s)).symm
  · rfl
theorem shadow_then (p : Prog Q R β) (k : β → Tree S Q R α) (ψ) : (after p k).shadow ψ = p >>= fun b => (k b).shadow ψ := by
  induction p with
  | ret => rfl
  | draw q f ih => exact congrArg _ (funext ih)
  | ask x f ih => exact congrArg _ (funext ih)
theorem via_every (f : S.X → Prog Q R S.V) (g : (x : Q) → Prog G RG (R x)) : (every f).via g = every fun x => (f x).via g := by
  simp only [every, via_map, via_each]
variable {h : (x : Q) → σ → Prog G RG (R x × σ)} {guess : σ → Q → Option β} {check : β → Prog G RG Bool}
theorem guessed_solving {f : Prog (Q ⊕ M) (Two R RM) S.V} (u : Law.Plain (Sum.elim o all) f 1) (s) :
    guessed (fun s => Sum.elim (guess s) fun _ => none) s f = guessed guess s (f.via (solving π)) := by
  rcases f with _ | _ | ⟨x | m, k⟩
  · rfl
  · exact u.elim
  · rfl
  · have := u.2.2 (π m)
    show none = guessed guess s ((k (π m)).via (solving π))
    rcases e : k (π m) with _ | _ | _ <;> rw [e] at this
    exacts [rfl, this.elim, absurd this.2.1 (by simp)]
theorem elim_solving (g : Option β) : (g.elim (pure false) fun g => (left (check g) : Prog _ (Two RG RM) _)).via (solving π) =
    g.elim (pure false) check := by cases g; exacts [rfl, left_solving π _]
theorem same_then (p : Prog G RG α) {f f' : α → Prog G RG γ} (e : ∀ a, Same (f a) (f' a)) : Same (p >>= f) (p >>= f') := fun _ m s => by
  rw [lawWith_seq, lawWith_seq]; exact congrArg _ (funext fun r => e r.1 _ m r.2)
theorem same_drawn (p : PMF α) {f f' : α → Prog G RG γ} (e : ∀ a ∈ p.support, Same (f a) (f' a)) : Same (.draw p f) (.draw p f') :=
  fun _ m s => ext_mean fun φ => by
    simp only [lawWith, Common.mean_bind]; exact mean_congr _ fun a ha => congrArg (Common.mean · φ) (e a ha _ m s)
theorem watching_solve {t : Tree S (Q ⊕ M) (Two R RM) α} {c q d k} (u : t.Caps c (Law.Plain (Sum.elim o all) · 1) q d k) (s ψ) :
    Same (((watching (onward h) (fun s => Sum.elim (guess s) fun _ => none) (fun g => left (check g)) t s).shadow ψ).via (solving π))
      ((watching h guess check (solve π t) s).shadow ψ) := by
  induction t generalizing q d k s ψ with
  | ret => exact fun _ _ _ => rfl
  | draw p f ih => exact same_drawn p fun b hb => ih b (u b hb) s ψ
  | ask x f ih =>
    rcases x with x | m
    · simp only [watching, solve, shadow_then, via_bind, Sum.elim_inl, elim_solving]
      refine same_then _ fun b => ?_
      split
      · exact fun _ _ _ => rfl
      · simp only [shadow_then, via_bind, onward, left_solving]
        exact same_then _ fun r => ih _ (u.2 _) _ _
    · exact ih _ (u.2 _) s ψ
  | act m op f ih => exact same_drawn _ fun i _ => ih i (u.2 i) _ _
  | layer l f t ih =>
    simp only [watching, solve, Tree.shadow, via_bind, via_every, via_map, elim_solving, guessed_solving π (u.1 _)]
    refine same_then _ fun v => same_drawn _ fun i _ => ?_
    simp only [via_bind, via_every, via_map, elim_solving]
    refine same_then _ fun v => ?_
    fin_cases i
    · simp only [Tree.shadow, via_bind, via_every, via_map, serve_onward]
      exact same_then _ fun v => ih u.2.2.2 _ _
    · exact fun _ _ _ => rfl
    · exact fun _ _ _ => rfl
end Vrf.Symmetric
