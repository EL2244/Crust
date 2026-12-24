import Common.Tools.Same
import Common.Hops.Proof.LawVia
/-! # Private cells that are read once are fresh draws, and hosts that act alike on a fixed table -/
noncomputable section
namespace Vrf.ReadOnce
open Classical Common Function
variable {Q Q' Z α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-- Each path reads no cell of S and no cell twice, and ends in post with the cells read by then. -/
def Once (post : α → Set Z → Prop) : Prog (Q ⊕ Z) (Two R V) α → Set Z → Prop
  | .ret a, S => post a S
  | .draw _ k, S => ∀ b, Once post (k b) S
  | .ask (.inl _) k, S => ∀ r, Once post (k r) S
  | .ask (.inr z) k, S => z ∉ S ∧ ∀ r, Once post (k r) (insert z S)
/-- The program reads no cell. -/
def Free : Prog (Q ⊕ Z) (Two R V) α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Free (k b)
  | .ask (.inl _) k => ∀ r, Free (k r)
  | .ask (.inr _) _ => False
variable {post post' : α → Set Z → Prop} {p : Prog (Q ⊕ Z) (Two R V) α} {S : Set Z}
theorem Once.bind {post : β → Set Z → Prop} {f : α → Prog (Q ⊕ Z) (Two R V) β}
    (h : Once (fun a S => Once post (f a) S) p S) : Once post (p >>= f) S := by
  induction p generalizing S with
  | ret a => exact h
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => cases x with
    | inl x => exact fun r => ih r (h r)
    | inr z => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Once.mono (h : Once post p S) (i : ∀ a S, post a S → post' a S) : Once post' p S := by
  induction p generalizing S with
  | ret a => exact i _ _ h
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => cases x with
    | inl x => exact fun r => ih r (h r)
    | inr z => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Once.map {post : β → Set Z → Prop} {f : α → β} (h : Once (fun a S => post (f a) S) p S) : Once post (f <$> p) S :=
  Once.bind (f := fun a => pure (f a)) h
theorem Free.once (h : Free p) (e : ∀ a, post a S) : Once post p S := by
  induction p with
  | ret a => exact e a
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => cases x with
    | inl x => exact fun r => ih r (h r)
    | inr z => exact h.elim
theorem free_left (p : Prog Q R α) : Free (V := V) (p.via fun x => call (R := Two R V) (.inl x)) := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact ih
  | ask x k ih => exact ih
theorem Once.serve {h : (x : Q') → σ → Prog (Q ⊕ Z) (Two R V) (R' x × σ)} {I : σ → Set Z → Prop}
    (e : ∀ x s S, I s S → Once (fun r S => I r.2 S) (h x s) S) (p : Prog Q' R' α) {s : σ} (i : I s S) :
    Once (fun r S => I r.2 S) (p.serve h s) S := by
  induction p generalizing s S with
  | ret a => exact i
  | draw d k ih => exact fun b => ih b i
  | ask x k ih => exact Once.bind ((e x s S i).mono fun r S i => ih r.1 i)

/-- Each read of a cell becomes a draw. -/
def drawn (ν : (z : Z) → PMF (V z)) : (c : Q ⊕ Z) → Prog Q R (Two R V c) | .inl x => call x | .inr z => sample (ν z)
theorem Once.kept (ν : (z : Z) → PMF (V z)) (h : Once post p S) {T : Tab V} (hT : ∀ z, z ∉ S → T z = none) :
    (Prod.fst <$> p.serve (keeps ν) T).Same (p.via (drawn ν)) := by
  induction p generalizing S T with
  | ret a => exact .refl _
  | draw d k ih => exact .right (sample d) fun b => ih b (h b) hT
  | ask x k ih => cases x with
    | inl x => exact .right (call x) fun r => ih r (h r) hT
    | inr z =>
      have e : keeps (V := R) ν (.inr z) T = (fun v => (v, update T z (some v))) <$> sample (ν z) := by
        simp only [keeps, hT z h.1]
      simp only [Prog.serve, e]
      exact .right (sample (ν z)) fun r => ih r (h.2 r) fun y hy => by
        rw [Set.mem_insert_iff, not_or] at hy
        exact (update_of_ne hy.1 ..).trans (hT y hy.2)
/-- **Cells read once are fresh draws.** -/
theorem Once.aside (ν : (z : Z) → PMF (V z)) (h : Once post p ∅) : (aside ν p).Same (p.via (drawn ν)) :=
  h.kept ν fun _ _ => rfl

/-- Hosts that give the same sure answers from related states show the same run. -/
theorem fixed_serve (g : (x : Q) → R x) {h : (x : Q') → σ → Prog Q R (R' x × σ)} {h' : (x : Q') → τ → Prog Q R (R' x × τ)}
    {I : σ → τ → Prop} (e : ∀ x s t, I s t → ∃ r s' t', fixed g (h x s) = .pure (r, s') ∧ fixed g (h' x t) = .pure (r, t') ∧ I s' t')
    (p : Prog Q' R' α) {s : σ} {t : τ} (i : I s t) : fixed g (Prod.fst <$> p.serve h s) = fixed g (Prod.fst <$> p.serve h' t) := by
  induction p generalizing s t with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext fun b => ih b i)
  | ask x k ih =>
    obtain ⟨r, s', t', a, b, i'⟩ := e x s t i
    simp only [Prog.serve, Law.map_eq, Law.bind_assoc]
    rw [← bind_eq, ← bind_eq (h' x t), Hop.fixed_bind, Hop.fixed_bind, a, b, PMF.pure_bind, PMF.pure_bind]
    exact ih r i'
end Vrf.ReadOnce
