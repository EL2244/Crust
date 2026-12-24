import Vrf.Vole.Proof.Quantum.CipherClash
/-! # The points that the verifier reads in the tree -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Function
variable {Z α β : Type} {V : Z → Type} (g : (z : Z) → V z)
def trace : Prog Z V α → List Z
  | .ret _ => []
  | .draw p k => trace (k p.support_nonempty.some)
  | .ask z k => z :: trace (k (g z))
theorem trace_bind (p : Prog Z V α) (f : α → Prog Z V β) : trace g (p >>= f) = trace g p ++ trace g (f (val g p)) := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact ih _
  | ask z k ih => exact congrArg (z :: ·) (ih _)
theorem trace_map (f : α → β) (p : Prog Z V α) : trace g (f <$> p) = trace g p := (trace_bind g p _).trans (List.append_nil _)
theorem val_trace {g' : (z : Z) → V z} (p : Prog Z V α) (h : ∀ z ∈ trace g p, g' z = g z) : val g' p = val g p := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact ih _ h
  | ask z k ih => rw [val_ask, val_ask, h z List.mem_cons_self]; exact ih _ fun y m => h y (List.mem_cons_of_mem _ m)
namespace Tr
variable {P ι Seed : Type} (pt : P → Seed → Z) (X : P → Seed → Prog Z V (Seed × Seed)) (hX : ∀ p s, trace g (X p s) = [pt p s])
/-- At most n points, each of a node in l. -/
def Few (l : List P) (n : ℕ) (t : List Z) : Prop := t.length ≤ n ∧ ∀ z ∈ t, ∃ p ∈ l, ∃ s, z = pt p s
theorem Few.nil (l n) : Few pt l n [] := ⟨Nat.zero_le _, nofun⟩
theorem Few.append {l l' n n' t t'} (h : Few pt l n t) (h' : Few pt l' n' t') : Few pt (l ++ l') (n + n') (t ++ t') :=
  ⟨by rw [List.length_append]; exact Nat.add_le_add h.1 h'.1, fun z m => (List.mem_append.1 m).elim
    (fun m => let ⟨p, a, b⟩ := h.2 z m; ⟨p, List.mem_append_left _ a, b⟩) fun m => let ⟨p, a, b⟩ := h'.2 z m; ⟨p, List.mem_append_right _ a, b⟩⟩
include hX
theorem few_grow (t : Tr P ι) (s) : Few pt t.nodes t.nodes.length (trace g (t.grow X s)) := by
  induction t generalizing s with
  | leaf => exact .nil ..
  | node p l r hl hr =>
    simp only [grow, trace_bind, hX, nodes, List.cons_append, List.length_cons, List.length_append]
    have := (hl (val g (X p s)).1).append pt (hr (val g (X p s)).2)
    refine ⟨?_, fun z m => ?_⟩
    · have := this.1; simp only [List.length_append] at this; simp [trace, pure]; omega
    · simp only [List.nil_append, List.mem_cons, trace, pure, List.append_nil] at m
      rcases m with rfl | m
      · exact ⟨p, List.mem_cons_self, s, rfl⟩
      · obtain ⟨q, a, b⟩ := this.2 z m; exact ⟨q, List.mem_cons_of_mem _ a, b⟩
theorem few_regrow (hid : ι → Prop) (t : Tr P ι) (o) : Few pt t.nodes t.nodes.length (trace g (t.regrow X hid o)) := by
  induction t generalizing o with
  | leaf => exact .nil ..
  | node p l r hl hr =>
    rw [regrow]; split
    · cases o.head? with
      | none => exact .nil ..
      | some s => rw [Option.elim_some, trace_map]; exact few_grow g pt X hX _ s
    · have up {t} (h : Few pt (l.nodes ++ r.nodes) (l.nodes.length + r.nodes.length) t) : Few pt (node p l r).nodes (node p l r).nodes.length t :=
        ⟨h.1.trans (by simp [nodes]), fun z m => let ⟨q, a, b⟩ := h.2 z m; ⟨q, List.mem_cons_of_mem _ a, b⟩⟩
      rw [trace_bind]
      refine up ((hl o).append pt ?_)
      split
      · rw [trace_bind]
        split <;> simpa [trace, pure] using hr _
      · exact .nil ..
end Tr
end Vrf.Vole
