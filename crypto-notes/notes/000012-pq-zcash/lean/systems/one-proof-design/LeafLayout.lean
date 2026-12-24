import TowerProofs.ExportSemantics
/-! The model orders the words of the item, the fact and the note in its own way. Words have 64 bits. -/
namespace OneProof.Layout
open TowerProofs TowerField Leaf SealedCell
variable {c : Cfg} {E : Env} {Q : Qy → Prop}
/-- The prototype and the rules hash a short field a, the format's digest and the fact e. The model then reads half of each digest as the fact. -/
theorem item_order (J : Inj E Q) {a : List K} {fd e y : Dg} (i : Cfg.Is E Q c.ag (a ++ fd.l ++ e.l) y) (h : c.Item E Q y) : ObjE E Q c.r ⟨fd.c, fd.d, e.a, e.b⟩ := by
  obtain ⟨hd, e', -, j, o⟩ := h
  have z := congrArg List.reverse (J.inj j.1 i.1 rfl (j.2.symm.trans i.2))
  have n := congrArg List.length z
  match hd with
  | [] | [_] => simp [aggM, D.l] at n <;> omega
  | _ :: _ :: t =>
    simp only [aggM, D.l, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.cons.injEq] at z
    obtain ⟨-, -, z1, z2, z3, z4, -⟩ := z
    rw [← z1, ← z2, ← z3, ← z4]; exact o
/-- So such a digest is no item of the model, unless these halves are the digest of an evaluated fact. -/
theorem item_fails (J : Inj E Q) {a : List K} {fd e y : Dg} (i : Cfg.Is E Q c.ag (a ++ fd.l ++ e.l) y)
    (n : ∀ m, Q ("st", m) → ev E ("st", m) ≠ ⟨fd.c, fd.d, e.a, e.b⟩) : ¬ c.Item E Q y := fun h => by
  rcases item_order J i h with ⟨x, w, -, q, z⟩ | ⟨u, v, q, z⟩
  · exact n _ (q x.Q (by simp [EQ])) z.symm
  · exact J.nz q (.inr rfl) z
/-- The prototype's fact has the anchor after two words. It is the model's only if the anchor starts with two zero words. -/
theorem fact_order {x : EStmt} {h out : K} {rt : Dg} {r} (e : x.Q.2 = [h, out] ++ rt.l ++ r) : rt.a = 0 ∧ rt.b = 0 := by
  simp only [EStmt.Q, D.l, List.cons_append, List.nil_append, List.cons.injEq] at e
  exact ⟨e.2.2.1.symm, e.2.2.2.1.symm⟩
/-- The prototype's note has 0 and the value first. It is the model's only if the address has a zero word. The rules' note is longer. -/
theorem note_order {v v' : K} {a b p a' b' p' : Dg} : (cmM v' a' b' p' = [0, v] ++ a.l ++ b.l ++ p.l → p.c = 0) ∧ cmM v' a' b' p' ≠ [0, v, 0, 0] ++ a.l ++ b.l ++ p.l :=
  ⟨fun e => by simp only [cmM, D.l, List.cons_append, List.nil_append, List.cons.injEq] at e; exact e.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
   fun e => by simpa [cmM, D.l] using congrArg List.length e⟩
/-- A fact and its item in the prototype's order, evaluated without a collision: the item is not the model's. -/
theorem item_met (c : Cfg) (ag : c.ag = "agg") (E0 : Env) (f : List K) : let e : Dg := ⟨1, 2, 3, 4⟩; let fd : Dg := ⟨5, 6, 7, 8⟩; let y : Dg := ⟨9, 9, 9, 9⟩
    let E : Env := { E0 with H := fun d _ => if d = "st" then e else y }
    let Q : Qy → Prop := fun q => q = ("st", f) ∨ q = ("agg", [1, 0] ++ fd.l ++ e.l)
    Inj E Q ∧ Cfg.Is E Q "st" f e ∧ Cfg.Is E Q c.ag ([1, 0] ++ fd.l ++ e.l) y ∧ ¬ c.Item E Q y := by
  intro e fd y E Q
  have J : Inj E Q := ⟨by rintro _ _ (rfl | rfl) (rfl | rfl) t - <;> first | rfl | simp at t,
    by rintro _ (rfl | rfl) -; exacts [(by decide : e ≠ Z), (by decide : y ≠ Z)]⟩
  have i : Cfg.Is E Q c.ag ([1, 0] ++ fd.l ++ e.l) y := ag ▸ ⟨.inr rfl, rfl⟩
  exact ⟨J, ⟨.inl rfl, rfl⟩, i, item_fails J i fun _ _ => (by decide : e ≠ _)⟩
#print axioms item_order
#print axioms item_fails
#print axioms fact_order
#print axioms note_order
#print axioms item_met
end OneProof.Layout
