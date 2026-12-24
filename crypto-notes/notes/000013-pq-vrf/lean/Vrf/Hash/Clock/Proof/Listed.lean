import Vrf.Hash.Clock.Proof.Bridge
/-! The roots in the public key. -/
noncomputable section
namespace Vrf.Hash.Clock
open Classical Common Function
variable {Q α β : Type} {R : Q → Type}

theorem leaves_bind {p : Prog Q R α} {f : α → Prog Q R β} {P : α → Prop} {E : β → Prop} (h : Leaves P p)
    (k : ∀ a, P a → Leaves E (f a)) : Leaves E (p >>= f) := by
  induction p with
  | ret a => exact k a h
  | draw _ _ ih | ask _ _ ih => exact fun b => ih b (h b)
theorem leaves_map {p : Prog Q R α} {f : α → β} {E : β → Prop} (k : ∀ a, E (f a)) : Leaves E (f <$> p) := by
  induction p with
  | ret a => exact k a
  | draw _ _ ih | ask _ _ ih => exact ih
theorem leaves_true (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret => trivial
  | draw _ _ ih | ask _ _ ih => exact ih
theorem fromRule : FromRule := fun s X Msg Pk Aux _ _ e other pk off A v hv => by
  refine (forges_eq _ A).trans_le ?_
  refine le_trans (Env.pr_mono_map _ _ fun r hr w => ⟨?_, w.2⟩)
    (right_le (e := e) (T := .listed other pk) (fun _ => Prog.Calls.map off) (fun _ _ _ => congrArg Prod.snd) A v hv)
  let T : Mount s X Msg _ := .listed other pk
  have : Leaves (fun v => v.2.2.2 = true → v.Right) (full e T A) := by
    refine leaves_bind (P := fun y => y.2.pub.1.2 = y.2.pub.2) ?_ fun y hy => leaves_bind (P := fun r => r.2.pub = y.2.pub) ?_ ?_
    · simp only [first', Evolving.game, _root_.map_bind, bind_map_left, map_pure, T]
      exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => rfl
    · generalize A y.1 = a; generalize y.2 = u
      induction a generalizing u with
      | ret => rfl
      | draw _ _ ih => exact fun b => ih b u
      | ask x k ih =>
        refine leaves_bind (p := host' e T x u) (P := fun r => r.2.pub = u.pub) ?_ fun r h => h ▸ ih r.1 r.2
        rcases x with x | m | _ | _ <;> simp only [host', Evolving.game, Evolving.answer] <;> (try split_ifs) <;>
          first | rfl | exact leaves_map fun _ => by (try split_ifs) <;> rfl
    · rintro ⟨f, u⟩ h
      refine leaves_bind (leaves_true _) ?_
      rintro (_ | x) -
      · exact fun h => by cases h
      · exact fun k => congrArg some ((of_decide_eq_true k).symm.trans (congrFun (h ▸ hy : u.pub.1.2 = u.pub.2) _))
  obtain ⟨t, -, hr⟩ := PMF.mem_support_bind_iff _ _ _ |>.1 hr
  obtain ⟨r', h', rfl⟩ := PMF.mem_support_map_iff _ _ _ |>.1 hr
  exact lawWith_leaves this t r' h' w.1
end Vrf.Hash.Clock
