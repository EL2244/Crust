import Vrf.Core.Proof.PinsBase
import Vrf.Core.Statement.PinsSteps
/-! # Pins for all systems -/
noncomputable section
namespace Vrf.Core.Pins
open Classical Common Quantum Vrf.Core.System
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type}

theorem fixed_then (g : (x : Q) → R x) (p : Prog Q R α) (f : α → Prog Q R β) :
    fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact ih _
theorem fixed_through (g : (x : Q') → R' x) (f : (x : Q) → R x) (h : (x : Q) → Prog Q' R' (R x)) (e : ∀ x, fixed g (h x) = .pure (f x))
    (p : Prog Q R α) : fixed g (p.via h) = fixed f p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x k ih => exact (fixed_then g (h x) _).trans (by rw [e, PMF.pure_bind]; exact ih _)
theorem mass_eq (E : Env Q R) (p : PMF α) (P : α → Prop) : E.Pr (sample p >>= fun a => pure (P a)) = mass p {a | P a} := by
  rw [Env.Pr, E.law_sample_seq, ← mean_ind_true, Core.mass, ← mean_ind]; simp [Env.law_pure]
theorem masses : Masses := by
  refine ⟨fun α p => ⟨fun T => (mass_eq _ p (· ∈ T)).symm, fun ε => ?_⟩,
    fun Q Q' R R' E E' => ⟨fun Ω α ω g p => ?_, fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩⟩
  · simp [Spread, Core.mass, PMF.toOuterMeasure_apply_singleton]
  · refine congrArg ω.bind (funext fun w => ?_)
    induction p with
    | ret a => exact PMF.pure_map _ _
    | draw l k ih => simp only [lawWith, fixed, PMF.map_bind, ih]
    | ask x k ih => simp only [lawWith, fixed, table, PMF.pure_bind] at *; exact ih _
theorem logs : Logs := by
  intro Q R S l h e
  have o (a) (h : List (S.Act × Bool)) : Opened (a :: h) e ↔ S.opens (a :: h) e ∨ Opened h e := by
    simp [Opened, List.suffix_cons_iff, or_and_right, exists_or]
  refine ⟨⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, ⟨by simp [Opened], fun a => o a h⟩,
    ⟨by simp [Fresh, acts, Opened], fun e' r => ?_, fun a r => ?_, fun p r => ?_⟩, fun c => ?_, fun c => ?_⟩
  · refine ⟨fun f => ⟨fun u => f.2 r (u ▸ List.mem_cons_self), f.1, fun r m => f.2 r (List.mem_cons_of_mem _ m)⟩,
      fun f => ⟨f.2.1, fun r m => ?_⟩⟩
    rcases List.mem_cons.1 m with u | u
    · cases u; exact f.1 rfl
    · exact f.2.2 r u
  · refine (and_congr (not_congr (o _ _)) (b := _) (d := ∀ r, ⟨.output e, r⟩ ∉ l) (by simp)).trans ?_
    rw [not_or, and_assoc]; rfl
  · exact and_congr .rfl (by simp)
  · rcases c with _ | _ | _ | _ <;> simp [mark]
  · rcases c with _ | (_ | _ | _) | _ <;> simp [markTest]
theorem realSteps : RealSteps := fun _ _ _ _ =>
  ⟨fun E _ _ => congrArg E.Pr (bind_map_left _ _ _), fun E _ => congrArg E.Pr (bind_map_left _ _ _), fun _ _ _ =>
    ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩⟩
theorem guesses : Guesses := by
  intro Q R S k s o h
  refine ⟨fun n g l => ?_, fun l => ?_⟩
  · simp only [System.predicts, h, map_pure, anyOf_pure]
    refine congrArg pure (propext ⟨fun ⟨⟨e, y⟩, m, f, v⟩ => ?_, fun ⟨i, hi, e, y, m, v, f⟩ => ⟨(e, y), ?_, f, v⟩⟩)
    · obtain ⟨i, m⟩ := List.mem_iff_getElem?.1 m
      rw [List.getElem?_take] at m
      split_ifs at m with hi
      exact ⟨i, hi, e, y, m, v, f⟩
    · exact List.mem_iff_getElem?.2 ⟨i, by rw [List.getElem?_take, if_pos hi, m]⟩
  · refine (congrArg (anyOf _) (funext fun t => ?_)).trans ((anyOf_pure l.tails
      fun t => ∃ e y l', t = ⟨.act (.inr (e, y)), ()⟩ :: l' ∧ o e = some y ∧ Fresh l' e).trans (congrArg pure (propext ?_)))
    · rcases t with _ | ⟨⟨_ | (a | ⟨e, y⟩) | _, r⟩, t⟩
      any_goals exact congrArg pure (propext ⟨False.elim, fun ⟨_, _, _, u, _⟩ => by cases u⟩)
      refine (congrArg (_ <$> ·) (h e)).trans ((map_pure _ _).trans (congrArg pure
        (propext ⟨fun u => ⟨e, y, t, rfl, u.2, u.1⟩, fun ⟨_, _, _, u, v⟩ => ?_⟩)))
      cases u; exact v.symm
    · exact ⟨fun ⟨_, m, e, y, l', u, v⟩ => ⟨e, y, l', u ▸ (List.mem_tails _ _).1 m, v⟩,
        fun ⟨e, y, l', m, v⟩ => ⟨_, (List.mem_tails _ _).2 m, e, y, l', rfl, v⟩⟩
theorem testSteps : TestSteps := by
  refine fun Q R S μ => ⟨fun b A => bind_map_left _ _ _, fun _ _ => sub_add_cancel _ _, fun s C d => ⟨fun _ _ => rfl, fun e => ⟨?_, ?_⟩⟩⟩
  · exact bind_congr fun y => if_pos (.inl rfl)
  · refine bind_congr fun y => ?_
    cases y with
    | none => exact if_pos (.inr rfl)
    | some y =>
      refine (if_neg (by simp)).trans ?_
      cases h : d e with
      | some u => simp only [h, Option.elim, map_pure]; rw [← h, Function.update_eq_self]
      | none =>
        simp only [h, Option.elim, ← bind_pure_comp]
        refine bind_congr fun u => ?_
        congr 5; funext e'; rw [Function.update_apply]
theorem idealSteps : IdealSteps := by
  intro Q R S M μ G
  refine ⟨fun α l g p => fixed_through _ _ _ (fun x => ?_) p, ⟨fun _ => rfl, fun _ => rfl⟩, fun A => congrArg (aside _) (bind_map_left _ _ _),
    fun t l => ⟨fun _ => rfl, fun e => bind_congr fun b => by cases b <;> rfl, fun _ => rfl, fun _ => rfl⟩,
    fun E A => (abs_sub_comm _ _).trans (max_sub_min_eq_abs _ _).symm, fun k => ?_⟩
  · rcases x with (x | z) | e
    exacts [rfl, rfl, by dsimp only; split_ifs <;> rfl]
  · refine forall₂_congr fun c s => imp_congr_left ?_
    rcases c with _ | _ | _ | _ <;> simp [mark]
theorem leaves_iff {P P' : α → Prop} (h : ∀ a, P a ↔ P' a) (p : Prog Q R α) : Leaves P p ↔ Leaves P' p := by
  rw [funext fun a => propext (h a)]
theorem word : Word := fun _ _ _ M =>
  ⟨fun a t => (leaves_iff (fun _ => leaves_iff (fun _ => Bool.eq_iff_iff) _) _).1 (M.keeps a t),
    fun _ _ h => ⟨fun a t => (leaves_iff (fun _ => leaves_iff (fun _ => Bool.eq_iff_iff) _) _).2 (h a t), rfl⟩⟩
theorem derived : Derived := by
  refine fun Q J Y En R S => ⟨fun V g j v => ?_, fun _ _ => ⟨rfl, rfl, fun _ _ => .rfl, fun _ _ => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, fun k e y s o h => congrArg (_ <$> ·) h⟩, rfl, rfl, rfl, fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl,
    fun l l' h => congrArg S.opens ?_⟩
  · have side {α : Type} (p : Prog Q R α) : fixed g (left p) = fixed (fun x => g (.inl x)) p := fixed_through _ _ _ (fun _ => rfl) p
    intro f
    rw [outer, fixed_then, side]
    refine congrArg _ (funext fun v => ?_)
    cases v with
    | none => rfl
    | some v => exact (fixed_then _ _ _).trans (by rw [side]; rfl)
  · induction l' generalizing l with
    | nil => cases l <;> simp_all
    | cons a t ih =>
      rcases a with ⟨a | a, b⟩
      · cases l with
        | nil => simp at h
        | cons c l =>
          simp only [List.filter_cons, Sum.isLeft_inl, if_true, List.map_cons, List.cons.injEq] at h
          obtain ⟨u, h⟩ := h
          cases u
          exact congrArg _ (ih l h)
      · exact ih l h
end Vrf.Core.Pins
