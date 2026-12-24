import Vrf.Symmetric.AesMode.Proof.Game
import Vrf.Symmetric.AesMode.Statement.Keyed
/-! # An early guess that a later request confirms was the value -/
noncomputable section
namespace Vrf.Symmetric.AesMode
open Classical Common Vrf.Core Setting
open AesSum (transfer_one fixed_anyOf)
attribute [-instance] instDecidableEqSum
variable {C : Setting} {g : C.PK × C.In → C.A × C.X} {E : C.Key → Equiv.Perm C.X} {α : Type}

theorem log_true (pk : C.PK) (k : C.X) (p : Prog C.Msg C.Rep α) (l : C.Sys.Log)
    (h : ∀ x y, ⟨.output x, some y⟩ ∈ l → val g pk (k, E) x = y) : ∀ r ∈ (fixed (tables g E) (p.serve C.Sys.host (pk, k, l))).support,
      r.2.1 = pk ∧ r.2.2.1 = k ∧ ∀ x y, ⟨.output x, some y⟩ ∈ r.2.2.2 → val g pk (k, E) x = y := by
  induction p generalizing l with
  | ret a => intro r hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨rfl, rfl, h⟩
  | draw d f ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b l h r hr
  | ask c f ih =>
    rcases c with (c | z) | (x | (a | z) | p)
    · exact ih _ l h
    · exact ih _ l h
    · refine ih _ (⟨.output x, some (val g pk (k, E) x)⟩ :: l) fun x' y m => ?_
      rcases List.mem_cons.1 m with e | m
      exacts [by cases e; rfl, h _ _ m]
    · exact a.elim
    · refine ih _ (⟨.act (.inr z), ()⟩ :: l) fun x' y m => ?_
      rcases List.mem_cons.1 m with e | m
      · cases e
      · exact h _ _ m
    · exact p.elim
theorem inFrame_holds : InFrame := by
  intro C B
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [← mean_ind_true, ← mean_ind_true]
  refine (transfer_one _ _ _ _ _ _ _ 0 fun E g => ?_).trans (add_zero _).le
  refine le_trans ((mean_bind _ _ _).le.trans (mean_mono _ fun k _ => (mean_bind _ _ _).le.trans
    ((mean_mono _ fun s _ => ?_).trans (mean_bind _ _ _).ge))) ((mean_bind _ _ _).ge.trans (add_zero _).ge)
  show mean (fixed (tables g E) ((B (s, keyOf (k, E) s)).serve C.Sys.host ((s, keyOf (k, E) s), k, []) >>= fun r =>
    C.keyed.lists r.1 r.2)) ind ≤ mean (fixed (tables g E) ((B (s, keyOf (k, E) s)).serve C.Sys.host ((s, keyOf (k, E) s), k, []) >>=
      fun r => C.lists r.1 r.2)) ind
  rw [Hop.fixed_bind, Hop.fixed_bind, mean_bind, mean_bind]
  refine mean_mono _ fun r hr => ?_
  obtain ⟨w, pk, k', l⟩ := r
  obtain ⟨e, e', h⟩ := log_true _ _ _ _ (fun _ _ m => by cases m) _ hr
  obtain rfl : pk = _ := e
  obtain rfl : k = k' := e'.symm
  rw [lists, Hop.fixed_map, System.foretells, fixed_anyOf (F := fun L : C.Sys.Log => ∃ x y, ∃ L' : C.Sys.Log,
    L = ⟨.act (.inr (x, y)), ()⟩ :: L' ∧ System.Fresh L' x ∧ val g (s, keyOf (k, E) s) (k, E) x = y), mean_map, mean_pure]
  · exact (mean_pure _ _).le.trans (ind_mono (Or.imp_right fun ⟨x, y, l', sf, fr, m⟩ =>
      ⟨_, (List.mem_tails _ _).2 sf, x, y, l', rfl, fr, h _ _ m⟩))
  · rintro (_ | ⟨⟨x | (a | ⟨x, y⟩) | p, r⟩, L⟩)
    · exact congrArg PMF.pure (by simp)
    · exact congrArg PMF.pure (by simp)
    · exact a.elim
    · refine congrArg PMF.pure (propext ⟨fun h => ⟨x, y, L, rfl, h.1, Option.some.inj h.2⟩, ?_⟩)
      rintro ⟨_, _, _, ⟨⟩, h⟩; exact ⟨h.1, congrArg _ h.2⟩
    · exact p.elim
end Vrf.Symmetric.AesMode
