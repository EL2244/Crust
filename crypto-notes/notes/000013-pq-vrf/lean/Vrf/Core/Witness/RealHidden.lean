import Vrf.Core.Witness.RealParts
/-! # Replicated sharing: δ, pseudorandomness and prediction -/
noncomputable section
namespace Vrf.Core.Table
open Classical Common Function Pins Common.Hop Vrf.Qrom
open Quantum (Attacker)
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {n t N : ℕ} {K C Y X : Type} [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y] [Fintype X]
variable [AddCommGroup Y] [NeZero n] [Nonempty (Fin N)] {Λ : Layout n t N X}
variable (c : Fin N → C) (T : Fin 1 × Fin N → Y) (g : (z : Point N K C) → Answer N K C Y z) (s : Fin N → K)
def dealt (l : Acts K C Y Λ) : (quorums K C Y Λ).Pub × (quorums K C Y Λ).σ :=
  (c, ⟨fun i => (c, part (Λ.holds i) s), (c, s), l.map (·.1), {i | (.corrupt i, true) ∈ l}⟩)
theorem share_bare (x) (l : Acts K C Y Λ) : fixed (tiedAll c T g s) ((quorums K C Y Λ).bare.host x (dealt c s l)) =
    .pure (((shareFace Λ c (Λ.sums fun y => T (0, y))).world c T g true s x l).1,
      dealt c s ((shareFace Λ c (Λ.sums fun y => T (0, y))).world c T g true s x l).2) := by
  have st {a b w c u v} (e : a = b) (e' : u = v) : (⟨a, w, c, u⟩ : (shared K C Y Λ).State) = ⟨b, w, c, v⟩ := e ▸ e' ▸ rfl
  rcases x with z | ⟨k, x⟩ | (⟨i, r⟩ | r | ⟨i, x⟩ | i) | p
  · change PMF.pure _ = _; simp [Face.world, orc]; rfl
  · have held : (dealt c s l).2.Held k ↔ k = c ∧ ∃ i, (MemberAct.corrupt i, true) ∉ l :=
      ⟨fun ⟨i, u, e⟩ => ⟨(Option.some.inj e).symm, i, u⟩, fun ⟨e, i, u⟩ => ⟨i, u, congrArg some e.symm⟩⟩
    simp only [System.bare, Face.world, shareFace, held]
    split_ifs with u
    · obtain rfl := u.1
      have H : Holds (tiedAll k T g s) (· = some (Λ.sums (fun y => T (0, y)) x)) ((sharedRules K C Y Λ).truth (dealt k s l).2 k x) :=
        sum_at fun y _ => .plain (fun _ => trivial) (by change some (tiedAll k T g s (.inr ((k, y), s y))) = _; simp [orc, tied])
      have nd : NoDraw ((sharedRules K C Y Λ).truth (dealt k s l).2 k x) :=
        noDraw_map _ (noDraw_each fun y => by split; exacts [fun _ => trivial, trivial])
      rw [fixed_eval _ (noDraw_map _ nd), eval_map, show Hop.eval _ _ = _ from H _ (by rw [fixed_eval _ nd]; exact (PMF.mem_support_pure_iff _ _).2 rfl)]
    · rfl
  · exact congrArg PMF.pure (Prod.ext rfl (Prod.ext rfl (st (update_eq_self ..) (by ext j; simp [dealt, Face.world, shareFace]))))
  · exact congrArg PMF.pure (Prod.ext rfl (Prod.ext rfl (st rfl (by ext j; simp [dealt, Face.world, shareFace]))))
  · refine congrArg PMF.pure (Prod.ext (congrArg (fun v => (some v, ())) (funext fun y => ?_))
      (Prod.ext rfl (st (update_eq_self ..) (by ext j; simp [dealt, Face.world, shareFace]))))
    simp only [part, dealt]; split_ifs <;> simp_all [shareFace]
  · simp only [System.bare, if_true]
    exact congrArg PMF.pure (Prod.ext rfl (Prod.ext rfl (st rfl (by ext j; simp [dealt, Face.world, shareFace]))))
  · exact p.elim
theorem opened_of {l : Acts K C Y Λ} {k x} (h : ∀ y, Λ.inp y = x → Λ.shown l y) : (quorums K C Y Λ).Opened l (k, x) :=
  ⟨l, List.suffix_rfl, (Λ.quorum x _).2 fun y e => let ⟨i, u, m⟩ := h y e; ⟨i, m.imp id fun m => ⟨x, e ▸ m, .inl rfl⟩, u⟩⟩
theorem share_ideal_at (ht : 0 < t) (u : Empty → Unit) (O : (Fin N → C) × X → Y) (m) (x) (l : Acts K C Y Λ) :
    fixed g ((mh (sharedSim K C Y Λ) (fun _ => unif Y) x ((((c, s), m), l), l)).via (fixer (join u O))) =
      .pure ((late Λ c (fun x => O (c, x)) g s m x l).1, (((c, s), m), (late Λ c (fun x => O (c, x)) g s m x l).2),
        (late Λ c (fun x => O (c, x)) g s m x l).2) := by
  rcases x with z | e | (⟨i, r⟩ | r | ⟨i, x⟩ | i) | p
  · simp only [mh_inl, late, Face.world, orc]
    cases tied N K C Y (c, s) z with
    | none => rfl
    | some w =>
      simp only [Option.elim_some]
      by_cases o : Λ.shown l w.1
      · rw [if_neg (not_not.2 o), if_pos (Or.inr o : false = true ∨ (shareFace Λ c fun x => O (c, x)).shown l w.1), parts, Layout.fill]
        by_cases e : w.1 = Λ.last (Λ.inp w.1) l
        · have := opened_of (k := c) ((last_spec ht (Λ.inp w.1) l).2 (e ▸ o))
          rw [if_pos e, if_pos e]
          change fixed g (Prog.via _ (_ <$> Prog.bind (if (quorums K C Y Λ).Opened l (c, Λ.inp w.1) then _ else _) _)) = _
          erw [if_pos this]; rfl
        · rw [if_neg e, if_neg e]; rfl
      · rw [if_pos o, if_neg (show ¬ (false = true ∨ (shareFace Λ c fun x => O (c, x)).shown l w.1) from fun u => u.elim nofun o)]; rfl
  · rw [mh_output]
    simp only [late, Face.world, shareFace]
    split_ifs with a
    · obtain ⟨k, x⟩ := e; obtain rfl : k = c := a.1
      simp [System.Sim.under, a.2]; exact PMF.pure_bind ..
    · simp [System.Sim.under, a]; exact PMF.pure_bind ..
  · rfl
  · rfl
  · rfl
  · rfl
  · exact p.elim
theorem share_real (A : (quorums K C Y Λ).Player Prop) : (rom N K C Y).law ((quorums K C Y Λ).bare.run A ()) True =
    allOf fun c T g => mean (unif _) fun s => (shareFace Λ c (Λ.sums fun y => T (0, y))).val c T g true s (A c) [] := by
  simp only [Quantum.Code.run, System.bare, bind_map_left]
  refine (keyed _).trans ?_
  congr 1; funext c T g; congr 1; funext s
  rw [← mean_ind_true, fixed_seq, mean_bind]
  have := fixed_serve _ (dealt c s) (share_bare c T g s) (A c) []
  simp only [dealt, List.map_nil, List.not_mem_nil, Set.ofPred_false] at this
  exact (this _).trans (mean_congr _ fun _ _ => mean_pure ..)
theorem share_ideal (ht : 0 < t) (A : (quorums K C Y Λ).Player Prop) :
    (rom N K C Y).law (((sharedSim K C Y Λ).game fun _ => unif Y).run A ()) True =
    allOf fun c T g => mean (unif _) fun s => (shareFace Λ c (Λ.sums fun y => T (0, y))).val c T g false s (A c) [] := by
  have r : Redraw (nu (sharedSim K C Y Λ) fun _ => unif Y) ((unif (Empty → Unit)).bind fun u => (unif ((Fin N → C) × X → Y)).map (join u)) :=
    @redraw_join _ _ Unit _ _ _ inferInstance _ _ _ _ (fun e => Empty.elim e) fun _ => rfl
  have e (g u O) : fixed g (((sharedSim K C Y Λ).under [] (sharedSim K C Y Λ).start >>= fun y =>
      Prod.fst <$> (A y.1).serve (mh _ fun _ => unif Y) (y.2, [])).via (fixer (join u O))) True =
      mean (unif _) fun c => mean (unif _) fun s => mean (unif _) fun m => lateVal Λ c (fun x => O (c, x)) g s m (A c) [] := by
    rw [← mean_ind_true, ← mean_unif_prod fun t : (Fin N → C) × (Fin N → K) => mean (unif _) fun m => lateVal Λ t.1 (fun x => O (t.1, x)) g t.2 m (A t.1) [],
      ← mean_unif_prod fun t : ((Fin N → C) × (Fin N → K)) × (Fin N → Y) => lateVal Λ t.1.1 (fun x => O (t.1.1, x)) g t.1.2 t.2 (A t.1.1) []]
    refine (mean_bind ..).trans (mean_congr _ fun t _ => ?_)
    change mean (fixed g ((Prod.fst <$> (A t.1.1).serve _ ((t, []), [])).via _)) _ = _
    rw [Hop.via_map, Hop.via_serve, ← bind_pure_comp, fixed_seq, mean_bind]
    exact (fixed_serve _ (fun l => ((t, l), l)) (share_ideal_at t.1.1 g t.1.2 ht u O t.2) _ [] _).trans (mean_congr _ fun _ _ => mean_pure ..)
  rw [game_run, rom_whole, allOf, mean_comm (unif (Fin N → C))]
  refine mean_congr _ fun h _ => .trans (mean_congr _ fun h' _ => (fixed_aside r _ _).trans ?_)
    ((mean_comm ..).trans (mean_congr _ fun c _ => mean_comm ..))
  refine (mean_bind ..).trans ((mean_congr _ fun u _ => (mean_map ..).trans (mean_congr _ fun T _ => e (join h h') u T)).trans ?_)
  refine (mean_const ..).trans ((mean_comm ..).trans (mean_congr _ fun c _ => (mean_comm ..).trans (.trans ?_ (mean_comm ..))))
  exact mean_congr _ fun s _ => (resampled c (join h h') s ht _).symm
theorem share_still : (sharedSim K C Y Λ).Still (fun _ => unif Y) 1 := by
  rintro (z | _ | _ | p) s hx
  · refine ⟨_, ?_, (mh_inl ..).trans ((congrArg _ (Hop.via_map ..)).trans (Functor.map_map ..))⟩
    cases tied N K C Y s.1.1.1 z with
    | none => exact ⟨rfl, one_pos, fun _ => trivial⟩
    | some u =>
      simp only [Option.elim_some]
      split_ifs
      · change Law.Plain _ (Prog.bind (if (quorums K C Y Λ).Opened s.2 (s.1.1.1.1, Λ.inp u.1) then _ else _) _) 1
        by_cases o : (quorums K C Y Λ).Opened s.2 (s.1.1.1.1, Λ.inp u.1)
        · erw [if_pos o]; exact ⟨rfl, one_pos, fun _ => trivial⟩
        · erw [if_neg o]; trivial
      · trivial
      · exact ⟨rfl, one_pos, fun _ => trivial⟩
  · cases hx
  · cases hx
  · exact p.elim
theorem share_delta (ht : 0 < t) {A : Attacker _ _ _ Prop} {q d h : ℕ} (hA : A.Caps Sum.isLeft 1 q d h) :
    (sharedSim K C Y Λ).delta (rom N K C Y) (fun _ => unif Y) A.shadow ≤ √(work q d h / Fintype.card K) :=
  close [] (fun c T => shareFace Λ c (Λ.sums fun y => T (0, y))) A.shadow
    (fun _ => (enters _ _ _ _ A _ _ _ _ _ hA).1 _ _ _ (fun _ => id) fun _ => id) (share_real _) (share_ideal ht _)
theorem sharedHidden (ht : 0 < t) : SharedHidden K C Y Λ := ⟨share_still, fun q d h => ⟨fun _ => share_delta ht,
  of_delta (sharedSim K C Y Λ) (rom N K C Y) (e := fun h => √(work q d h / Fintype.card K)) (fun _ _ => share_delta ht) h⟩⟩
end Vrf.Core.Table
