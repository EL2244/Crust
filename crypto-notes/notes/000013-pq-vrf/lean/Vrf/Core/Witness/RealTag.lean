import Vrf.Core.Witness.RealFace
/-! # The tag: δ -/
noncomputable section
namespace Vrf.Core.Table
open Classical Common Function Pins Common.Hop Vrf.Qrom
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {N : ℕ} {K C Y : Type} [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y]
variable (c : Fin N → C) (T : Fin 1 × Fin N → Y) (g : (z : Point N K C) → Answer N K C Y z) (s : Fin N → K)
abbrev owner (N : ℕ) (K C Y : Type) [Fintype K] [Nonempty K] := (tag N K C Y).system 1
def tagFace : Face N K (owner N K C Y).Ask (owner N K C Y).Reply (List Unit × List ((owner N K C Y).Act × Bool)) where
  shown l y := (owner N K C Y).Opened l.2 (0, y)
  reveals | .act (.prove _ j x _), l, y => l.1[j]?.isSome ∧ y = x | _, _, _ => False
  next | .act (.reply i r), l => (l.1 ++ [()], (.reply i r, true) :: l.2)
       | .act (.prove i j x a), l => (l.1, (.prove i j x a, l.1[j]?.isSome) :: l.2) | _, l => l
  ans | .output e, _, _ => some (T e) | .act (.reply ..), _, _ => (some (), ())
      | .act (.prove _ j x _), l, v => l.1[j]?.map fun _ => (v x, ()) | .peek p, _, _ => p.elim
  grows := by
    have up (l : List ((owner N K C Y).Act × Bool)) (a e) : (owner N K C Y).Opened l e → (owner N K C Y).Opened (a :: l) e :=
      fun ⟨l', h, o⟩ => ⟨l', h.trans (List.suffix_cons _ _), o⟩
    rintro (e | (⟨i, r⟩ | ⟨i, j, x, a⟩) | p) l y h
    · exact h.resolve_left id
    · exact up _ _ _ (h.resolve_left id)
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      refine h.elim (fun ⟨u, e⟩ => ⟨_, List.suffix_rfl, j, a, ?_⟩) (up _ _ _)
      subst e; simp [u]
    · exact p.elim
theorem tag_bare (x l) : fixed (tiedAll c T g s) ((owner N K C Y).bare.host x (fun _ => c, fun _ => (s, s, l.1))) =
    .pure (((tagFace T).world c T g true s x l).1, fun _ => c, fun _ => (s, s, ((tagFace T).world c T g true s x l).2.1)) := by
  rcases x with z | e | (⟨i, r⟩ | ⟨i, j, x, a⟩) | p
  · change PMF.pure _ = _; simp [Face.world, orc]; rfl
  · obtain ⟨i, x⟩ := e; obtain rfl : i = 0 := Subsingleton.elim _ _
    change PMF.pure (some (tiedAll c T g s (.inr ((c, x), s x))), _) = _
    simp [orc, tied, Face.world, tagFace]
  · change PMF.pure _ = _
    exact congrArg PMF.pure (Prod.ext rfl (Prod.ext rfl (funext fun i' => by obtain rfl := Subsingleton.elim i' i; exact update_self ..)))
  · simp only [System.bare, Face.world, tagFace]
    rcases hj : l.1[j]? with _ | u
    · rfl
    · change PMF.pure _ = _
      refine congrArg PMF.pure (Prod.ext (by simp [part]) (Prod.ext rfl (funext fun i' => ?_)))
      rw [Subsingleton.elim i' i]; simp only [update_self]
      exact Prod.ext rfl (Prod.ext rfl (List.ext_getElem (by simp) fun _ _ _ => rfl))
  · exact p.elim
theorem tag_ideal_at (u : Empty → Unit) (x l) :
    fixed g ((mh (tagSim N K C Y) (fun _ => unif Y) x (((c, s), l.1), l.2)).via (fixer (join u T))) =
      .pure (((tagFace T).world c T g false s x l).1, ((c, s), ((tagFace T).world c T g false s x l).2.1), ((tagFace T).world c T g false s x l).2.2) := by
  rcases x with z | e | (⟨i, r⟩ | ⟨i, j, x, a⟩) | p
  · simp only [mh_inl, Face.world, orc]
    cases tied N K C Y (c, s) z with
    | none => rfl
    | some u =>
      simp only [Option.elim_some]
      by_cases o : (tagFace (K := K) (C := C) T).shown l u.1
      · rw [if_pos (.inr o)]
        change fixed g (Prog.via _ (_ <$> Prog.bind (if System.Opened l.2 (0, u.1) then _ else _) _)) = _
        erw [if_pos o]; rfl
      · rw [if_neg (by simpa using o)]
        change fixed g (Prog.via _ (_ <$> Prog.bind (if System.Opened l.2 (0, u.1) then _ else _) _)) = _
        erw [if_neg o]; rfl
  · rfl
  · rfl
  · change PMF.pure _ = _
    simp only [Face.world, tagFace, part]
    cases l.1[j]? <;> simp
  · exact p.elim
theorem tag_real (A : (owner N K C Y).Player Prop) : (rom N K C Y).law ((owner N K C Y).bare.run A ()) True =
    allOf fun c T g => mean (unif _) fun s => (tagFace T).val c T g true s (A fun _ => c) ([], []) := by
  have st : (owner N K C Y).start = (fun k => (fun _ => k.1, fun _ => (k.2, k.2, []))) <$> (vrf N K C Y).keygen :=
    (Law.bind_assoc ..).trans (congrArg _ (funext fun k => congrArg Prog.ret
      (Prod.ext (funext fun i => by rw [Subsingleton.elim i 0]; rfl) (funext fun i => by rw [Subsingleton.elim i 0]; rfl))))
  have e : (owner N K C Y).bare.run A () = (vrf N K C Y).keygen >>= fun k =>
      (A fun _ => k.1).serve (owner N K C Y).bare.host (fun _ => k.1, fun _ => (k.2, k.2, [])) >>= fun r => pure r.1 :=
    (bind_map_left _ _ _).trans (by rw [st]; exact bind_map_left _ _ _)
  rw [e, keyed]
  congr 1; funext c T g; congr 1; funext s
  rw [← mean_ind_true, fixed_seq, mean_bind]
  exact (fixed_serve _ (fun l : List Unit × List ((owner N K C Y).Act × Bool) => (fun _ => c, fun _ => (s, s, l.1))) (tag_bare c T g s) _ ([], []) _).trans (mean_congr _ fun _ _ => mean_pure ..)
theorem tag_ideal (A : (owner N K C Y).Player Prop) : (rom N K C Y).law (((tagSim N K C Y).game fun _ => unif Y).run A ()) True =
    allOf fun c T g => mean (unif _) fun s => (tagFace T).val c T g false s (A fun _ => c) ([], []) := by
  have r : Redraw (nu (tagSim N K C Y) fun _ => unif Y) ((unif (Empty → Unit)).bind fun u => (unif (Fin 1 × Fin N → Y)).map (join u)) :=
    @redraw_join _ _ Unit _ _ _ inferInstance _ _ _ _ (fun e => Empty.elim e) fun _ => rfl
  have e (g u T) : fixed g (((tagSim N K C Y).under [] (tagSim N K C Y).start >>= fun y =>
      Prod.fst <$> (A y.1).serve (mh _ fun _ => unif Y) (y.2, [])).via (fixer (join u T))) True =
      mean (unif _) fun c => mean (unif _) fun s => (tagFace T).val c T g false s (A fun _ => c) ([], []) := by
    rw [← mean_ind_true, ← mean_unif_prod fun t : (Fin N → C) × (Fin N → K) => (tagFace T).val t.1 T g false t.2 (A fun _ => t.1) ([], [])]
    refine (mean_bind ..).trans (mean_congr _ fun t _ => ?_)
    change mean (fixed g ((Prod.fst <$> (A fun _ => t.1).serve _ ((t, []), [])).via _)) _ = _
    rw [Hop.via_map, Hop.via_serve, ← bind_pure_comp, fixed_seq, mean_bind]
    exact (fixed_serve _ (fun l : List Unit × List ((owner N K C Y).Act × Bool) => ((t, l.1), l.2)) (tag_ideal_at t.1 T g t.2 u) _ ([], []) _).trans (mean_congr _ fun _ _ => mean_pure ..)
  rw [game_run, rom_whole, allOf, mean_comm (unif (Fin N → C))]
  refine mean_congr _ fun h _ => .trans (mean_congr _ fun h' _ => (fixed_aside r _ _).trans ?_)
    ((mean_comm ..).trans (mean_congr _ fun c _ => mean_comm ..))
  refine (mean_bind ..).trans ((mean_congr _ fun u _ => (mean_map ..).trans (mean_congr _ fun T _ => e (join h h') u T)).trans ?_)
  exact (mean_const ..).trans (mean_comm ..)
theorem tag_still : (tagSim N K C Y).Still (fun _ => unif Y) 2 := by
  rintro (z | _ | _ | p) s hx
  · refine ⟨(tagSim N K C Y).under s.2 ((tied N K C Y s.1.1 z).elim (left (left (call z))) fun u => do
      (← right (call (0, u.1))).elim (left (left (call z))) fun y => pure (u.2 y)), ?_, ?_⟩
    · cases tied N K C Y s.1.1 z with
      | none => exact ⟨rfl, two_pos, fun _ => trivial⟩
      | some u =>
        simp only [System.Sim.under, Option.elim_some, Hop.via_bind, right_call, via_call]
        split_ifs
        · exact ⟨rfl, two_pos, fun _ => trivial⟩
        · exact ⟨rfl, two_pos, fun _ => trivial⟩
    · exact (mh_inl ..).trans ((congrArg _ (Hop.via_map ..)).trans (Functor.map_map ..))
  · cases hx
  · cases hx
  · exact p.elim
theorem tag_delta {q d h : ℕ} (A : Quantum.Attacker _ _ _ Prop) (hA : A.Caps Sum.isLeft 1 q d h) :
    (tagSim N K C Y).delta (rom N K C Y) (fun _ => unif Y) A.shadow ≤ √(work q d h / Fintype.card K) := close ([], []) (fun _ T => tagFace T) (fun c => A.shadow fun _ => c)
  (fun _ => (enters _ _ _ _ A _ _ _ _ _ hA).1 _ _ _ (fun _ => id) fun _ => id) (tag_real _) (tag_ideal _)
theorem tagHidden : TagHidden N K C Y := ⟨tag_still, fun q d h => ⟨tag_delta,
  of_delta (tagSim N K C Y) (rom N K C Y) (e := fun h => √(work q d h / Fintype.card K)) (fun _ => tag_delta) h⟩⟩
end Vrf.Core.Table
