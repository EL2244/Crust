import Vrf.Core.Witness.RealFace
import Vrf.Core.Witness.RealShares
/-! # Replicated sharing: the last part is fixed by the output -/
noncomputable section
namespace Vrf.Core.Table
open Classical Common Function Pins Common.Hop
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {n t N : ℕ} {K C Y X : Type} [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y] [Fintype X]
variable [AddCommGroup Y] [NeZero n] [Nonempty (Fin N)] {Λ : Layout n t N X}
def Layout.fill (Λ : Layout n t N X) (b : X → Fin N) (out : X → Y) (m : Fin N → Y) (y : Fin N) : Y :=
  if y = b (Λ.inp y) then out (Λ.inp y) - Λ.others m y else m y
theorem sums_eq (m : Fin N → Y) (y) : Λ.sums m (Λ.inp y) = m y + Λ.others m y := by
  rw [Layout.sums, Layout.others, ← Finset.sum_filter, ← Finset.add_sum_erase (a := y) _ _ (by simp)]
  congr 2; ext; simp [and_comm]
theorem others_congr {m m' : Fin N → Y} {y} (e : ∀ y', Λ.inp y' = Λ.inp y → y' ≠ y → m y' = m' y') : Λ.others m y = Λ.others m' y :=
  Finset.sum_congr rfl fun y' u => e y' (Finset.mem_filter.1 u).2.1 (Finset.mem_filter.1 u).2.2
theorem fill_of {b : X → Fin N} {m m' : Fin N → Y} (e : ∀ y, y ≠ b (Λ.inp y) → m' y = m y) : Λ.fill b (Λ.sums m) m' = m := funext fun y => by
  unfold Layout.fill; split_ifs with u
  · rw [sums_eq, others_congr (m := m') fun y' a ne => e y' (by rwa [a, ← u])]; simp
  · exact e y u
theorem sums_fill {b : X → Fin N} (hb : ∀ x, Λ.inp (b x) = x) (out : X → Y) (m) : Λ.sums (Λ.fill b out m) = out := funext fun x => by
  have := sums_eq (Λ := Λ) (Λ.fill b out m) (b x)
  rw [others_congr (m := Λ.fill b out m) (m' := m) fun y' a ne => if_neg (by rwa [a, hb]), Layout.fill, if_pos (by rw [hb])] at this
  simpa [hb] using this
theorem repick {b b' : X → Fin N} (hb : ∀ x, Λ.inp (b x) = x) (hb' : ∀ x, Λ.inp (b' x) = x) {O : Fin N → Prop}
    (H : ∀ x, b x = b' x ∨ (¬ O (b x) ∧ ¬ O (b' x))) (out : X → Y) (t₀) (F : (Fin N → Y) → ℝ≥0∞) :
    mean (unif _) (fun m => F (Λ.fill b out (merge O t₀ m))) = mean (unif _) fun m => F (Λ.fill b' out (merge O t₀ m)) := by
  let e (u : Fin N → Y) (y) := if b (Λ.inp y) = b' (Λ.inp y) ∨ O y then u y else if y = b' (Λ.inp y) then u (b (Λ.inp y))
    else Λ.fill b out (merge O t₀ u) y
  have key (u) : Λ.fill b' out (merge O t₀ (e u)) = Λ.fill b out (merge O t₀ u) := by
    have := fill_of (Λ := Λ) (b := b') (m := Λ.fill b out (merge O t₀ u)) (m' := merge O t₀ (e u)) fun y ne => ?_
    · rwa [sums_fill hb] at this
    by_cases a : b (Λ.inp y) = b' (Λ.inp y) ∨ O y
    · have : y ≠ b (Λ.inp y) := fun w => a.elim (fun a => ne (w.trans a)) fun o => (H (Λ.inp y)).elim (fun a => ne (w.trans a)) fun z => z.1 (w ▸ o)
      simp only [Layout.fill, if_neg this, merge, e, if_pos a]
    · simp only [merge, if_neg (not_or.1 a).2, e, if_neg a, if_neg ne]
  have inj : Injective e := fun u v w => funext fun y => by
    by_cases a : b (Λ.inp y) = b' (Λ.inp y) ∨ O y
    · simpa only [e, if_pos a] using congrFun w y
    by_cases z : y = b (Λ.inp y)
    · have := congrFun w (b' (Λ.inp y))
      have o : ¬ O (b' (Λ.inp y)) := ((H _).resolve_left (not_or.1 a).1).2
      simp only [e, hb', (not_or.1 a).1, o, or_self, if_false, if_true] at this
      rwa [← z] at this
    · have := congrFun ((key u).symm.trans ((congrArg (fun w => Λ.fill b' out (merge O t₀ w)) w).trans (key v))) y
      simpa only [Layout.fill, if_neg z, merge, if_neg (not_or.1 a).2] using this
  rw [← mean_unif_equiv (Equiv.ofBijective e (Finite.injective_iff_bijective.1 inj)) fun m => F (Λ.fill b' out (merge O t₀ m))]
  exact mean_congr _ fun u _ => congrArg F (key u).symm
theorem shown_cons {l : Acts K C Y Λ} {a y} : Λ.shown l y → Λ.shown (a :: l) y := fun ⟨i, u, m⟩ => ⟨i, u, m.imp (.tail _) (.tail _)⟩
theorem last_spec (ht : 0 < t) (x) (l : Acts K C Y Λ) :
    Λ.inp (Λ.last x l) = x ∧ (Λ.shown l (Λ.last x l) → ∀ y, Λ.inp y = x → Λ.shown l y) := by
  induction l with
  | nil =>
    refine ⟨epsilon_spec (p := fun y => Λ.inp y = x) (by_contra fun ne => ?_), fun ⟨_, _, m⟩ => by simp at m⟩
    have := (Λ.quorum x ∅).2 fun y e => absurd ⟨y, e⟩ ne
    simp at this; omega
  | cons a l ih =>
    rw [Layout.last]; split_ifs with u
    · exact ⟨(epsilon_spec u).1, fun w => absurd w (epsilon_spec u).2⟩
    · exact ⟨ih.1, fun _ y e => by_contra fun w => u ⟨y, e, w⟩⟩
theorem last_cons (ht : 0 < t) (a) (l : Acts K C Y Λ) (x) :
    Λ.last x l = Λ.last x (a :: l) ∨ (¬ Λ.shown l (Λ.last x l) ∧ ¬ Λ.shown l (Λ.last x (a :: l))) := by
  rw [Layout.last]; split_ifs with u
  · have := epsilon_spec u
    exact .inr ⟨fun w => this.2 (shown_cons ((last_spec ht x l).2 w _ this.1)), fun w => this.2 (shown_cons w)⟩
  · exact .inl rfl
variable (Λ) (c : Fin N → C) (out : X → Y)
def shareFace : Face N K (quorums K C Y Λ).Ask (quorums K C Y Λ).Reply (Acts K C Y Λ) where
  shown := Λ.shown
  reveals | .act (.vote i x), _, y => Λ.inp y = x ∧ Λ.holds i y | .act (.corrupt i), _, y => Λ.holds i y | _, _, _ => False
  next | .act a, l => (a, true) :: l | _, l => l
  ans | .output e, l, _ => if e.1 = c ∧ ∃ i, (.corrupt i, true) ∉ l then some (out e.2) else none
      | .act (.send ..), _, _ | .act (.use _), _, _ => ()
      | .act (.vote ..), _, v => (some v, ()) | .act (.corrupt _), _, v => some (c, v) | .peek p, _, _ => p.elim
  grows := by
    rintro (e | (⟨i, r⟩ | r | ⟨i, x⟩ | i) | p) l y h
    · exact h.resolve_left id
    · exact shown_cons (h.resolve_left id)
    · exact shown_cons (h.resolve_left id)
    · exact h.elim (fun u => ⟨i, u.2, .inr (u.1 ▸ .head _)⟩) shown_cons
    · exact h.elim (fun u => ⟨i, u, .inl (.head _)⟩) shown_cons
    · exact p.elim
variable (g : (z : Point N K C) → Answer N K C Y z) (s : Fin N → K)
abbrev parts (m : Fin N → Y) (l : Acts K C Y Λ) (e : Fin 1 × Fin N) : Y := Λ.fill (Λ.last · l) out m e.2
/-- The simulator's world. -/
def late (m : Fin N → Y) (x) (l : Acts K C Y Λ) := (shareFace Λ c out).world c (parts Λ out m l) g false s x l
def lateVal (m : Fin N → Y) (p : Prog _ (Two (Answer N K C Y) (quorums K C Y Λ).Reply) Prop) (l : Acts K C Y Λ) : ℝ≥0∞ :=
  mean (lawWith (fun x l => .pure (late Λ c out g s m x l)) p l) fun r => ind r.1
variable {Λ}
theorem orc_parts (ht : 0 < t) (l : Acts K C Y Λ) (t₀ m z) :
    orc c (parts Λ out (merge (Λ.shown l) t₀ m) l) g false (Λ.shown l) s z = orc c (parts Λ out t₀ l) g false (Λ.shown l) s z := by
  unfold orc; cases tied N K C Y (c, s) z with
  | none => rfl
  | some w =>
    simp only [Option.elim_some, Bool.false_eq_true, false_or]
    split_ifs with o
    · refine congrArg w.2 ?_
      simp only [parts, Layout.fill]; split_ifs with u
      · rw [others_congr (m := merge _ t₀ m) (m' := t₀) fun y' a _ => if_pos ((last_spec ht _ l).2 (u ▸ o) y' a)]
      · exact if_pos o
    · rfl
theorem resample (ht : 0 < t) (p : Prog _ (Two (Answer N K C Y) (quorums K C Y Λ).Reply) Prop) (l : Acts K C Y Λ) (t₀) :
    mean (unif _) (fun m => (shareFace Λ c out).val c (parts Λ out (merge (Λ.shown l) t₀ m) l) g false s p l) =
      mean (unif _) fun m => lateVal Λ c out g s (merge (Λ.shown l) t₀ m) p l := by
  induction p generalizing l t₀ with
  | ret a => simp only [Face.val, lateVal, lawWith]
  | draw d k ih =>
    simp only [Face.val, lateVal, lawWith, mean_bind] at ih ⊢
    rw [mean_comm, mean_comm (unif _) d]; exact mean_congr _ fun a _ => ih a l t₀
  | ask x k ih =>
    simp only [Face.val, lateVal, lawWith, PMF.pure_bind] at ih ⊢
    rcases x with z | e | a | p
    · simp only [late, Face.world, shareFace, orc_parts c out g s ht] at ih ⊢; exact ih _ l t₀
    · exact ih _ l t₀
    · let l' := (a, true) :: l
      have m (u v : Fin N → Y) : merge (Λ.shown l) t₀ (merge (Λ.shown l') u v) = merge (Λ.shown l') (merge (Λ.shown l) t₀ u) v := funext fun y => by
        have : Λ.shown l y → Λ.shown l' y := shown_cons
        simp only [merge]; split_ifs <;> simp_all
      let r := ((shareFace Λ c out).world c (fun _ => 0) g false s (.inr (.act a)) l).1
      refine (repick (fun x => (last_spec ht x l).1) (fun x => (last_spec ht x l').1) (last_cons ht _ l) out t₀
        fun T => (shareFace Λ c out).val c (fun e => T e.2) g false s (k r) l').trans ?_
      refine (mix (Λ.shown l') _).trans (.trans (mean_congr _ fun u _ => ?_)
        (mix (Λ.shown l') fun m => lateVal Λ c out g s (merge (Λ.shown l) t₀ m) (k r) l').symm)
      simp only [m]; exact ih r l' _
    · exact p.elim
theorem resampled (ht : 0 < t) (p : Prog _ (Two (Answer N K C Y) (quorums K C Y Λ).Reply) Prop) :
    mean (unif (Fin 1 × Fin N → Y)) (fun T => (shareFace Λ c (Λ.sums fun y => T (0, y))).val c T g false s p []) =
      mean (unif ((Fin N → C) × X → Y)) fun T => mean (unif _) fun m => lateVal Λ c (fun x => T (c, x)) g s m p [] := by
  have nil (u v : Fin N → Y) : merge (Λ.shown ([] : Acts K C Y Λ)) u v = v := funext fun y => if_neg fun ⟨_, _, m⟩ => by simp at m
  have hb (x) := (last_spec (K := K) (C := C) (Y := Y) (Λ := Λ) ht x []).1
  have i₁ : Injective fun y : Fin N => ((0 : Fin 1), y) := fun _ _ e => (Prod.mk.inj e).2
  have i₂ : Injective fun x : X => (c, x) := fun _ _ e => (Prod.mk.inj e).2
  have ex (m : Fin N → Y) (G) : extend (fun y => ((0 : Fin 1), y)) m G = fun e => m e.2 :=
    funext fun ⟨i, y⟩ => by rw [Subsingleton.elim i 0]; exact i₁.extend_apply ..
  rw [plant i₁, @plant _ _ _ _ _ inferInstance _ i₂]
  simp only [ex, i₂.extend_apply, mean_const]
  rw [swap_mean (B := X → Y) (fun u => (Λ.fill (Λ.last · ([] : Acts K C Y Λ)) u.2 u.1, Λ.sums u.1))
    (fun u => Prod.ext (fill_of (Λ := Λ) (b := (Λ.last · ([] : Acts K C Y Λ))) (m := u.1) (m' := Λ.fill (Λ.last · ([] : Acts K C Y Λ)) u.2 u.1)
      fun y ne => if_neg ne) (sums_fill hb ..)), mean_comm]
  refine mean_congr _ fun out _ => ?_
  simpa only [nil, sums_fill hb] using resample c out g s ht p [] 0
end Vrf.Core.Table
