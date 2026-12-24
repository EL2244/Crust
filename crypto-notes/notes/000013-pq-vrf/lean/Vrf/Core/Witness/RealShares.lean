import Vrf.Core.Witness.Committee
import Vrf.Core.Statement.RealGroups
/-! # Replicated sharing: keys, votes and uniqueness -/
noncomputable section
namespace Vrf.Core.Table
open Classical Common Function Pins Common.Hop Quantum Vrf.Core.Proof
set_option linter.unusedSectionVars false
variable {n t N : ℕ} {K C Y X : Type} [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y]
variable [AddCommGroup Y] [NeZero n] {Λ : Layout n t N X} {h : Fin N × K → C} {h' : Outs N K C Y}
def Layout.sums (Λ : Layout n t N X) (m : Fin N → Y) (x : X) : Y := ∑ y, if Λ.inp y = x then m y else 0
theorem sum_at {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {x} {f : Fin N → Prog Z V (Option Y)} {m : Fin N → Y}
    (H : ∀ y, Λ.inp y = x → Holds g (· = some (m y)) (f y)) : Holds g (· = some (Λ.sums m x)) (Λ.sum x f) :=
  (Holds.eachAt (P := fun y v => v = some (if Λ.inp y = x then m y else 0)) fun y => by
    split_ifs with e; exacts [H y e, .pure rfl]).map fun _ hv => total_some hv
theorem sums_congr {x} {m m' : Fin N → Y} (e : ∀ y, Λ.inp y = x → m y = m' y) : Λ.sums m x = Λ.sums m' x :=
  Finset.sum_congr rfl fun y _ => by split_ifs with u; exacts [e y u, rfl]
def Fits (Λ : Layout n t N X) (h : Fin N × K → C) (k : Fin N → C) (x : X) (p : Fin N → K) := ∀ y, Λ.inp y = x → h (y, p y) = k y
theorem Fits.same (ap : Apart h) {k x p p'} (u : Fits Λ h k x p) (u' : Fits Λ h k x p') :
    Λ.sums (fun y => h' ((k, y), p y)) x = Λ.sums (fun y => h' ((k, y), p' y)) x :=
  sums_congr fun y e => by rw [ap _ _ _ ((u y e).trans (u' y e).symm)]
theorem share_verify (k x p) : Holds (join h h') (fun v => (Fits Λ h k x p → v ≠ none) ∧
    (v ≠ none → Fits Λ h k x p ∧ v = some (Λ.sums (fun y => h' ((k, y), p y)) x))) ((shared K C Y Λ).verify k x p) := by
  by_cases e : Fits Λ h k x p
  · exact (sum_at fun y u => (verify_at k y (p y)).mono fun v hv => hv.trans (if_pos (e y u))).mono fun v hv =>
      ⟨fun _ => by simp [hv], fun _ => ⟨e, hv⟩⟩
  · obtain ⟨y, u⟩ := not_forall.1 e
    obtain ⟨u, ne⟩ := Classical.not_imp.1 u
    refine (Holds.eachAt (P := fun y' v => y' = y → v = none) fun y' => ?_).map fun v hv => ?_
    · by_cases a : y' = y
      · subst a; rw [if_pos u]; exact (verify_at k y' (p y')).mono fun v hv _ => hv.trans (if_neg ne)
      · exact (Holds.any _).mono fun _ _ b => absurd b a
    · have : total v = none := if_neg fun a => by have := a y; rw [hv y rfl] at this; cases this
      exact ⟨fun a => absurd a e, fun a => absurd this a⟩
theorem share_eval (s k x) : Holds (join h h') (· = some (Λ.sums (fun y => h' ((k, y), s.world.2 y)) x)) ((sharedRules K C Y Λ).truth s k x) :=
  sum_at fun y _ => eval_at k s.world.2 y
def Shared (h : Fin N × K → C) (s : (quorums K C Y Λ).State) : Prop := (∀ y, h (y, s.2.1.world.2 y) = s.2.1.world.1 y) ∧
  ∀ i, s.2.1.st i = (s.2.1.world.1, part (Λ.holds i) s.2.1.world.2)
theorem Shared.held {s : (quorums K C Y Λ).State} (u : Shared h s) {k} (e : s.2.1.Held k) : k = s.2.1.world.1 :=
  let ⟨i, _, e⟩ := e; (Option.some.inj e).symm.trans (congrArg Prod.fst (u.2 i))
theorem shares_at {α : Type} {win : (quorums K C Y Λ).Goal α} (A) (H : ∀ a s, Shared h s → Holds (join h h') Not (win a s)) :
    Holds (join h h') Not (((quorums K C Y Λ).game win).run A ()) := by
  have a : Holds (join h h') (fun y => (∀ z, h (z, y.2.2 z) = y.2.1 z) ∧ ∀ i, y.1 i = (y.2.1, part (Λ.holds i) y.2.2)) (shared K C Y Λ).setup :=
    keygen_at.map fun k u => ⟨u, fun _ => rfl⟩
  have b : Holds (join h h') (fun y => Shared (Λ := Λ) h (y.1, y.2, [])) (quorums K C Y Λ).start := a.map fun _ u => u
  refine Holds.bind (P := fun y => Shared h y.2) (b.map fun _ u => u)
    fun y hy => (Holds.serve (I := Shared h) (fun x s hs => ?_) _ hy).bind fun r u => H _ _ u
  rcases x with x | e | (⟨i, m⟩ | m | ⟨i, x⟩ | i) | p
  · exact (Holds.any _).map fun _ _ => hs
  · exact (Holds.any _).map fun _ _ => hs
  · exact .pure ⟨hs.1, by simpa using hs.2⟩
  · exact .pure hs
  · exact .pure ⟨hs.1, by simpa using hs.2⟩
  · refine Holds.map (P := fun r => r.2.st = s.2.1.st ∧ r.2.world = s.2.1.world) (.pure ?_) fun r u => ⟨u.2 ▸ hs.1, u.1 ▸ u.2 ▸ hs.2⟩
    split <;> exact ⟨rfl, rfl⟩
  · exact p.elim
theorem valid_at (w k i x v) : Holds (join h h') (fun b => b = true ↔ ∀ y, Λ.inp y = x ∧ Λ.holds i y → ∃ p, v y = some p ∧ h (y, p) = k y)
    ((shared K C Y Λ).valid w k i x v) := by
  refine (Holds.eachAt (P := fun y b => b = true ↔ (Λ.inp y = x ∧ Λ.holds i y → ∃ p, v y = some p ∧ h (y, p) = k y)) fun y => ?_).map
    fun b hb => by simp only [decide_eq_true_eq, hb]
  split_ifs with e
  · cases v y with
    | none => exact .pure (by simp [e])
    | some p => exact (verify_at k y p).map fun z hz => by rw [hz]; split_ifs with u <;> simp [e, u]
  · exact .pure ⟨fun _ u => absurd u e, fun _ => rfl⟩
theorem sharedSound : SharedSound K C Y Λ := by
  refine ⟨fun due A => eq_zero fun h h' => shares_at A fun a s u => .pure fun w => (nomatch w.2.2),
    fun A => eq_zero fun h h' => shares_at A fun a s u => .pure fun ⟨k, k', e, e', ne⟩ => ne ((u.held e).trans (u.held e').symm),
    fun due A => eq_zero fun h h' => shares_at A fun a s u => ?_,
    fun A => le_clash fun h h' ap => shares_at A fun a s u => ?_,
    fun A => le_clash fun h h' ap => shares_at A fun a s u => (share_verify _ _ _).bind fun v hv => (share_eval _ _ _).bind fun y hy => .pure fun w => ?_,
    fun A => le_clash fun h h' ap => shares_at A fun a s u => (share_verify _ _ _).bind fun v hv => (share_verify _ _ _).bind fun y hy => .pure fun w => ?_,
    fun A => le_clash fun h h' ap => (Holds.any _).bind fun l _ => .anyOf fun c => (share_verify _ _ _).bind fun v hv => ?_,
    fun A => le_clash fun h h' ap => (Holds.any _).bind fun c _ => (share_verify _ _ _).bind fun v hv => (share_verify _ _ _).bind fun y hy => .pure fun w => ?_⟩
  · exact (valid_at s.1 _ _ _ _).bind fun ok e => .pure fun w => w.2.2 (e.2 fun y a => ⟨s.2.1.world.2 y, by simp [u.2, part, a], by rw [u.2]; exact u.1 y⟩)
  · obtain ⟨k, x, v⟩ := a
    refine (Holds.eachAt (P := fun i b => b = true → ∀ w, v i = some w → ∀ y, Λ.inp y = x ∧ Λ.holds i y → ∃ p, w y = some p ∧ h (y, p) = k y)
      fun i => ?_).bind fun ok hok => (share_verify _ _ _).bind fun z hz => (share_eval _ _ _).bind fun y hy => .pure fun w => ?_
    · dsimp only
      cases v i with
      | none => exact .pure fun _ _ e => nomatch e
      | some p => exact (valid_at k k i x p).mono fun b hb a p' e => by cases e; exact hb.1 a
    · obtain rfl := u.held w.1
      have fit : Fits Λ h s.2.1.world.1 x fun y => ((v (epsilon fun i => Λ.holds i y ∧ v i ≠ none)).bind (· y)).getD (Classical.arbitrary K) := fun y e => by
        obtain ⟨i, m, a⟩ := (Λ.quorum x _).1 w.2.2.1 y e
        have sp := epsilon_spec (p := fun i => Λ.holds i y ∧ v i ≠ none) ⟨i, a, m⟩
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 sp.2
        obtain ⟨p, hp, e'⟩ := hok _ (w.2.1 _) b hb y ⟨e, sp.1⟩
        simp only [hb, Option.bind_some, hp, Option.getD_some, e']
      exact w.2.2.2.elim (hz.1 fit) fun ne => ne ((hz.2 (hz.1 fit)).2.trans ((congrArg some (fit.same ap fun y _ => u.1 y)).trans hy.symm))
  · obtain ⟨k, x, p⟩ := a
    obtain rfl := u.held w.1
    exact w.2.2 ((hv.2 w.2.1).2.trans ((congrArg some ((hv.2 w.2.1).1.same ap fun y _ => u.1 y)).trans hy.symm))
  · exact w.2.2.2 ((hv.2 w.2.1).2.trans ((congrArg some ((hv.2 w.2.1).1.same ap (hy.2 w.2.2.1).1)).trans (hy.2 w.2.2.1).2.symm))
  · by_cases e : v = none
    · exact (Holds.any _).bind fun t _ => .pure fun w => w.1 e
    · exact (sum_at fun y a => truth_at ap ((hv.2 e).1 y a)).bind fun t ht => .pure fun w => w.2 ((hv.2 e).2.trans ht.symm)
  · exact w.2.2 ((hv.2 w.1).2.trans ((congrArg some ((hv.2 w.1).1.same ap (hy.2 w.2.1).1)).trans (hy.2 w.2.1).2.symm))
end Vrf.Core.Table
