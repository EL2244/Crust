import Vrf.Core.Witness.RealParts
import Vrf.Qrom.Plant
/-! # Replicated sharing: rare sets under any key -/
noncomputable section
namespace Vrf.Core.Table
open Classical Common Function Pins Common.Hop Vrf.Qrom
open Quantum (Attacker)
open scoped ENNReal
set_option linter.unusedSectionVars false
theorem Holds.logged {Z α : Type} {V : Z → Type} {g : (z : Z) → V z} {P : α → Prop} {p : Prog Z V α} (h : Holds g P p) :
    Holds g (P ·.1) (Qrom.logged p) := by
  induction p with
  | ret a => exact .pure (h a (by simp [fixed]))
  | draw l k ih =>
    intro b hb; obtain ⟨c, hc, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hb
    exact ih c (fun a ha => h a ((PMF.mem_support_bind_iff _ _ _).2 ⟨c, hc, ha⟩)) b hb
  | ask x k ih => exact (ih _ h).map fun _ u => u
theorem left_free {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type} (p : Prog Z V α) : Law.Calls Sum.isRight (left (R' := V') p) 0 := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩
variable {n t N : ℕ} {K C Y X : Type} [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y] [Fintype X]
variable [AddCommGroup Y] [NeZero n] [Nonempty (Fin N)] {Λ : Layout n t N X}
theorem le_add_clash {p p' : Prog (Point N K C) (Answer N K C Y) Prop}
    (H : ∀ h h', Apart h → fixed (join h h') p True ≤ fixed (join h h') p' True) : (rom N K C Y).Pr p ≤ (rom N K C Y).Pr p' + clash N K C := by
  refine toReal_le_add_ofReal (PMF.apply_ne_top _ _) clash_nonneg ?_
  rw [rom_whole, rom_whole]
  refine le_trans ?_ (add_le_add_right clash_mean _)
  rw [← mean_add]
  refine mean_mono _ fun h _ => ?_
  rw [← mean_add_const]
  refine mean_mono _ fun h' _ => ?_
  by_cases a : Apart h
  · exact (H h h' a).trans le_self_add
  · rw [ind_pos a]; exact (PMF.coe_le_one _ _).trans le_add_self
def trueParts (g : (z : Point N K C) → Answer N K C Y z) (c : Fin N → C) (y : Fin N) : Y := (Hop.eval g ((truth N K C Y).at' c y)).getD 0
theorem sharedRare (ht : 0 < t) : SharedRare K C Y Λ := fun q d h T ε A e0 hT hA => by
  let b (x : X) := Λ.last x ([] : Acts K C Y Λ)
  have hb (x) : Λ.inp (b x) = x := (last_spec ht x []).1
  let luck (g : (z : Point N K C) → Answer N K C Y z) : Point N K C → Prop
    | .inl _ => False | .inr z => (show Y from g (.inr z)) + Λ.others (trueParts g z.1.1) z.1.2 ∈ T z.1.1 (Λ.inp z.1.2)
  let rest (c : (shared K C Y Λ).Claim) (v : Y) : Prog _ (Answer N K C Y) Prop :=
    (fun w => v + Λ.others (fun y => (w y).getD 0) (b c.2.1) ∈ T c.1 c.2.1) <$> each N ((truth N K C Y).at' c.1)
  have at' (g c v) : Holds g (· = (v + Λ.others (trueParts g c.1) (b c.2.1) ∈ T c.1 c.2.1)) (rest c v) :=
    .plain (noDraw_map _ (noDraw_each fun y => (truth N K C Y).plain _ y)) (by simp only [rest, eval_map, eval_each]; rfl)
  have L := lucky _ _ _ (coins N K C Y) luck (A.shadow ()) (fun c => .ask (.inr ((c.1, b c.2.1), c.2.2 (b c.2.1))) (rest c)) Sum.isRight 1 q d h (N + 1) ε e0
    ⟨fun g z u => by cases z; exacts [u.elim, rfl], ?_⟩ ((enters _ _ _ _ A _ _ _ _ _ hA).1 _ _ _ (fun _ _ => rfl) fun _ _ => rfl) (fun c => ?_) ?_
  · refine (le_add_clash fun h h' ap => ?_).trans (add_le_add_left (L.trans (by simp)) _)
    rw [fixed_then, fixed_then]
    refine mean_mono _ fun c _ => le_of_holds (W := ∃ y ∈ T c.1 c.2.1, Fits Λ h c.1 c.2.1 c.2.2 ∧ y = Λ.sums (fun y => h' ((c.1, y), c.2.2 y)) c.2.1)
      ((share_verify _ _ _).bind fun v hv => .pure fun ⟨y, e, m⟩ => ?_) fun ⟨y, m, f, e⟩ => (at' _ c _).mono fun a ha => ?_
    · have := hv.2 (by rw [e]; simp); exact ⟨y, m, this.1, Option.some.inj (e.symm.trans this.2)⟩
    · have s := sums_eq (Λ := Λ) (fun y => h' ((c.1, y), c.2.2 y)) (b c.2.1)
      rw [hb, ← e, others_congr (m' := trueParts (join h h') c.1) fun y' u _ => ?_] at s
      · rw [id, ha]; exact s ▸ m
      · have := truth_at (h' := h') ap (f y' (u.trans (hb _))) _ (by rw [fixed_eval _ ((truth N K C Y).plain _ _)]; exact (PMF.mem_support_pure_iff _ _).2 rfl)
        rw [trueParts, show Hop.eval _ _ = _ from this]; rfl
  · rintro g (z | ⟨⟨c, y⟩, k⟩)
    · simp [luck]
    · have same (G) (u : ∀ z, z ≠ .inr ((c, y), k) → G z = g z) : Λ.others (trueParts G c) y = Λ.others (trueParts g c) y :=
        others_congr fun y' _ ne => by
          rw [trueParts, trueParts, truth_eval, truth_eval, funext fun z => u (.inl z) nofun, funext fun z => u (.inr ((c, y'), z)) (by simp [ne])]
      simp only [luck, update_self]
      refine (mean_congr (g' := fun v : Y => ind (v + Λ.others (trueParts g c) y ∈ T c (Λ.inp y))) _ fun v _ => ?_).le.trans ?_
      · rw [same]; exact fun z ne => @update_of_ne _ _ (_) _ _ ne _ _
      refine (mean_unif_equiv (Equiv.addRight (Λ.others (trueParts g c) y)) fun v => ind (v ∈ T c (Λ.inp y))).le.trans ?_
      exact (mean_ind _ _).le.trans ((ENNReal.ofReal_toReal ((mean_ind (unif Y) _).symm ▸ mean_ind_ne_top _ _)).ge.trans
        (ENNReal.ofReal_le_ofReal (hT c _)))
  · refine ⟨by simp, fun v => Hop.calls_add (n := N) (m := 0) ?_ fun _ => trivial⟩
    have one (y) : Law.Calls Sum.isRight ((truth N K C Y).at' c.1 y) 1 :=
      Hop.calls_add (n := 0) (m := 1) (left_free _) fun | none => trivial | some _ => ⟨le_rfl, fun _ => trivial⟩
    simpa using Hop.calls_each (n := 1) one
  · intro g _ c _
    exact Holds.map (P' := fun r : Prop × List (Point N K C) => r.1 → ∃ z ∈ r.2, luck g z)
      (f := fun r : Prop × List (Point N K C) => (r.1, .inr ((c.1, b c.2.1), c.2.2 (b c.2.1)) :: r.2)) (at' g c _).logged
      fun r u w => ⟨_, List.mem_cons_self, by simp only [luck, hb]; exact u ▸ w⟩
end Vrf.Core.Table
