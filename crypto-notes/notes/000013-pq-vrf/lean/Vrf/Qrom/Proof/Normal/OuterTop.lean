import Vrf.Qrom.Proof.Normal.OuterHide
import Vrf.Qrom.Proof.Normal.Cases
import Quantum.Lift.Proof.Serve
/-! # Part (a), requests in superposition, and the lifts of their reductions -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Vrf.Core Function Vrf.Math
open Quantum (Still Mixture Tabled Code Attacker)
open Common hiding right map_bind
open scoped ENNReal
variable {Q J Y En α : Type} {R : Q → Type} {S : System Q R} (cell : En → S.Entry) (name : S.Pub → En → J) (μ : PMF Y)
  (M : S.Sim) (η : S.Entry → PMF S.Out)

theorem plain_calls {Z : Type} {V : Z → Type} {f : (x : Q) → Prog Z V (R x)} (h : ∀ x, Law.Plain all (f x) 1)
    {p : Prog Q R α} {k} (u : Law.Plain all p k) : Law.Plain all (p.via f) k := by
  induction p generalizing k with
  | ret a => trivial
  | draw => exact u.elim
  | ask x c ih => exact ((h x).bind fun v => ih v (u.2.2 v)).mono (by have := u.2.1; omega)
theorem simulator_still {k} (still : M.Still η k) : (simulator cell name M η).Still (fun _ => μ) (max k 3) := by
  rintro ((x | z) | e | c | p) ⟨⟨i, t, l⟩, l'⟩ m
  · obtain ⟨f, u, e⟩ := still (.inl x) (t, l) rfl
    refine ⟨f.via (inward M),
      (plain_calls (by rintro (a | a) <;> exact ⟨rfl, one_pos, fun _ => trivial⟩) u).mono (le_max_left ..), ?_⟩
    refine (congrArg _ ((under_map ..).trans (congrArg _ (lift_eq ..)))).trans ((Functor.map_map ..).trans ?_)
    have := congrArg (fun p => (fun r => (r.1, (i, r.2.1, l), l')) <$> Prog.via (inward (J := J) (Y := Y) (En := En) M) p) e
    exact ((congrArg _ (via_map ..)).trans (Functor.map_map ..)).symm.trans (this.trans ((congrArg _ (via_map ..)).trans (Functor.map_map ..)))
  · refine ⟨_, Law.Plain.mono ?_ (le_max_right ..), (congrArg _ (under_map ..)).trans (Functor.map_map ..)⟩
    unfold matched
    cases owner name i z.1 with
    | none => exact ⟨rfl, by decide, fun _ => trivial⟩
    | some e =>
      have : (simulator cell name M η).under l' (right (call (R := fun _ => Option Y) e)) = (if System.Opened (S := S) l' (cell e) then
          some <$> call (R := Two (Hash R (J × S.Out) Y) (Two (Two M.V fun _ => S.Out) fun _ : En => Y)) (.inr (.inr e))
          else pure none) >>= pure := rfl
      refine (congrArg (Law.Plain _ · 3) ((via_bind ..).trans (congrArg (· >>= _) this))).mpr ?_
      split_ifs
      · refine ⟨rfl, by decide, fun y => ⟨rfl, by decide, fun v => ?_⟩⟩
        change Law.Plain _ (Prog.via _ (ite ..)) _
        by_cases w : some (show S.Out from v) = some z.2
        · erw [if_pos w]; trivial
        · erw [if_neg w]; exact ⟨rfl, by decide, fun _ => trivial⟩
      · exact ⟨rfl, by decide, fun _ => trivial⟩
  · cases m
  · cases m
  · obtain ⟨f, u, e⟩ := still (.inr (.peek p)) (t, l) rfl
    refine ⟨f.via (inward M),
      (plain_calls (by rintro (a | a) <;> exact ⟨rfl, one_pos, fun _ => trivial⟩) u).mono (le_max_left ..), ?_⟩
    refine (congrArg ((·, (i, t, l), l') <$> ·) (lift_eq cell name M η l (M.peek p t) l')).trans ?_
    have := congrArg (fun p => (fun r => (r.1, (i, t, l), l')) <$> Prog.via (inward (J := J) (Y := Y) (En := En) M) p) e
    exact ((congrArg _ (via_map ..)).trans (Functor.map_map ..)).symm.trans (this.trans ((congrArg _ (via_map ..)).trans (Functor.map_map ..)))
theorem plain_under {T : System Q R} (N : T.Sim) (l) {p : T.Reads N.V α} {m} (u : Law.Plain all p m) : Law.Plain all (N.under l p) m :=
  plain_calls (by
    rintro ((x | z) | c)
    exacts [⟨rfl, one_pos, fun _ => trivial⟩, ⟨rfl, one_pos, fun _ => trivial⟩,
      by dsimp only; split_ifs; exacts [⟨rfl, one_pos, fun _ => trivial⟩, trivial]]) u
theorem open_still {T : System Q R} (N : T.Sim) (ν) {k m} (still : N.Still ν k)
    (h : ∀ c t l, Law.Plain all (N.under l (N.defined c t)) m) : Law.Pointwise open' all (max k (m + 1)) (N.game ν).host := by
  rintro (x | e | c | p) s u
  · exact (still.mono (le_max_left ..)) _ s rfl
  · refine ⟨N.under s.2 (N.defined e s.1) >>= fun b => if b then some <$> call (R := Two R (Two N.V fun _ => T.Out)) (.inr (.inr e))
      else pure none, ((h ..).bind (b := 1) fun b => ?_).mono (le_max_right ..), .symm ((map_bind ..).trans (congrArg _ (funext fun b => ?_)))⟩
    all_goals cases b
    exacts [trivial, ⟨rfl, one_pos, fun _ => trivial⟩, rfl, rfl]
  · exact (Bool.false_ne_true u).elim
  · exact (still.mono (le_max_left ..)) _ s rfl
theorem delta_met {E : Env Q R} (hE : Tabled E all) (A : (hashed S Y cell name).Player Prop) {c : ℝ}
    (h : |met cell name μ M η A E true - met cell name μ M η A E false| ≤ c) :
    (simulator cell name M η).delta (world E _ μ) (fun _ => μ) A ≤ M.delta E η ((toValues cell name μ).run A) + c + clash name M E η := by
  have := values_met cell name μ M η A hE
  rw [System.Sim.delta, System.Sim.delta, real_values _ _ _ _ hE, ideal_met _ _ _ _ _ _ hE]
  generalize S.real E _ = x, E.Pr _ = y, met _ _ _ _ _ _ _ true = z, met _ _ _ _ _ _ _ false = w at *
  linarith [abs_sub_le x y w, abs_sub_le y z w]
theorem pseudorandom : Pseudorandom := fun _ _ _ _ _ _ cell name μ M η _ still => ⟨simulator_still cell name μ M η still,
  fun _ _ A _ _ _ _ hE hε spread c => delta_met cell name μ M η hE A
    (met_near cell name μ M η A hE still hε spread _ (fun _ => Bool.false_ne_true) (fun _ => rfl) (fun _ u => (Bool.false_ne_true u).elim) c)⟩
theorem superposed : Superposed := fun _ _ _ _ _ _ cell name μ M η _ E _ A _ _ _ _ still nd hE hε spread c => by
  have one := delta_met cell name μ M η hE A
    (met_near cell name μ M η A hE still hε spread _ (fun _ => Bool.false_ne_true) (fun _ => rfl) (fun _ _ _ => nd ..) c)
  refine ⟨one, fun shut => ?_, ?_, ?_, fun m u => ⟨open_still M η still fun _ _ _ => plain_under M _ (u ..),
    open_still _ _ (simulator_still cell name μ M η still) fun _ _ _ => (congrArg (Law.Plain all · m) (lift_eq ..)).mpr
      (plain_calls (by rintro (a | a) <;> exact ⟨rfl, one_pos, fun _ => trivial⟩) (plain_under M _ (u ..)))⟩⟩
  · rw [System.Sim.delta, ideal_met _ _ _ _ _ _ hE, ← random_met _ _ _ _ _ _ hE shut] at one
    refine (abs_sub_le _ _ _).trans (add_le_add one ?_)
    rw [System.Sim.delta, abs_sub_comm]
  all_goals rintro ((x | z) | e | c | p) k m <;> refine ⟨_, ?_, rfl⟩ <;> first
    | exact ⟨rfl, by decide, fun _ => trivial⟩
    | exact (Bool.false_ne_true m).elim
    | exact ⟨rfl, by decide, fun | none => trivial | some _ => ⟨rfl, by decide, fun _ => trivial⟩⟩
theorem recoded_still (T : System Q R) {start act done peek} (h₁ : start = T.start) (h₂ : act = T.act) (h₃ : done = T.done)
    (h₄ : peek = T.peek) (N : T.Sim) (keeps) {ν k} (u : N.Still ν k) :
    System.Sim.Still (S := { T with start, act, done, peek }) { N with keeps } ν k := by subst h₁ h₂ h₃ h₄; exact u
theorem schemePseudorandom : SchemePseudorandom := fun Q Y R S U E μ M η k ε A j q d h still hE hε spread c => by
  refine ⟨recoded_still (hashed (S.system U) Y id named) (start := ((S.hashed Y).system U).start) (act := ((S.hashed Y).system U).act)
    (done := ((S.hashed Y).system U).done) (peek := ((S.hashed Y).system U).peek) (by simp only [left, via_map, via_each])
    (by funext k a s; cases a <;> simp only [left, via_map, via_pure]) (by funext a r; cases a <;> rfl) (by funext k p; exact p.elim) _ _
    (simulator_still (S := S.system U) id named μ M η still), (((cases Q Y R).1 S U _ _).1 _ A).trans_le ?_⟩
  refine ((pseudorandom Q _ Y _ R (S.system U) id named μ M η k still).2 E ε A j q d h hE hε spread fun i => ?_).trans (add_le_add le_rfl ?_)
  · have : (hashed (S.system U) Y id named).mark = Sum.isLeft := funext fun
      | .inl _ => rfl | .inr (.output _) => rfl | .inr (.act _) => rfl | .inr (.peek p) => p.elim
    rw [this]; exact c i
  · rw [clash, game_run, game_run]
    refine (beside_pr ..).symm.trans_le (.trans ?_ (beside_pr ..).le)
    refine pr_mono (tabled_beside hE _) fun g => true_le (fixed_seq ..) (fixed_seq ..) fun y => ?_
    rw [← mean_ind_true, ← mean_ind_true]
    exact (mean_pure ..).trans_le ((ind_mono (mt ((cases Q Y R).2 _ _ _ _))).trans_eq (mean_pure ..).symm)
end Vrf.Qrom.Normal
