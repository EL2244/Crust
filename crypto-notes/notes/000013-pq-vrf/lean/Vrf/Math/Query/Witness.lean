import Vrf.Math.Query.Learner
import Vrf.Math.Query.More
/-! # Cases that meet the bounds on query trees exactly, and controls -/
noncomputable section
namespace Vrf.Bounds.QueryWitness
open Classical Common Function
open scoped ENNReal

/-- Logs hold the calls with their answers, a redrawn point takes the second oracle's answer, and each point of a run is new
at some call. A program within its count is not changed by the cut, and a second marked call is cut at the count 1. -/
def Pins : Prop := ∀ (P α : Type) (Y : P → Type) (H H' : Oracle P Y) (x z : P),
  logged H (call x >>= fun _ => call z) = .pure (H z, [⟨x, H x⟩, ⟨z, H z⟩]) ∧
  (∀ p : Prog P Y α, logged H p = loggedS (fun x (_ : Unit) => (H x, ())) p ()) ∧
  loggedS (R := fun _ : P => ℕ) (fun _ n => (n, n + 1)) (call x >>= fun _ => call x) 0 = .pure (1, [⟨x, 0⟩, ⟨x, 1⟩]) ∧
  redraw (· = z) H H' = update H z (H' z) ∧
  (∀ (t : Tree P Y α) n, t.Depth n → x ∈ t.asked H → ∃ j ∈ Finset.range n, t.New j H x) ∧
  (∀ o (p : Prog P Y α) n, p.Calls o n → cut o p n = some <$> p) ∧
  cut (fun _ => true) (call x >>= fun _ => call z : Prog P Y _) 1 = call x >>= fun _ => pure none
theorem pins : Pins := fun P α Y H H' x z => by
  refine ⟨by simp [call, bind, Prog.bind, logged, PMF.pure_map], logged_eq H, by simp [call, bind, Prog.bind, loggedS, PMF.pure_map],
    redraw_point z H H', fun t n h m => Tree.exists_new h m, fun o p n c => ?_, rfl⟩
  induction p generalizing n with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun b => ih b n (c b))
  | ask y k ih => exact (if_pos c.1).trans (congrArg (Prog.ask y) (funext fun r => ih r _ (c.2 r)))

variable (Z : Type) [Fintype Z] [Nonempty Z]
theorem point (z : Z) : mean (unif Z) (fun ω => ind (z = ω)) = (Fintype.card Z : ℝ≥0∞)⁻¹ := by
  simp only [eq_comm (a := z), mean_ind_eq, unif_apply]
theorem bit {P : Type} [Fintype P] (z : P) (b : Bool) : mean (oracle P fun _ => Bool) (fun H => ind (H z = b)) = 2⁻¹ :=
  (mean_oracle_point (Y := fun _ => Bool) z fun y => ind (y = b)).trans (by simp [mean_ind_eq])
theorem quarter : (2⁻¹ * 2⁻¹ : ℝ≥0∞) = 1 / 4 := by rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num
/-- A uniform point is hidden, and a call tells whether it is that point. One call hits it with chance 1/|Z|, the bound. If
each answer shows the hidden point, two calls hit it for certain. -/
def Hits : Prop := ∀ (Z : Type) [Fintype Z] [Nonempty Z] (z : Z), let ε := (Fintype.card Z : ℝ≥0∞)⁻¹
  (∀ x, mean (unif Z) (fun ω => ind (x = ω)) ≤ ε) ∧ (∀ ω x : Z, ¬ x = ω → decide (x = ω) = false) ∧
  mean (unif Z) (fun ω => mean (logged (fun x => decide (x = ω)) (call z)) fun r => ind (∃ e ∈ r.2, e.1 = ω)) = (1 : ℕ) * ε ∧
  mean (unif Z) (fun ω => mean (logged (fun _ => ω) (call z >>= call)) fun r => ind (∃ e ∈ r.2, e.1 = ω)) = 1
theorem hits : Hits := fun Z _ _ z =>
  ⟨fun x => (point Z x).le, fun _ _ => decide_eq_false, by simpa [call, logged, -exists_eq_left, -Sigma.exists] using point Z z,
    by simp [call, bind, Prog.bind, logged, ind]⟩

/-- The second new point of a run that asks 0 and then a point named by the answer is blind and moves with the oracle. The set
of points with the answer true is not blind, and its redrawn copy cannot change places with the oracle. -/
def Blinds : Prop := let t : Tree (Fin 3) (fun _ => Bool) Unit := .node 0 fun y => .node (if y then 1 else 2) fun _ => .leaf ()
  (Blind (t.New 1) ∧ t.New 1 (fun _ => true) 1 ∧ t.New 1 (fun _ => false) 2) ∧
  let S (H : Oracle Unit fun _ => Bool) (p : Unit) := H p = true; let G (H H' : Oracle Unit fun _ => Bool) := ind (H () = true ∧ H' () = false)
  ¬ Blind S ∧ mean (oracle _ _) (fun H => mean (oracle _ _) fun H' => G H (redraw (S H) H H')) = 1 / 4 ∧
    mean (oracle _ _) (fun H => mean (oracle _ _) fun H' => G (redraw (S H) H H') H) = 0
theorem blinds : Blinds := by
  refine ⟨⟨Tree.blind_new _ _, by simp [Tree.New, Tree.asked], by simp [Tree.New, Tree.asked]⟩, fun b => ?_, ?_, ?_⟩
  · simpa using congrFun (b (fun _ => true) (fun _ => false) (by simp)) ()
  · have e (H H' : Oracle Unit fun _ => Bool) : ind (H () = true ∧ redraw (fun p => H p = true) H H' () = false) =
        ind (H () = true) * ind (H' () = false) := by rw [← ind_and]; cases h : H () <;> simp [redraw, h]
    simp only [e, mean_mul, mean_mul_const, bit, quarter]
  · refine (mean_congr _ fun H _ => (mean_ind_eq_zero ..).2 fun H' _ c => ?_).trans (mean_const ..)
    simp [redraw, c.2] at c

/-- The party draws a point of Z and asks it. -/
def party (c : Z) (H : Oracle (Option Z) fun _ => Bool) : Table (Option Z) fun _ => Bool :=
  Tree.seen H (.node (some c) fun _ => .leaf ())
/-- The known table holds one further point. -/
def known : Table (Option Z) fun _ => Bool := fun p => if p = none then some true else none
/-- The event reads both tables. -/
def both (ω : Z × Oracle (Option Z) fun _ => Bool) : Prop := ω.2 none = true ∧ ω.2 (some ω.1) = true
/-- The premises of given_world_known and hidden_hit_le hold for an event of chance 1/4, with the share 1/|Z|, and one call
meets the bound. -/
def Hidden : Prop := ∀ (Z : Type) [Fintype Z] [Nonempty Z], let μ := world (unif Z) (Option Z) fun _ => Bool
  let ε := (Fintype.card Z : ℝ≥0∞)⁻¹
  (∀ c, Stopping (party Z c)) ∧ (∀ ω, both Z ω → (known Z).Fits ω.2) ∧
  (∀ c H H', (party Z c H).Fits H' → (known Z).Fits H' → both Z (c, H) → both Z (c, H')) ∧
  mean μ (fun ω => ind (both Z ω)) = 1 / 4 ∧ (∃ ω ∈ μ.support, both Z ω) ∧
  (∀ p, mean (given μ (both Z)) (fun ω => ind ((party Z ω.1 ω.2).Has p ∧ ¬ (known Z).Has p)) ≤ ε) ∧
  ∀ z, mean (given μ (both Z)) (fun ω => mean (logged ω.2 (call (some z))) fun r =>
    ind (∃ e ∈ r.2, (party Z ω.1 ω.2).Has e.1 ∧ ¬ (known Z).Has e.1)) = (1 : ℕ) * ε
theorem hidden : Hidden := fun Z _ _ => by
  intro μ ε
  have one (c : Z) : mean (oracle (Option Z) fun _ => Bool) (fun H => ind (both Z (c, H))) = 1 / 4 := by
    rw [mean_oracle_update none]
    simp only [both, update_self, update_of_ne (Option.some_ne_none c), ind_and, mean_mul_const, mean_mul, mean_ind_eq, bit,
      unif_apply, Fintype.card_bool, Nat.cast_ofNat, quarter]
  have all : mean μ (fun ω => ind (both Z ω)) = 1 / 4 := by simp only [μ, mean_world, one, mean_const]
  obtain ⟨ω, s, e⟩ := possible_iff.1 (all.trans_ne (by simp))
  have has (ω : Z × Oracle (Option Z) fun _ => Bool) (p) : (party Z ω.1 ω.2).Has p ∧ ¬ (known Z).Has p ↔ p = some ω.1 := by
    rw [party, Tree.has_seen]; cases p <;> simp [Tree.asked, known, Table.Has]
  have share (z : Z) : mean (given μ (both Z)) (fun ω => ind (some z = some ω.1)) = ε := cancel_given s e (by
    rw [mul_mean_given', all]
    simp only [μ, mean_world, mean_mul_const, one, mean_mul, Option.some.injEq, point, ε])
  refine ⟨fun c => stopping_seen _, fun ω b p y h => ?_, fun c H H' a b h => ⟨b none true (if_pos rfl), ?_⟩, all, ⟨ω, s, e⟩,
    fun p => ?_, fun z => ?_⟩
  · unfold known at h; split at h
    · subst p; exact b.1.trans (Option.some.inj h)
    · cases h
  · exact (Tree.fits_seen.1 a _ (by simp [Tree.asked])).trans h.2
  · simp only [has]
    cases p with
    | none => simp [ind]
    | some z => exact (share z).le
  · simpa [call, logged, has, -Sigma.exists] using share z

/-- If the answers tell nothing of a uniform point, the learner at the share 1/|Z| asks all points, so K/ε is met with K = 1.
If a call tells whether it is that point, one answer makes the other of two points certain, where its chance was 1/2. -/
def Learns : Prop := (∀ (Z : Type) [Fintype Z] [Nonempty Z],
    mean (unif Z) (fun _ => (Tree.asked (fun _ => ()) (learner (Y := fun _ => Unit) (unif Z) (fun _ _ => ()) (fun ω p => p = ω)
      (1 / Fintype.card Z) fun _ => none)).length) = .ofReal ((1 : ℕ) / (1 / Fintype.card Z))) ∧
  let L := Likely (Y := fun _ => Bool) (unif Bool) (fun ω p => decide (p = ω)) fun ω p => p = ω
  L (1 / 2) (fun _ => none) true ∧ (∀ ε > 1 / 2, ¬ L ε (fun _ => none) true) ∧ L 1 (update (fun _ => none) false (some false)) true
theorem learns : Learns := by
  have half : chance (given (unif Bool) fun ω => Table.Fits (Y := fun _ => Bool) (fun _ => none) fun p => decide (p = ω)) (true = ·) = 1 / 2 := by
    rw [given_true fun _ _ => Table.fits_empty _, chance_eq, point]; simp
  refine ⟨fun Z _ _ => ?_, ⟨by simp [Table.Has], half.ge⟩, fun ε h l => (l.2.trans_eq half).not_gt h, by simp [Table.Has], ?_⟩
  · have l := (learner_asked (Y := fun _ => Unit) (unif Z) (fun _ _ => ()) (fun ω p => p = ω) (1 / Fintype.card Z) (fun _ => none) fun _ => ()).1
    rw [mean_const, ← List.toFinset_card_of_nodup l, Finset.eq_univ_of_forall (s := List.toFinset _) fun p => ?_]
    · simp
    by_contra n
    refine learner_done (Y := fun _ => Unit) (unif Z) (fun _ _ => ()) (fun ω p => p = ω) (1 / Fintype.card Z) (fun _ => none) (fun _ => ()) p ⟨?_, ?_⟩
    · rw [learner_run_empty, Tree.has_seen]; simpa using n
    · rw [given_true fun _ _ _ _ _ => rfl, chance_eq, point]; simp
  · refine (chance_true _ fun ω m => ?_).ge
    have := ((mem_given (ω₀ := true) (by simp) (by rw [Table.fits_update (by simp [Table.Has])]; exact ⟨Table.fits_empty _, rfl⟩)).1 m).2 false false (by simp)
    cases ω <;> simp_all

/-- A draw that is biased by the world has no such form, and the cut of one call at the count 0 loses all that Markov's term
pays. -/
def Needed : Prop := (¬ ∃ C, Factors (unif Bool) (fun ω => if ω then unif Bool else (unif Bool).bind fun a => (unif Bool).map (a && ·)) C) ∧
  let p : Prog Unit (fun _ => Unit) Unit := call ()
  mean (fixed (fun _ => ()) p) (fun _ => 1) = 1 ∧ mean (fixed (fun _ => ()) (cut (fun _ => true) p 0)) (fun a => a.elim 0 fun _ => 1) = 0 ∧
    mean (logged (fun _ => ()) p) (fun r => r.2.countP fun _ => true) * ((0 : ℕ) + 1 : ℝ≥0∞)⁻¹ = 1
theorem needed : Needed := by
  refine ⟨fun ⟨C, h⟩ => ?_, mean_const .., by simp [call, cut, fixed], by simp [call, logged]⟩
  obtain ⟨w, e⟩ := h true
  have a := e true (by simp)
  have b := e false (by simp)
  have v : ((unif Bool).bind fun a => (unif Bool).map (a && ·)) true = 2⁻¹ * 2⁻¹ := by
    simp [PMF.map_apply, tsum_fintype]
  simp only [if_true, unif_apply, Fintype.card_bool, Bool.false_eq_true, if_false, v] at a b
  by_cases c : C true true <;> by_cases d : C true false <;> simp [ind, c, d] at a b
  rw [← a] at b
  simpa using (ENNReal.mul_right_inj (a := 2⁻¹) (by simp) (by simp)).1 (b.trans (mul_one _).symm)
end Vrf.Bounds.QueryWitness
