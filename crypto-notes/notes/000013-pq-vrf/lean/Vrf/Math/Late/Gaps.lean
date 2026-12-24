import Vrf.Math.Late.Witness
/-! # The bounds are needed: small games with their exact gaps, and claims that fail without a premise -/
noncomputable section
namespace Vrf.Late
open Classical Common Common.Subgaussian Vrf.Nizk Vrf.Qrom Function
open scoped ENNReal

theorem coin (b : Bool) : mean (unif Bool) (fun v => ind (v = b)) = 2⁻¹ := by rw [mean_ind_eq, unif_apply]; rfl
theorem coin' (b : Bool) : mean (unif Bool) (fun v => ind (b = v)) = 2⁻¹ := by simpa only [eq_comm] using coin b
theorem bit_at {Z : Type} [Fintype Z] (z : Z) (φ : Bool → ℝ≥0∞) : mean (pi fun _ : Z => unif Bool) (fun g => φ (g z)) = mean (unif Bool) φ := by
  rw [Tape.pi_update _ z]; simp
/-- One classical call at the spot game: the gap is 1/4, the engine allows 1/2, and its bound at the share 1/32 is too small. -/
theorem spot_gap : let Γ := spot (Fin 4); let p : Prog _ (fun _ => Prop) Prop := call (some 0)
    let gap := |(mean (Γ.first (·.isSome) (fun _ => unif _) p) fun r => ind (r.1 ∧ ¬ Γ.bad r.2)).toReal -
      (mean (Γ.second (·.isSome) (fun _ => unif _) p) fun r => ind (r.1 ∧ ¬ Γ.bad r.2.1)).toReal|
    Counted (·.isSome) (·.isSome) 0 0 0 1 p ∧ gap = 1 / 4 ∧ gap ≤ 1 / 2 ∧ √(Core.work (0 * 0) 0 1 * (1 / 32)) < gap := by
  intro Γ p gap
  have c : Counted (·.isSome) (·.isSome) 0 0 0 1 p := .classical ⟨le_rfl, fun _ => trivial⟩
  have e : gap = 1 / 4 := by
    simp only [gap, Game.first, Game.second, p, lawWith_call, mean_bind, Option.isSome_some, if_true, mean_pure]
    rw [Tape.pi_update _ ()]
    have := one_point (Fin 4) 0
    simp [eq_comm, ind_neg, Γ] at this ⊢
    rw [← this]; simp
  refine ⟨c, e, (engine _ _ _ _ _ Γ _ _ _ p (fun y _ => y) 0 0 0 1 _ (by norm_num) met.1 c).trans_eq ?_, e ▸ ?_⟩
  · rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num [Core.work]
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num [Core.work]

/-- A player that hashes the point z, asks for a proof, and tests the two answers. -/
def peek {Z P : Type} (z : Z) (test : Bool → Option P → Prop) : Asker (fun _ : Empty => Unit) (fun _ : Z => Bool) Unit Unit P Prop := do
  let b ← call (Ask.hash z); let r ← call (R := Ask.Reply _ _ P) (Ask.prove () ()); pure (test b r)
theorem peek_plays {Z P : Type} (z : Z) (test : Bool → Option P → Prop) : Plays 0 0 0 1 (peek z test) :=
  .classical ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem won_peek {Z P K : Type} (z : Z) (test : Bool → Option P → Prop) (once τ) (serve : _ → Unit → PMF (Out _ P K)) :
    mean (play Empty.elim once τ serve (peek z test)) (fun r => ind r.1) = mean τ fun g => mean (serve g ()) fun r => ind (test (g z) r.reply) := by
  refine (mean_bind ..).trans (mean_congr _ fun g _ => (mean_bind ..).trans ((mean_pure ..).trans ((mean_bind ..).trans ((mean_map ..).trans ?_))))
  exact mean_congr _ fun _ _ => mean_pure ..
def show' {Z P : Type} (x : P) : PMF (Out (fun _ : Z => Bool) P Unit) := .pure ⟨some x, none, fun _ => none, False⟩
theorem root : √(Core.work ((0 : ℕ) * (0 : ℕ)) (0 : ℕ) (1 : ℕ) * (1 / Fintype.card (Fin 4))) = 1 / 2 := by
  rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num [Core.work]
/-- A request shows the value at a uniform point of four. The gap is 1/8, and the claim on prefixes allows 5/8. -/
theorem prefixes_gap : let f (g : Fin 4 → Bool) (_ : Unit) (y : Fin 4) := show' (Z := Fin 4) (y, g y)
    let p := peek (0 : Fin 4) fun b (r : Option (Fin 4 × Bool)) => r = some (0, !b); let ν := fun _ : Fin 4 => unif Bool
    let a := won (play Empty.elim False (pi ν) (fun g s => (unif _).bind (f g s)) p)
    let b := won (play Empty.elim False (pi ν) (fun g s => (unif _).bind fun y => (pi ν).bind fun B =>
      (f (patch (some · = some y) B g) s y).map fun r =>
        { r with writes := fun z => (r.writes z).or (if some z = some y then some (B z) else none) }) p)
    a = 0 ∧ b = 1 / 8 ∧ |a - b| ≤ 5 / 8 := by
  intro f p ν a b
  refine ⟨?_, ?_, ?_⟩
  · simp only [a, won, p, won_peek, f, show', mean_bind, mean_pure]
    rw [ENNReal.toReal_eq_zero_iff]
    exact .inl (le_antisymm (mean_le _ fun g _ => mean_le _ fun y _ => (ind_neg (by simp; rintro rfl; rfl)).le) zero_le)
  · simp only [b, won, p, won_peek, f, show', mean_bind, mean_map, mean_pure, patch, if_true, Option.some.injEq, Prod.mk.injEq, ind_and, mean_mul]
    have (y : Fin 4) (c) : mean (pi ν) (fun B => ind (B y = c)) = 2⁻¹ := (bit_at y fun v => ind (v = c)).trans (coin c)
    simp only [this, mean_mul_const, one_point, Common.mean_const]
    norm_num
  · have := prefixes _ _ _ _ _ (Fin 4) _ _ Empty.elim False ν some f p 0 0 0 1 1 (peek_plays ..) ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
      (fun g g' _ y h => by simp only [f, h y (.inl rfl)]) fun _ _ _ r hr _ _ _ _ => by rw [(PMF.mem_support_pure_iff ..).1 hr]
    rw [show ((1 : ℕ) / Fintype.card (Fin 4) : ℝ) = 1 / Fintype.card (Fin 4) by rw [Nat.cast_one], root] at this
    convert this using 3
    · simp only [b]; congr!
    · norm_num
/-- A request shows the coin under one of four keys. The gap is 1/8, and the claim on keys allows 1/2. -/
theorem keyed_gap : let f (_ : Fin 4 → Bool) (_ : Unit) (x : Bool) := show' (Z := Fin 4) x
    let p := peek (0 : Fin 4) fun b (r : Option Bool) => r = some b; let ν := fun _ : Fin 4 => unif Bool
    let a := won ((unif (Unit → Fin 4)).bind fun κ => play Empty.elim True (pi ν) (fun g s => f g s (g (κ s))) p)
    let b := won (play Empty.elim True (pi ν) (fun g s => (unif Bool).bind (f g s)) p)
    a = 5 / 8 ∧ b = 1 / 2 ∧ |a - b| ≤ 1 / 2 := by
  intro f p ν a b
  refine ⟨?_, ?_, ?_⟩
  · have (k : Fin 4) : mean (pi ν) (fun g => ind (g k = g 0)) = ind (k = 0) * 2⁻¹ + 2⁻¹ := by
      by_cases e : k = 0
      · simp [e, ind, ENNReal.inv_two_add_inv_two]
      · rw [Tape.pi_update _ k]; simp [e, Ne.symm e, ind_neg, ν]
        exact (mean_congr _ fun v _ => (bit_at (0 : Fin 4) fun b => ind (v = b)).trans (coin' v)).trans (Common.mean_const ..)
    simp only [a, won, mean_bind, p, won_peek, f, show', mean_pure, Option.some.injEq, this]
    have e (a : Unit → Fin 4) : a () = 0 ↔ a = 0 := ⟨fun h => funext fun _ => h, fun h => h ▸ rfl⟩
    simp only [e, mean_add_const, mean_mul_const, one_point]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]; norm_num
  · simp only [b, won, p, won_peek, f, show', mean_bind, mean_pure, Option.some.injEq, coin, Common.mean_const]
    norm_num
  · have := keyed _ _ _ _ _ Unit (Fin 4) Bool _ _ Empty.elim ν (unif Bool) (fun κ _ => κ) (fun _ _ => id) id f p 0 0 0 1 (peek_plays ..)
      (fun _ _ _ _ h => ⟨h, rfl⟩) (fun _ _ => PMF.map_id _) fun _ _ _ _ _ => rfl
    rw [root] at this; convert this using 3; simp only [a, id]; congr!
/-- If a request also reads the point of the coins, a player with no call tells them from fresh coins, where the bound is zero. -/
theorem keyed_needs : let f (g : Unit → Bool) (_ : Unit) (x : Bool) := show' (Z := Unit) (x, g ())
    let p : Asker (fun _ : Empty => Unit) (fun _ : Unit => Bool) Unit Unit (Bool × Bool) Prop :=
      (fun r => ∃ x, r = some (x, x)) <$> call (R := Ask.Reply _ _ _) (Ask.prove () ()); let ν := fun _ : Unit => unif Bool
    Plays 0 0 0 0 p ∧ won ((unif (Unit → Unit)).bind fun κ => play Empty.elim True (pi ν) (fun g s => f g s (g (κ s))) p) = 1 ∧
    won (play Empty.elim True (pi ν) (fun g s => (unif Bool).bind (f g s)) p) = 1 / 2 := by
  intro f p ν
  have run (serve : _ → Unit → PMF (Out _ _ Unit)) : mean (play Empty.elim True (pi ν) serve p) (fun r => ind r.1) =
      mean (pi ν) fun g => mean (serve g ()) fun r => ind (∃ x, r.reply = some (x, x)) :=
    (mean_bind ..).trans (mean_congr _ fun g _ => (mean_bind ..).trans ((mean_map ..).trans (mean_congr _ fun _ _ => mean_pure ..)))
  refine ⟨.classical ⟨le_rfl, fun _ => trivial⟩, ?_, ?_⟩
  · simp [won, mean_bind, run, f, show', ind_pos]
  · have (x y : Bool) : (∃ z, some (x, y) = some (z, z)) ↔ x = y := by revert x y; decide
    simp only [won, mean_bind, run, f, show', mean_pure, this, coin, Common.mean_const]; norm_num
/-- Two requests take slots among four. They meet with chance 1/4, and the claim on books allows 1/2. -/
theorem spoils_gap :
    let serve (_ : Empty → Unit) (_ : Unit) : PMF (Out (fun _ : Empty => Unit) Unit (Fin 4)) := (unif _).map fun k => ⟨none, some k, fun _ => none, False⟩
    let r : Asker (fun _ : Empty => Unit) (fun _ : Empty => Unit) Unit Unit Unit _ := call (Ask.prove () ())
    let x := lost (play Empty.elim False (.pure Empty.elim) serve (r >>= fun _ => r)); x = 1 / 4 ∧ x ≤ 1 / 2 := by
  intro serve r x
  refine ⟨?_, (spoils _ _ _ _ _ _ _ _ _ _ _ serve (r >>= fun _ => r) 2 0 (1 / 4) le_rfl (by norm_num) ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    (fun _ _ => by simp [serve, mean_map, ind]) fun _ _ l _ _ => ?_).trans_eq (by norm_num)⟩
  · have : mean (play Empty.elim False (.pure Empty.elim) serve (r >>= fun _ => r)) (fun r => ind (Bad r.2)) =
        mean (unif (Fin 4)) fun k => mean (unif (Fin 4)) fun k' => ind (k' = k) := by
      refine (mean_bind ..).trans ((mean_pure ..).trans ((mean_bind ..).trans ((mean_map ..).trans ((mean_map ..).trans (mean_congr _ fun k _ => ?_)))))
      simp [r, lawWith_call, desk, serve, mean_map, Bad]
    simp only [x, lost, this, one_point, Common.mean_const]; norm_num
  · rw [mean_map]
    clear ‹False → _› ‹∀ y ∈ l, _›
    induction l with
    | nil => simp [ind]
    | cons y l ih =>
      refine (mean_mono _ (g' := fun k => ind (k ∈ y.2.key) + ind (∃ k' ∈ some k, ∃ y ∈ l, k' ∈ y.2.key)) fun k _ =>
        (ind_mono (by simp)).trans (ind_or_le ..)).trans ?_
      rw [mean_add, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
      refine add_le_add ih ?_
      cases y.2.key with
      | none => simp [ind]
      | some k => simpa [eq_comm] using (one_point (Fin 4) k).le
/-- A new value at a point that another point names leaves the law as it was. At a point that names itself it does not. -/
theorem overwrite_needs : let new {Z : Type} [Fintype Z] (pos : (Z → Bool) → Unit → Z) := (pi fun _ => unif Bool).bind fun g =>
      (pi fun _ : Unit => unif Bool).map fun y z => if e : ∃ i, pos g i = z then y e.choose else g z
    (new fun g _ => some (g none)) = (pi fun _ => unif Bool) ∧ mean (new fun g _ => g false) (fun g => ind (g false = true)) = 2⁻¹ + 2⁻¹ * 2⁻¹ := by
  intro new
  refine ⟨.trans ?_ (overwrite _ Unit (fun _ => Bool) (fun _ => unif Bool) (·.isSome) (fun g _ => some (g none)) (fun _ _ _ _ => rfl)
    (fun _ _ => rfl) fun g g' h => by rw [h none (by simp)]), ?_⟩
  · simp only [new, eq_rec_constant]
  · simp only [new, mean_bind, mean_map, exists_const]
    refine .trans (mean_congr _ fun g _ => ?_) ((bit_at false fun b => if b then 1 else 2⁻¹).trans ?_)
    · by_cases e : g false = true
      · simp [e, ind]
      · simpa [e] using (bit_at () fun b => ind (b = true)).trans (coin true)
    · rw [mean_unif]; simp [div_eq_mul_inv, add_mul]
/-- A host that answers true after its first true agrees with fair coins until then. The premises hold, and one call reaches the bad
state with chance 1/2. -/
theorem until_met : let h (_ _ : Unit) := (unif Bool).map (·, ())
    let h' (_ : Unit) (s : Bool) := if s then PMF.pure (true, true) else (unif Bool).map fun b => (b, b)
    (∀ x s, ∀ r ∈ (h' x s).support, s = true → r.2 = true) ∧ (∀ x s, ¬ s = true → (h' x s).map (Prod.map id fun _ => ()) = h x ()) ∧
    h' () true ≠ (h () ()).map (Prod.map id fun _ => true) ∧ mean (h' () false) (fun r => ind (r.2 = true)) = 2⁻¹ := by
  intro h h'
  refine ⟨?_, fun _ s e => ?_, fun e => ?_, by simp [h', mean_map, coin]⟩
  · rintro _ _ r hr rfl; rw [(PMF.mem_support_pure_iff ..).1 hr]
  · simp only [h', if_neg e, PMF.map_comp]; rfl
  · have := congrArg (mean · fun r => ind (r.1 = true)) e
    simp [h, h', mean_map, coin, ind_pos] at this
    exact absurd (congrArg ENNReal.toReal this) (by norm_num)
end Vrf.Late
