import Vrf.Math.Late.Witness
/-! # A game with free calls and bad states, and cases for renaming -/
noncomputable section
namespace Vrf.Late.Witness
open Classical Common Common.Subgaussian Vrf.Qrom Function
open scoped ENNReal
variable (Z : Type) [Fintype Z] [Nonempty Z]

/-- One cell holds a point. The counted call inl z asks whether it is z, and inr none is a free oracle call. The message
true opens the cell. The message false spoils the state, and then the two kinds of answers differ at every point. -/
abbrev trap : Game (fun _ : Z ⊕ Option Bool => Prop) fun _ : Unit => Z where
  τ := Option Z × Bool
  start := (none, false)
  early x t c := ∀ z, x = .inl z → t.2 ∨ z = c ()
  late x t := ∀ z, x = .inl z → ¬ t.2 ∧ t.1 = some z
  step x t := if x = .inr (some true) then (fun v => (True, some v, t.2)) <$> call () else pure (True, t.1, true)
  Inv t T := t.1 = T ()
  bad t := t.2
def oracleCall : Z ⊕ Option Bool → Bool | .inr (some _) => false | _ => true
/-- The premises hold with the share 1/|Z|. One call at z says yes with chance 1/|Z| in the first game and never in the second.
After the cell is opened the chances are equal. After the state is spoiled they are 1 and 0, so bad states must be left out. -/
def Trapped : Prop := ∀ (Z : Type) [Fintype Z] [Nonempty Z] (z : Z), let ν (_ : Unit) := unif Z; let ε : ℝ := 1 / Fintype.card Z
  let p (m : Option Bool) : Prog (Z ⊕ Option Bool) (fun _ => Prop) Prop := call (.inr m) >>= fun _ => call (.inl z)
  let one m := mean ((trap Z).first (oracleCall Z) ν (p m)) fun r => ind r.1
  let two m := mean ((trap Z).second (oracleCall Z) ν (p m)) fun r => ind r.1
  (trap Z).Ok (oracleCall Z) Sum.isLeft ν ε ∧ (∀ m, Counted (oracleCall Z) Sum.isLeft 0 0 0 1 (p m)) ∧
  (one none = .ofReal ε ∧ two none = 0) ∧ (one (some true) = .ofReal ε ∧ two (some true) = .ofReal ε) ∧
  (one (some false) = 1 ∧ two (some false) = 0)
theorem cell (z : Z) : mean (pi fun _ : Unit => unif Z) (fun c => ind (z = c ())) = .ofReal (1 / Fintype.card Z) := by
  rw [Tape.pi_update _ (), ← one_point Z z]; simp [eq_comm]
theorem trapped : Trapped := fun Z _ _ z => by
  intro ν ε p one two
  refine ⟨⟨rfl, fun x t T _ i r hr => ?_, fun x t _ b => ?_, fun x t c _ o => ?_, fun x t T _ o i b => ?_⟩,
    fun m => .classical ⟨le_rfl.trans (Nat.zero_le _), fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · dsimp only at hr; split_ifs at hr
    · obtain ⟨⟨v, T'⟩, hy, rfl⟩ := mem_lawWith_map.1 hr
      replace hy : (v, T') ∈ (rand ν () T).support := lawWith_call (rand ν) () T ▸ hy
      cases e : T () <;> simp [rand, Env.random, e] at hy
      · obtain ⟨_, -, ⟨⟩⟩ := hy; simp
      · obtain ⟨rfl, rfl⟩ := hy; exact e.symm
    · cases mem_lawWith_pure.1 hr; exact i
  · dsimp only; split_ifs
    exacts [fun _ => b, rfl]
  · cases x <;> simp at o ⊢
  · obtain ⟨y, rfl⟩ := Sum.isLeft_iff.1 o
    replace b : t.2 = false := eq_false_of_ne_true b
    cases e : T () with
    | none => simpa [fill, e, b, i.trans e, ε] using (cell Z y).le
    | some v => simp [fill, e, b, i.trans e, ind, eq_comm (a := y)]
  all_goals simp [one, two, p, Game.first, Game.second, oracleCall, call, bind, Prog.bind, lawWith, fixed, Law.map_eq, Env.random, ε, ν, pure]
  exacts [by simpa using cell Z z, by simpa [eq_comm (a := z)] using cell Z z, by simpa using one_point Z z]

/-- The answer at none names the point that is overwritten. If the overwritten points name it themselves, the law changes: the
value at true is then true with chance 1/4. -/
def Named : Prop := (let pos (g : Option Bool → Bool) (_ : Unit) := some (g none)
    (∀ g, Injective (pos g)) ∧ (∀ g i, pos g i ≠ none) ∧ (∀ g g', (∀ z, ¬ z ≠ none → g z = g' z) → pos g = pos g') ∧
    pos (fun _ => true) ≠ pos fun _ => false) ∧
  let pos (g : Bool → Bool) (_ : Unit) := g true
  mean ((pi fun _ => unif Bool).bind fun g => (pi fun _ => unif Bool).map fun y z =>
    if e : ∃ i, pos g i = z then y e.choose else g z) (fun g => ind (g true = true)) = 1 / 4
theorem named : Named := by
  refine ⟨⟨fun _ _ _ _ => rfl, by simp, fun g g' h => by simp [h none], fun e => by simpa using congrFun e ()⟩, ?_⟩
  have e (g : Bool → Bool) (y : Unit → Bool) : ind ((if e : ∃ _ : Unit, g true = true then y e.choose else g true) = true) =
      ind (true = g true) * ind (true = y ()) := by rw [← ind_and]; cases h : g true <;> simp [eq_comm (a := true)]
  simp only [mean_bind, mean_map, e, mean_mul, mean_mul_const, cell]
  rw [Tape.pi_update _ true]
  simp only [update_self, mean_const, funext fun b : Bool => ind_congr (eq_comm (a := true) (b := b)), one_point]
  rw [← ENNReal.ofReal_mul (by positivity)]; norm_num [ENNReal.ofReal_div_of_pos]

/-- The first host always answers false. The second answers its state, which a coin may set at each call. On two calls the
second answer differs with chance 1/2, and the upper bound is met: 1 = 1/4 + 3/4. -/
def Parted : Prop := let h (_ _ : Unit) : PMF (Bool × Unit) := .pure (false, ())
  let h' (_ : Unit) (s : Bool) : PMF (Bool × Bool) := (unif Bool).map fun b => (s, s || b)
  let p : Prog Unit (fun _ => Bool) Bool := call () >>= fun _ => call ()
  (∀ x s, ∀ r ∈ (h' x s).support, s = true → r.2 = true) ∧ (∀ x s, ¬ s = true → (h' x s).map (Prod.map id fun _ => ()) = h x ()) ∧
  mean (lawWith h p ()) (fun r => ind (r.1 = false)) = 1 ∧ mean (lawWith h' p false) (fun r => ind (r.1 = false)) = 1 / 2 ∧
  mean (lawWith h' p false) (fun r => ind (r.1 = false) * ind (¬ r.2 = true)) = 1 / 4 ∧ mean (lawWith h' p false) (fun r => ind (r.2 = true)) = 3 / 4
theorem parted : Parted := by
  refine ⟨fun _ s r m e => ?_, fun _ s e => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; simp [e]
  · rw [PMF.map_comp, eq_false_of_ne_true e]; exact PMF.map_const ..
  all_goals
    simp [call, bind, Prog.bind, lawWith, mean_unif, ind, Finset.filter_insert, Finset.filter_singleton]
  all_goals exact (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).1 (by simp (disch := finiteness) [ENNReal.toReal_add]; try norm_num)
end Vrf.Late.Witness
