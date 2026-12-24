import Vrf.Hash.Lottery.Main
import Vrf.Hash.Lottery.Proof.Lose
/-! # Witnesses and pins for beacons in turn -/
noncomputable section
namespace Vrf.Hash.Lottery.Witness
open Classical Common Quantum Quantum.Textbook Vrf.Hash.Bias Function Terms
/-- The host, the game and the ideal chance, spelled out. -/
def Spelt : Prop := (∀ (X K B : Type) (β : History K B → K → PMF B) (g : X → Node) h,
    (∀ x, fixed g (turns β (.inl x) h) = .pure (g x, h)) ∧ ∀ k, fixed g (turns β (.inr k) h) = (β h k).map fun b => (b, (k, b) :: h)) ∧
  (∀ (X N : Type) (T : Terms) (e : Point Node Node Draw ↪ X) (a k : ℕ) χ W A, T.joins (N := N) (a := a) e χ W k A =
    pr (random do
      let r ← A.serve (turns χ) []
      (fun l => Distinct r.2 ∧ (∀ j, T.InTime r.2 (r.1 j).1 (r.1 j).2.1) ∧ ∃ w, W w ∧ w ⊆ l) <$>
        T.accepted e (fun i => ((pair r.2 i).1, (pair r.2 i).2, beacons r.2)) r.1) id) ∧
  ∀ (T : Terms) (a : ℕ) W, T.holds (a := a) W =
    pr (each a fun _ => T.lottery) fun L => ∃ w, W w ∧ ∀ z ∈ w, ∃ n, ⟨z.1.2, n, z.2⟩ ∈ L z.1.1
/-- Epochs have two slots and windows two epochs. Seat 0 joins in epoch 0 and keeps its key. Seat 1 joins in epoch 2, where
the second window starts, and may show from there on, once the beacon has come. Joining in epoch 1 does not open epoch 1. -/
def Joining : Prop := ∀ (u v v' : Node × Node) (b₀ b₁ b₂ : Node),
  let T : Terms := ⟨8, 4, 2, 2, 0, half, by decide, by decide, by decide, by decide⟩
  let h : History (Post 2 Unit) Node := [((![some v', some v], ()), b₂), ((![none, none], ()), b₁), ((![some u, none], ()), b₀)]
  let h' : History (Post 2 Unit) Node := [((![none, some v], ()), b₁), ((![some u, none], ()), b₀)]
  (joined h 0 = some (u, 0) ∧ joined h 1 = some (v, 2) ∧ pair h 0 = u ∧ pair h 1 = v) ∧
  (beacons h 0 = b₀ ∧ beacons h 1 = b₁ ∧ beacons h 2 = b₂) ∧ (Distinct h ↔ u ≠ v) ∧
  (T.InTime h 0 0 ∧ T.InTime h 0 5 ∧ T.InTime h 1 4 ∧ T.InTime h 1 5 ∧ ¬ T.InTime h 1 3 ∧ ¬ T.InTime h 0 6) ∧
  T.InTime h' 0 3 ∧ ¬ T.InTime h' 1 2 ∧ ¬ T.InTime [] (N := Unit) (0 : Fin 2) 0
/-- Uniform beacons meet the premise, also if the message shifts them. -/
def Fed : Prop := ∀ (K : Type) (f : History K Node → K → Node) h c b, pr ((unif Node).map (· + f h c)) (· = b) ≤ 1 / 2 ^ 256
/-- The claim at the rows of the page, with uniform beacons that messages shift, any number of seats and both budgets. -/
def TurnRows : Prop := ∀ T ∈ [oneBeacon, oneChain, eightChains, sixteenChains],
  ∀ (X N : Type) (e : Point Node Node Draw ↪ X) (a k : ℕ)
  (f : History (Post a N) Node → Post a N → Node) W, let P := T.joins e (fun h c => (unif Node).map (· + f h c)) W k
  let ε := T.holds W + a * T.slots * T.slip
  Both Sum.isLeft (fun A q => let N : ℝ := q + k * T.checks + a; P A ≤ ε + 3 * N ^ 2 / 2 ^ 256 + N / 2 ^ 256)
    fun A q => let N : ℝ := q + k * T.checks + a; √(P A) ≤ √ε + √(30 * N ^ 3 / 2 ^ 256) + 2 * √(N / 2 ^ 236)

variable {X α : Type} (e : Point Node Node Draw ↪ X)
abbrev Turner (X : Type) := Owner X Node (Post 1 Bool) Node
def both (b b' : Node) : Beacons := update (update (fun _ _ => 0) 0 b) 1 b'
/-- The owner joins in epoch 0, waits for the second beacon, and claims slot 1. -/
def turner : Turner X (Fin 1 → Fin 1 × (small 1 half).Claim) := do
  let H (p : Point Node Node Draw) : Turner X Node := .ask (.inl (e p)) .ret
  let seed ← sample (unif Node); let pk ← ChainTree.key H (small 1 half).shape seed
  let b : Node ← .ask (.inr (fun _ => some (pk, fun _ => 0), false)) .ret
  let b' : Node ← .ask (.inr (fun _ => none, false)) .ret
  let z ← (small 1 half).claim H seed pk (fun _ => 0) (both b b') (1 : Fin 2) half
  pure fun _ => (0, (1 : Fin 2), half, (chosen seed z z).2)
def one (l : List ((Fin 1 × ℕ) × Node)) : Prop := ∃ y, l = [((0, 1), y)]
/-- The ideal chance is 1/2, and an honest owner has it under uniform beacons. -/
def Plays : Prop := ∀ (X : Type) (e : Point Node Node Draw ↪ X), let T := small 1 half
  T.holds one = 1 / 2 ∧ 1 / 2 - 2 ^ (-200 : ℤ) ≤ T.joins e (fun _ _ => unif Node) one 1 (turner e)

theorem fed : Fed := fun K f h c b => by
  rw [pr_map, ← card_node, ← pr_eq_value (b - f h c)]
  exact pr_mono _ fun _ => eq_sub_of_add_eq
theorem atTurnRows (claim : InTurn) : TurnRows := fun T hT X N e a k f W => by
  have b := claim X N T e a k _ W (1 / 2 ^ 256) (by positivity) (fed _ f)
  refine ⟨fun A q h => (b.1 A q h).trans_eq (by push_cast; ring), fun A q d n h => (b.2 A q d n h).trans ?_⟩
  have : ((T.slots / T.epoch : ℕ) : ℝ) ≤ 2 ^ 20 := by
    have : T.slots = 2 ^ 20 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hT; rcases hT with rfl | rfl | rfl | rfl <;> rfl
    exact_mod_cast (Nat.div_le_self ..).trans this.le
  refine add_le_add (add_le_add le_rfl (le_of_eq (congrArg _ (by ring)))) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two)
  rw [div_eq_mul_one_div _ (2 ^ 236 : ℝ)]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right this (by positivity)).trans_eq (by norm_num)) (by positivity)
theorem joining : Joining := fun u v v' b₀ b₁ b₂ => by
  intro T h h'
  have a : joined h 0 = some (u, 0) ∧ joined h 1 = some (v, 2) ∧ joined h' 0 = some (u, 0) ∧ joined h' 1 = some (v, 1) :=
    ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨fun d k => absurd (d 0 1 _ a.1 _ a.2.1 k) (by decide), fun k i j => ?_⟩, ?_⟩
  · fin_cases i <;> fin_cases j <;> rintro _ ⟨⟩ _ ⟨⟩ e <;> first | rfl | exact absurd e k | exact absurd e.symm k
  simp only [InTime, a]; simp [T, h, h']
def servedIn (χ : History (Post 1 Bool) Node → Post 1 Bool → PMF Node) (H : X → Node) : Sim (Turner X) Id where
  rel p a := ∀ st, fixed H (p.serve (turns χ) st) = .pure (a, st)
  pure _ _ := rfl
  bind := fun {_ _ _ a _ _} h k st => by rw [serve_seq, fixed_seq, h, PMF.pure_bind]; exact k a st
def waits (β : Beacons) (_ : Bool) : Reading := ⟨small 1 half, both (β 0) (β 1), (1 : Fin 2), half⟩
theorem mean_two (φ : Node → Node → ENNReal) : Common.mean (twoBeacons default) (fun β => φ (β 0) (β 1)) =
    Common.mean (unif Node) fun b => Common.mean (unif Node) (φ b) := by
  rw [twoBeacons, Common.mean_map, ← mean_unif_prod (g := fun u => φ u.1 u.2), ← mean_unif_congr (finTwoArrowEquiv Node)]; rfl
theorem holds_one (v : Option Node) : Holds one [v.map ((0, 1), ·)].reduceOption ↔ v ≠ none := by
  cases v with
  | none => exact ⟨fun ⟨_, ⟨y, k⟩, a⟩ => by simp [k] at a, fun k => (k rfl).elim⟩
  | some y => exact ⟨fun _ => nofun, fun _ => ⟨_, ⟨y, rfl⟩, List.Subset.refl _⟩⟩
theorem shown_iff (g : Fn) (k b c b' π) :
    let h : History (Post 1 Bool) Node := [((fun _ => none, c), b'), ((fun _ => some (k, fun _ => 0), false), b)]
    (Distinct h ∧ (∀ _ : Fin 1, S.InTime h 0 1) ∧ Holds one (S.acceptedI (fun i => ((pair h i).1, (pair h i).2, beacons h))
      (fun _ : Fin 1 => (0, (1 : Fin 2), half, π)) g)) = (S.verify (M := Id) g k (fun _ => 0) (both b b') (1 : Fin 2) half π ≠ none) := by
  intro h
  rw [show (fun i => ((pair h i).1, (pair h i).2, beacons h)) = fun _ => (k, fun _ => 0, both b b') from rfl]
  exact propext ((and_iff_right fun _ _ _ _ _ _ _ => Subsingleton.elim ..).trans
    ((and_iff_right fun _ => ⟨one_lt_two, _, rfl, le_rfl⟩).trans (holds_one _)))
abbrev tries (g : Fn) (seed b b' : Node) := S.claim (M := Id) g seed (pkOf g seed) (fun _ => 0) (both b b') (1 : Fin 2) half
def passes (g : Fn) (seed b b' : Node) (π : Ticket) : Prop :=
  S.verify (M := Id) g (pkOf g seed) (fun _ => 0) (both b b') (1 : Fin 2) half π ≠ none
theorem accepted_waits (g seed β) : Accepted waits g seed β =
    passes g seed (β 0) (β 1) (chosen seed (tries g seed (β 0) (β 1)) (tries g seed (β 0) (β 1))).2 := rfl
theorem joins_eq : S.joins e (fun _ _ => unif Node) one 1 (turner e) =
    steersWith twoBeacons slotOne (checkWith e waits) (chooser e waits) := by
  rw [steersWith, Bias.steers, late_eq]
  refine le_antisymm (pr_le_of (random_le fun H => le_of_eq ?_)) (pr_le_of (random_le fun H => le_of_eq (Eq.symm ?_))) <;>
  · generalize hχ : (fun (_ : History (Post 1 Bool) Node) (_ : Post 1 Bool) => unif Node) = χ
    have h (x) : (servedIn χ H).rel (.ask (.inl (e x)) .ret) ((H ∘ e) x) := fun _ => rfl
    have c (seed β st) := S.sim_claim (servedIn χ H) h seed (pkOf (H ∘ e) seed) (fun _ => 0) β (1 : Fin 2) half st
    have k (seed st) := ChainTree.sim_key (servedIn χ H) h S.shape seed st
    have m (c h) : fixed H ((Prog.ask (.inr c) .ret : Turner X Node).serve (turns χ) h) = (χ h c).map fun b => (b, (c, b) :: h) :=
      congrArg (χ h c).bind (funext fun _ => rfl)
    simp only [turner, serve_seq, serve_sample, fixed_seq, fixed_map, fixed_sample, Common.mean_bind, Common.mean_map, c, k, m,
      Common.mean_pure, serve_pure, fixed_after, fixed_accepted, id]
    refine mean_congr _ fun seed _ => ?_
    subst hχ
    simp only [accepted_waits]
    rw [mean_two fun b b' => Common.ind (passes (H ∘ e) seed b b' (chosen seed (tries (H ∘ e) seed b b') (tries (H ∘ e) seed b b')).2)]
    exact mean_congr _ fun b _ => mean_congr _ fun b' _ => (Common.mean_pure ..).trans (congrArg Common.ind (shown_iff ..))
theorem pick_cell (G : S.In → Node) (b b' : Node) : bit (G (cellOf (if bit (G (cellOf 0 0 b)) then 1 else 0) 1 b')) = true ↔
    (if bit (G (cellOf 0 0 b)) then bit (G (cellOf 1 1 b')) else bit (G (cellOf 0 1 b'))) = true := by split <;> rfl
theorem plays : Plays := fun X e => by
  intro T
  have half' : T.holds one = 1 / 2 := by
    rw [Terms.holds, pr_mean]
    show (Common.mean (PMF.bind _ fun a => (PMF.pure _).bind _) _).toReal = _
    simp only [PMF.pure_bind, Common.mean_bind]
    refine Eq.trans (b := (ENNReal.ofReal (1 / 2)).toReal) (congrArg _ ((mean_congr _ fun L _ => ?_).trans
      (ideal_half 1 (by decide)))) (by norm_num)
    refine (Common.mean_pure ..).trans (congrArg Common.ind (propext ?_))
    exact ⟨fun ⟨_, ⟨y, k⟩, a⟩ => ⟨y, a ((0, 1), y) (by simp [k])⟩,
      fun ⟨y, a⟩ => ⟨_, ⟨y, rfl⟩, fun z k => by cases List.mem_singleton.1 k; exact a⟩⟩
  have w : 1 / 2 ≤ steersWith twoBeacons slotOne (checkWith e waits) (chooser e waits) + 2 ^ (-200 : ℤ) := by
    let c (β : Beacons) := ![cellOf 0 0 (β 0), cellOf 0 1 (β 1), cellOf 1 1 (β 1)]
    let E (u : Fin 3 → Bool) : Prop := if u 0 then u 2 else u 1
    refine (steers_near e waits (fun _ _ => ⟨_, _, _, _, _, _, _, rfl⟩) (fun G β => E fun i => bit (G (c β i))) (x := 1 / 2)
      (fun g seed β => or_self_iff.trans (won_one.trans (pick_cell _ (β 0) (β 1)))) fun β => ?_).2
    · rw [count unif_bit (s := c β), show (Finset.univ.filter E).card = 4 by decide]; · norm_num
      intro i j h
      have a := congrArg (fun x : S.In => (x.1.2.val, x.2.epoch.val)) h
      fin_cases i <;> fin_cases j <;> first | rfl | cases a
  exact ⟨half', by rw [show T.joins e _ _ _ _ = _ from joins_eq e]; exact sub_le_iff_le_add.2 w⟩
theorem turnWitnesses : Spelt ∧ Joining ∧ Fed ∧ TurnRows ∧ Plays :=
  ⟨⟨fun _ _ _ β _ h => ⟨fun _ => rfl, fun k => congrArg (β h k).bind (funext fun _ => rfl)⟩,
    fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩,
    joining, fed, atTurnRows inTurns, plays⟩
end Vrf.Hash.Lottery.Witness
