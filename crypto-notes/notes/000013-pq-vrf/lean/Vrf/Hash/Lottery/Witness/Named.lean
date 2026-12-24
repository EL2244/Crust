import Vrf.Hash.Lottery.Witness.Turns
/-! # Beacons in turn: the definitions at every length, the whole claim, and an owner who names its beacon -/
noncomputable section
namespace Vrf.Hash.Lottery.Witness
open Classical Common Quantum Quantum.Textbook Vrf.Hash.Bias Function Terms
/-- Joining, beacons, pairs and both conditions, for all histories, seats and terms. -/
def Recorded : Prop := ∀ (a : ℕ) (N : Type) (T : Terms) (h : History (Post a N) Node) (c : Post a N) (b : Node) (i : Fin a),
  (joined ([] : History (Post a N) Node) i = none ∧ (∀ u ∈ joined h i, joined ((c, b) :: h) i = some u ∧ pair h i = u.1) ∧
    (joined h i = none → joined ((c, b) :: h) i = (c.1 i).map (·, h.length))) ∧
  (beacons ((c, b) :: h) h.length = b ∧ ∀ j, j ≠ h.length → beacons ((c, b) :: h) j = beacons h j) ∧
  (Distinct h ↔ ∀ i i' u j j', joined h i = some (u, j) → joined h i' = some (u, j') → i = i') ∧
  ∀ t, T.InTime h i t ↔ t / T.epoch < h.length ∧ ∃ u j, joined h i = some (u, j) ∧ j * T.epoch ≤ t / T.window * T.window
/-- The claim with its terms written out, for all terms, notes, laws of the beacons and μ. -/
def Whole : Prop := ∀ (X N : Type) (T : Terms) (e : Point Node Node Draw ↪ X) (a k : ℕ) χ W (μ : ℝ),
  0 ≤ μ → (∀ h c b, pr (χ h c) (· = b) ≤ μ) → let P := T.joins (N := N) (a := a) e χ W k; let ε := T.holds W + a * T.slots * T.slip
  Both Sum.isLeft (fun A q => let n : ℝ := q + k * T.checks + a; P A ≤ ε + 3 * n ^ 2 / 2 ^ 256 + n * μ)
    fun A q => let n : ℝ := q + k * T.checks + a; √(P A) ≤ √ε + √(30 * n ^ 3 / 2 ^ 256) + 2 * √(n * (T.slots / T.epoch : ℕ) * μ)

variable {X α : Type} (e : Point Node Node Draw ↪ X)
def mark (b : Bool) : Node := fun _ => if b then 1 else 0
/-- The owner tries slot 1 under both values of its second note, joins in time, and sends the note that wins. -/
def namer : Turner X (Fin 1 → Fin 1 × (small 1 half).Claim) := do
  let H (p : Point Node Node Draw) : Turner X Node := .ask (.inl (e p)) .ret
  let seed ← sample (unif Node); let pk ← ChainTree.key H (small 1 half).shape seed
  let go (b : Bool) := (small 1 half).claim H seed pk (fun _ => 0) (both (mark false) (mark b)) (1 : Fin 2) half
  let y ← go true; let z ← go false
  let _ : Node ← .ask (.inr (fun _ => some (pk, fun _ => 0), false)) .ret
  let _ : Node ← .ask (.inr (fun _ => none, (chosen seed y z).1)) .ret
  pure fun _ => (0, (1 : Fin 2), half, (chosen seed y z).2)
/-- If the note fixes the beacon, 64 hashes gain a quarter on the ideal lottery, up to 2^-200. -/
def Named : Prop := ∀ (X : Type) (e : Point Node Node Draw ↪ X), let T := small 1 half
  Law.Calls Sum.isLeft (namer e) 64 ∧ T.holds one + 1 / 4 - 2 ^ (-200 : ℤ) ≤ T.joins e (fun _ c => .pure (mark c.2)) one 1 (namer e)

theorem recorded : Recorded := fun a N T h c b i => by
  refine ⟨⟨rfl, fun u k => ?_, fun k => ?_⟩, ⟨update_self .., fun j k => update_of_ne k ..⟩, ?_, fun t => and_congr_right' ?_⟩
  · have k : joined h i = some u := k
    exact ⟨by rw [joined, k]; rfl, by rw [pair, k]; rfl⟩
  · rw [joined, k]; exact Option.none_or
  · exact ⟨fun d i i' u j j' k k' => d i i' _ k _ k' rfl, fun d i i' u k u' k' r => d i i' u.1 u.2 u'.2 k (r ▸ k')⟩
  · exact ⟨fun ⟨u, k, l⟩ => ⟨u.1, u.2, k, l⟩, fun ⟨_, _, k, l⟩ => ⟨_, k, l⟩⟩
theorem whole (claim : InTurn) : Whole := fun X N T e a k χ W μ h0 hμ => by
  have b := claim X N T e a k χ W μ h0 hμ
  refine ⟨fun A q h => (b.1 A q h).trans_eq (by push_cast; ring), fun A q d n h => (b.2 A q d n h).trans_eq ?_⟩
  congr 3 <;> ring
def naming (_ : Beacons) (b : Bool) : Reading := ⟨small 1 half, both (mark false) (mark b), (1 : Fin 2), half⟩
abbrev best (g : Fn) (seed : Node) := chosen seed (tries g seed (mark false) (mark true)) (tries g seed (mark false) (mark false))
theorem accepted_naming (g seed β) : Accepted naming g seed β = passes g seed (mark false) (mark (best g seed).1) (best g seed).2 := rfl
theorem names_eq : S.joins e (fun _ c => .pure (mark c.2)) one 1 (namer e) =
    steersWith twoBeacons slotOne (checkWith e naming) (chooser e naming) := by
  rw [steersWith, Bias.steers, late_eq]
  refine le_antisymm (pr_le_of (random_le fun H => le_of_eq ?_)) (pr_le_of (random_le fun H => le_of_eq (Eq.symm ?_))) <;>
  · generalize hχ : (fun (_ : History (Post 1 Bool) Node) (c : Post 1 Bool) => PMF.pure (mark c.2)) = χ
    have h (x) : (servedIn χ H).rel (.ask (.inl (e x)) .ret) ((H ∘ e) x) := fun _ => rfl
    have c (seed β st) := S.sim_claim (servedIn χ H) h seed (pkOf (H ∘ e) seed) (fun _ => 0) β (1 : Fin 2) half st
    have k (seed st) := ChainTree.sim_key (servedIn χ H) h S.shape seed st
    have m (c h) : fixed H ((Prog.ask (.inr c) .ret : Turner X Node).serve (turns χ) h) = .pure (mark c.2, (c, mark c.2) :: h) :=
      (congrArg (χ h c).bind (funext fun _ => rfl)).trans (by rw [← hχ]; exact PMF.pure_map ..)
    simp only [namer, serve_seq, serve_sample, fixed_seq, fixed_map, fixed_sample, Common.mean_bind, Common.mean_map, c, k, m,
      Common.mean_pure, serve_pure, fixed_after, fixed_accepted, id]
    refine mean_congr _ fun seed _ => ?_
    simp only [accepted_naming, Common.mean_const, best, tries, pkOf]
    generalize chosen seed _ _ = σ
    exact (Common.mean_pure ..).trans (congrArg Common.ind (shown_iff ..))
/-- The owner's code as a program on the oracle. -/
def liftedIn : Sim (Turner X) (Program X Node) where
  rel p p' := p = p'.via fun x => .ask (.inl x) .ret
  pure _ := rfl
  bind := fun {_ _ _ _ _ _} h k => by rw [Common.via_bind, h, funext k]
theorem liftedIn_calls {p : Turner X α} {p' n} (h : liftedIn.rel p p') (k : Law.Plain (fun _ => true) p' n) :
    Law.Calls Sum.isLeft p n := by
  rw [show p = _ from h, ← one_mul n]
  exact Hop.calls_via k.calls fun _ => ⟨le_rfl, fun _ => trivial⟩
theorem named : Named := fun X e => by
  intro T
  have h (x) : liftedIn.rel (.ask (.inl (e x)) .ret) (oracle e x) := rfl
  have c (seed pk β) := liftedIn_calls (sim_claim S liftedIn h seed pk (fun _ => 0) β (1 : Fin 2) half)
    ((plain_claim S e ..).mono (show _ ≤ 23 by simp [small, shape, per, makes]))
  refine ⟨Hop.calls_le (Hop.calls_sample (n := 0) _) (fun seed => Hop.calls_add
    (liftedIn_calls (ChainTree.sim_key liftedIn h ..) (S.plain_key e _)) fun pk => Hop.calls_add (c ..) fun _ => Hop.calls_add (c ..)
      fun _ => show Law.Calls _ _ 0 from ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) (by decide), ?_⟩
  let c := ![cellOf 0 0 (mark false), cellOf 0 1 (mark true), cellOf 1 1 (mark true), cellOf 0 1 (mark false), cellOf 1 1 (mark false)]
  let E (u : Fin 5 → Bool) : Prop := (if u 0 then u 2 else u 1) ∨ if u 0 then u 4 else u 3
  have w : 3 / 4 ≤ steersWith twoBeacons slotOne (checkWith e naming) (chooser e naming) + 2 ^ (-200 : ℤ) := by
    refine (steers_near e naming (fun _ _ => ⟨_, _, _, _, _, _, _, rfl⟩) (fun G _ => E fun i => bit (G (c i))) (x := 3 / 4)
      (fun g seed β => or_congr (won_one.trans (pick_cell _ _ (mark true))) (won_one.trans (pick_cell _ _ (mark false)))) fun β => ?_).2
    rw [count unif_bit (s := c), show (Finset.univ.filter E).card = 24 by decide]; · norm_num
    intro i j h
    have a := congrArg (fun x : S.In => (x.1.2.val, x.2.epoch.val)) h
    have b := congrArg (fun x : S.In => x.2.beacon 0) h
    fin_cases i <;> fin_cases j <;> first | rfl | (simp [c, mark] at b; done) | cases a
  rw [show T.joins e _ _ _ _ = _ from names_eq e, (plays X e).1]; linarith
theorem namedWitnesses : Recorded ∧ Whole ∧ Named := ⟨recorded, whole inTurns, named⟩
end Vrf.Hash.Lottery.Witness
