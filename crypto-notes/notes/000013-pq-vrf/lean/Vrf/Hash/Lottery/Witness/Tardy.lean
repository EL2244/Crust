import Vrf.Hash.Lottery.Witness.Named
/-! # Beacons in turn: a key that joins after its beacons -/
noncomputable section
namespace Vrf.Hash.Lottery.Witness
open Classical Common Quantum Quantum.Textbook Vrf.Hash.Bias Function Terms
variable {X : Type} (e : Point Node Node Draw ↪ X)
/-- The slot's beacon has come, and the seat has a key, named at any time. -/
def AnyTime (h : History (Post 1 Bool) Node) (i : Fin 1) (t : ℕ) : Prop := t < h.length ∧ joined h i ≠ none
/-- The owner waits for both beacons, tries slot 1 under the account 1, and joins with the account 1 if it wins and 0 if not. -/
def later (seed : Node) : Turner X (Fin 1 → Fin 1 × (small 1 half).Claim) := do
  let H (p : Point Node Node Draw) : Turner X Node := .ask (.inl (e p)) .ret
  let pk ← ChainTree.key H (small 1 half).shape seed
  let b : Node ← .ask (.inr (fun _ => none, false)) .ret
  let b' : Node ← .ask (.inr (fun _ => none, false)) .ret
  let y ← (small 1 half).claim H seed pk (mark true) (both b b') (1 : Fin 2) half
  let b'' : Node ← .ask (.inr (fun _ => some (pk, mark y.isSome), false)) .ret
  let z ← (small 1 half).claim H seed pk (mark y.isSome) (update (both b b') 2 b'') (1 : Fin 2) half
  pure fun _ => (0, (1 : Fin 2), half, (chosen seed z z).2)
def tardy : Turner X (Fin 1 → Fin 1 × (small 1 half).Claim) := sample (unif Node) >>= later e
/-- Under uniform beacons, if keys may join at any time, 64 hashes gain a quarter on the ideal lottery, up to 2^-200. -/
def Tardy : Prop := ∀ (X : Type) (e : Point Node Node Draw ↪ X), let T := small 1 half
  Law.Calls Sum.isLeft (tardy e) 64 ∧ T.holds one + 1 / 4 - 2 ^ (-200 : ℤ) ≤ T.joinsWith e AnyTime (fun _ _ => unif Node) one 1 (tardy e)

abbrev cellAt (a : Node) (p : Fin 2) (k : ℕ) (b : Node) : S.In := (((0 : Fin 1), p), ⟨a, false, ix k, b⟩)
def pick (x y z : Bool) : Bool := if x then z else y
def Hit (G : S.In → Node) (a b b' : Node) : Prop :=
  pick (bit (G (cellAt a 0 0 b))) (bit (G (cellAt a 0 1 b'))) (bit (G (cellAt a 1 1 b')))
theorem won_at {g seed a β} :
    S.claim (M := Id) g seed (pkOf g seed) a β (1 : Fin 2) half ≠ none ↔ Hit (S.honest g seed) a (β 0) (β 1) := by
  refine (claim_cap S ..).trans (run_one.trans ?_)
  have x : S.skipOf (S.honest g seed) a β ⟨0, 0⟩ = S.gap (S.honest g seed (cellAt a 0 0 (β 0))) := rfl
  have b : S.skipOf (S.honest g seed) a β ⟨1, 0⟩ = S.gap (S.honest g seed (cellAt a 0 1 (β 1))) := rfl
  have c : S.skipOf (S.honest g seed) a β ⟨1, 1⟩ = S.gap (S.honest g seed (cellAt a 1 1 (β 1))) := rfl
  show S.skipOf (S.honest g seed) a β ⟨1, if S.skipOf (S.honest g seed) a β ⟨0, 0⟩ = 0 then 1 else 0⟩ = 0 ↔ _
  rw [x, gap_one, Hit, pick]
  cases bit (S.honest g seed (cellAt a 0 0 (β 0))) <;> simp [b, c, gap_one]
theorem late_of (g : Fn) (k a b b' b'' π) (v : S.verify (M := Id) g k a (update (both b b') 2 b'') (1 : Fin 2) half π ≠ none) :
    let h : History (Post 1 Bool) Node := [((fun _ => some (k, a), false), b''), ((fun _ => none, false), b'), ((fun _ => none, false), b)]
    Distinct h ∧ (∀ _ : Fin 1, AnyTime h 0 1) ∧ Holds one (S.acceptedI (fun i => ((pair h i).1, (pair h i).2, beacons h))
      (fun _ : Fin 1 => (0, (1 : Fin 2), half, π)) g) := by
  intro h
  rw [show (fun i => ((pair h i).1, (pair h i).2, beacons h)) = fun _ => (k, a, update (both b b') 2 b'') from rfl]
  exact ⟨fun _ _ _ _ _ _ _ => Subsingleton.elim .., fun _ => ⟨show 1 < 3 by decide, Option.some_ne_none _⟩, (holds_one _).2 v⟩
theorem shown {g seed a β} (no : ¬ Clash g (S.audit (noted g) seed).2) {z}
    (k : S.claim (M := Id) g seed (pkOf g seed) a β (1 : Fin 2) half = z)
    (w : z ≠ none) : S.verify (M := Id) g (pkOf g seed) a β (1 : Fin 2) half (chosen seed z z).2 ≠ none := by
  obtain ⟨c, rfl⟩ := Option.ne_none_iff_exists'.1 w
  exact Option.ne_none_iff_exists'.2 ⟨c.1, (correct S g seed).resolve_left no _ _ _ _ _ _ k⟩
theorem hits (b b' : Node) : pr (unif (S.In → Node)) (fun G => Hit G (mark true) b b' ∨ Hit G (mark false) b b') = 3 / 4 := by
  let c := ![cellAt (mark true) 0 0 b, cellAt (mark true) 0 1 b', cellAt (mark true) 1 1 b',
    cellAt (mark false) 0 0 b, cellAt (mark false) 0 1 b', cellAt (mark false) 1 1 b']
  let E (u : Fin 6 → Bool) : Prop := pick (u 0) (u 1) (u 2) ∨ pick (u 3) (u 4) (u 5)
  rw [show (fun G => _ ∨ _) = fun G : S.In → Node => E fun i => bit (G (c i)) by simp only [E, c, Hit, Matrix.cons_val],
    count unif_bit (s := c), show (Finset.univ.filter E).card = 48 by decide]; · norm_num
  intro i j h
  have a := congrArg (fun x : S.In => (x.1.2.val, x.2.epoch.val)) h
  have b := congrArg (fun x : S.In => x.2.account 0) h
  fin_cases i <;> fin_cases j <;> first | rfl | (simp [c, mark] at b; done) | cases a
/-- Both accounts are tried under the two beacons. -/
def trial (seed : Node) : Program X Node Prop := do
  let pk ← ChainTree.key (oracle e) S.shape seed; let b ← sample (unif Node); let b' ← sample (unif Node)
  let y ← S.claim (oracle e) seed pk (mark true) (both b b') (1 : Fin 2) half
  (fun z => y ≠ none ∨ z ≠ none) <$> S.claim (oracle e) seed pk (mark false) (both b b') (1 : Fin 2) half
def Either (g : Fn) (seed b b' : Node) : Prop := Hit (S.honest g seed) (mark true) b b' ∨ Hit (S.honest g seed) (mark false) b b'
theorem won_both {g seed a b b'} :
    S.claim (M := Id) g seed (pkOf g seed) a (both b b') (1 : Fin 2) half ≠ none ↔ Hit (S.honest g seed) a b b' := won_at
theorem won_more {g seed a b b' b''} :
    S.claim (M := Id) g seed (pkOf g seed) a (update (both b b') 2 b'') (1 : Fin 2) half ≠ none ↔ Hit (S.honest g seed) a b b' := won_at
theorem fixed_trial (H : X → Node) (seed) :
    fixed H (trial e seed) = (unif Node).bind fun b => (unif Node).map (Either (H ∘ e) seed b) := by
  have c (a β) := S.fixed_claim e H seed (pkOf (H ∘ e) seed) a β (1 : Fin 2) half
  simp only [trial, fixed_seq, fixed_key, fixed_sample, fixed_map, c, PMF.pure_bind, PMF.pure_map]
  exact congrArg _ (funext fun b => congrArg _ (funext fun b' => congrArg _ (propext (or_congr won_both won_both))))
theorem mean_trial : mean (random (sample (unif Node) >>= trial e)) (fun a => ind (id a)) = .ofReal (3 / 4) := by
  rw [random_factor e (F := fun g => (unif Node).bind fun seed => (unif Node).bind fun b => (unif Node).map (Either g seed b))
    fun H => by rw [fixed_seq, fixed_sample]; exact congrArg _ (funext (fixed_trial e H))]
  simp only [Common.mean_bind, Common.mean_map, id]
  iterate 3 rw [mean_comm]; refine (mean_congr _ fun _ _ => ?_).trans (Common.mean_const ..)
  rename_i seed _ b _ b' _
  exact (@mean_honest S (_) seed fun G => ind (Hit G (mark true) b b' ∨ Hit G (mark false) b b')).trans (by rw [← ofReal_pr, hits])
/-- The run of the game after the seed. -/
def judged (χ : History (Post 1 Bool) Node → Post 1 Bool → PMF Node) (seed : Node) : Program X Node Prop := do
  let r ← (later e seed).serve (turns χ) []
  (fun l => Distinct r.2 ∧ (∀ j, AnyTime r.2 (r.1 j).1 (r.1 j).2.1) ∧ Holds one l) <$>
    S.accepted e (fun i => ((pair r.2 i).1, (pair r.2 i).2, beacons r.2)) r.1
theorem judged_eq (χ) : S.joinsWith e AnyTime χ one 1 (tardy e) = pr (random (sample (unif Node) >>= judged e χ)) id := by
  unfold joinsWith inTurn tardy judged
  generalize later e = p
  simp only [serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc]
theorem either {g seed b b'} (w : Either g seed b b') :
    Hit (S.honest g seed) (mark (S.claim (M := Id) g seed (pkOf g seed) (mark true) (both b b') (1 : Fin 2) half).isSome) b b' := by
  have y := @won_both g seed (mark true) b b'
  generalize S.claim (M := Id) g seed _ (mark true) (both b b') (1 : Fin 2) half = z at y ⊢
  cases z with
  | some _ => exact y.1 nofun
  | none => exact w.resolve_left fun a => y.2 a rfl
theorem trial_le (H : X → Node) (seed) (no : ¬ Clash (H ∘ e) (S.audit (noted (H ∘ e)) seed).2) :
    mean (fixed H (trial e seed)) (fun a => ind (id a)) ≤ mean (fixed H (judged e (fun _ _ => unif Node) seed)) fun a => ind (id a) := by
  generalize hχ : (fun (_ : History (Post 1 Bool) Node) (_ : Post 1 Bool) => unif Node) = χ
  have h (x) : (servedIn χ H).rel (.ask (.inl (e x)) .ret) ((H ∘ e) x) := fun _ => rfl
  have c (a β st) := S.sim_claim (servedIn χ H) h seed (pkOf (H ∘ e) seed) a β (1 : Fin 2) half st
  have k (st) := ChainTree.sim_key (servedIn χ H) h S.shape seed st
  have m (c h) : fixed H ((Prog.ask (.inr c) .ret : Turner X Node).serve (turns χ) h) = (χ h c).map fun b => (b, (c, b) :: h) :=
    congrArg (χ h c).bind (funext fun _ => rfl)
  simp only [fixed_trial, judged, later, serve_seq, fixed_seq, fixed_map, Common.mean_bind, Common.mean_map, c, k, m,
    Common.mean_pure, serve_pure, fixed_accepted, id]
  subst hχ
  refine mean_mono _ fun b _ => mean_mono _ fun b' _ => le_mean _ fun b'' _ => le_trans (ind_mono fun w => ?_) (Eq.ge (Common.mean_pure ..))
  have v := shown no rfl ((won_more (b'' := b'')).2 (either w))
  revert v
  generalize mark (Option.isSome _) = a
  generalize (chosen seed _ _).2 = π
  exact late_of _ _ _ b b' b'' _
theorem tardy_wins : 3 / 4 ≤ S.joinsWith e AnyTime (fun _ _ => unif Node) one 1 (tardy e) + 2 ^ (-200 : ℤ) := by
  have := S.clash_rare e (fun _ => ind_le_one _) (trial_le e)
  rw [mean_trial] at this
  have := toReal_le_add_ofReal (mean_ind_ne_top _ _) (by positivity) this
  rw [ENNReal.toReal_ofReal (by norm_num), ← pr_mean, show S.audits = 14 by decide, ← judged_eq] at this
  exact this.trans (add_le_add_right (by norm_num) _)
theorem tardyWitness : Tardy := fun X e => by
  intro T
  have h (x) : liftedIn.rel (.ask (.inl (e x)) .ret) (oracle e x) := rfl
  have c (seed pk a β) := liftedIn_calls (sim_claim S liftedIn h seed pk a β (1 : Fin 2) half)
    ((plain_claim S e ..).mono (show _ ≤ 23 by simp [small, shape, per, makes]))
  have m (c) : Law.Calls Sum.isLeft (.ask (.inr c) .ret : Turner X Node) 0 := ⟨le_rfl, fun _ => trivial⟩
  refine ⟨Hop.calls_le (Hop.calls_sample (n := 0) _) (fun seed => Hop.calls_add
    (liftedIn_calls (ChainTree.sim_key liftedIn h ..) (S.plain_key e _)) fun pk => Hop.calls_add (m _) fun _ => Hop.calls_add (m _)
      fun _ => Hop.calls_add (c ..) fun _ => Hop.calls_add (m _) fun _ => Hop.calls_add (c ..)
        fun _ => show Law.Calls _ _ 0 from trivial) (by decide), ?_⟩
  rw [(plays X e).1]; linarith [tardy_wins e]
end Vrf.Hash.Lottery.Witness
