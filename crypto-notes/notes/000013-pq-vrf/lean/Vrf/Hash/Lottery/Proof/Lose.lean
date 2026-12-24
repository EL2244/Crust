import Vrf.Hash.Lottery.Proof.Small
/-! # The variants lose -/
noncomputable section
namespace Vrf.Hash.Lottery
open Classical Common Quantum.Textbook Vrf.Hash.Bias Function Terms
open scoped ENNReal
variable {X α : Type} (e : Point Node Node Draw ↪ X) (var : Beacons → Bool → Reading)
abbrev S := small 1 half
abbrev Own (X : Type) := Owner X Node (Entry 1 Unit) Beacons
abbrev hashes (p : Point Node Node Draw) : Own X Node := .ask (.inl (e p)) .ret
/-- The owner's code under a fixed hash, which keeps the game's state. -/
def served (H : X → Node) : Sim (Own X) Id where
  rel p a := ∀ st, fixed H (p.serve (register twoBeacons) st) = .pure (a, st)
  pure _ _ := rfl
  bind := fun {_ _ _ a _ _} h k st => by rw [serve_seq, fixed_seq, h, PMF.pure_bind]; exact k a st
/-- The owner's code as a program on the oracle. -/
def lifted : Sim (Own X) (Program X Node) where
  rel p p' := p = p'.via fun x => .ask (.inl x) .ret
  pure _ := rfl
  bind := fun {_ _ _ _ _ _} h k => by rw [Common.via_bind, h, funext k]
theorem lifted_calls {p : Own X α} {p' n} (h : lifted.rel p p') (k : Law.Plain (fun _ => true) p' n) : Law.Calls Sum.isLeft p n := by
  rw [show p = _ from h, ← one_mul n]
  exact Hop.calls_via k.calls fun _ => ⟨le_rfl, fun _ => trivial⟩
def Small : Prop := ∀ β b, ∃ E cap h i β' t r, var β b = ⟨small E cap h i, β', t, r⟩
abbrev pkOf (g : Fn) (seed : Node) : Node := ChainTree.key (M := Id) g S.shape seed
abbrev tried (g : Fn) (seed : Node) (β : Beacons) (b : Bool) : Option (Node × Ticket) :=
  let o := var β b; o.1.claim (M := Id) g seed (pkOf g seed) (fun _ => 0) o.2.1 o.2.2.1 o.2.2.2
def Won (g : Fn) (seed : Node) (β : Beacons) : Prop := tried var g seed β true ≠ none ∨ tried var g seed β false ≠ none
def chosen (seed : Node) : Option (Node × Ticket) → Option (Node × Ticket) → Bool × Ticket
  | some c, _ => (true, c.2)
  | none, some c => (false, c.2)
  | none, none => (false, seed, [seed])
def Accepted (g : Fn) (seed : Node) (β : Beacons) : Prop :=
  let σ := chosen seed (tried var g seed β true) (tried var g seed β false); let o := var β σ.1
  o.1.verify (M := Id) g (pkOf g seed) (fun _ => 0) o.2.1 o.2.2.1 o.2.2.2 σ.2 ≠ none
/-- The owner after its seed. -/
def rest (seed : Node) : Own X (Bool × Ticket) := do
  let pk ← ChainTree.key (hashes e) S.shape seed
  let β : Beacons ← .ask (.inr (fun _ => (pk, fun _ => 0), ())) .ret
  let go (b : Bool) := let o := var β b; o.1.claim (hashes e) seed pk (fun _ => 0) o.2.1 o.2.2.1 o.2.2.2
  let a ← go true; chosen seed a <$> go false
theorem chooser_eq : chooser e var = sample (unif Node) >>= rest e var := by
  unfold chooser rest
  refine bind_congr fun seed => bind_congr fun pk => bind_congr fun β => bind_congr fun a => ?_
  rw [← bind_pure_comp]
  refine bind_congr fun b => ?_
  cases a <;> cases b <;> rfl
theorem fixed_rest (H : X → Node) (seed : Node) : fixed H ((rest e var seed).serve (register twoBeacons) none) =
    (twoBeacons default).map fun β => (chosen seed (tried var (H ∘ e) seed β true) (tried var (H ∘ e) seed β false),
      some ((fun _ => (pkOf (H ∘ e) seed, fun _ => 0), ()), β)) := by
  have h (x) : (served H).rel (hashes e x) ((H ∘ e) x) := fun _ => rfl
  have c (β b st) := (var β b).1.sim_claim (served H) h seed (pkOf (H ∘ e) seed) (fun _ => 0) (var β b).2.1 (var β b).2.2.1 (var β b).2.2.2 st
  rw [rest, serve_seq, fixed_seq, ChainTree.sim_key (served H) h S.shape seed none, PMF.pure_bind, serve_seq, fixed_seq]
  show ((twoBeacons default).bind fun β => PMF.pure (β, some (_, β))).bind _ = _
  rw [PMF.bind_bind]
  refine congrArg _ (funext fun β => ?_)
  rw [PMF.pure_bind, serve_seq, fixed_seq, c, PMF.pure_bind, serve_map, fixed_map, c, PMF.pure_map]; rfl
theorem calls_chooser (hv : Small var) : Law.Calls Sum.isLeft (chooser e var) 64 := by
  have h (x) : lifted.rel (hashes e x) (oracle e x) := rfl
  have c (seed pk β b) : Law.Calls Sum.isLeft ((var β b).1.claim (hashes e) seed pk (fun _ => 0) (var β b).2.1 (var β b).2.2.1 (var β b).2.2.2) 23 := by
    obtain ⟨E, cap, x, i, β', t, r, k⟩ := hv β b
    rw [k]; exact lifted_calls (sim_claim _ lifted h ..) ((plain_claim (small E cap x i) e ..).mono (by simp [small, shape, per, makes]))
  rw [chooser_eq]
  exact Hop.calls_le (Hop.calls_sample (n := 0) _) (fun seed => Hop.calls_add (lifted_calls (ChainTree.sim_key lifted h ..) (S.plain_key e _))
    fun pk => Hop.calls_add (n := 0) ⟨le_rfl, fun _ => trivial⟩ fun β => Hop.calls_add (c ..) fun _ => Law.calls_map.2 (c ..)) (by decide)
/-- The run of the game after the seed. -/
def after (last : Entry 1 Unit × Beacons → Bool × Ticket → Program X Node Prop) (seed : Node) : Program X Node Prop := do
  let r ← (rest e var seed).serve (register twoBeacons) none; r.2.elim (pure False) (last · r.1)
theorem late_eq (last) : late twoBeacons last (chooser e var) = pr (random (sample (unif Node) >>= after e var last)) id := by
  rw [chooser_eq]; rfl
theorem allowed_half (E : ℕ) (h : E ∣ 2) : (small E half h).allowed twoBeacons slotOne (chooser e var) = 1 / 2 := by
  rw [Terms.allowed, late_eq, pr_mean, random_factor e (F := fun _ => (small E half h).lottery.map fun L => ∃ y n, ⟨1, n, y⟩ ∈ L) fun H => ?_]
  · simp only [Common.mean_map, id, ideal_half, Common.mean_const]; norm_num
  · rw [fixed_seq, fixed_sample]
    refine (congrArg _ (funext fun seed => ?_)).trans (PMF.bind_const ..)
    rw [after, fixed_seq, fixed_rest, PMF.bind_map]
    refine (congrArg _ (funext fun β => ?_)).trans (PMF.bind_const ..)
    show fixed H (_ <$> _) = _
    rw [fixed_map, fixed_sample]
    show PMF.map _ (PMF.bind _ fun a => (PMF.pure _).bind _) = _
    simp only [PMF.pure_bind, PMF.map_bind]
    refine congrArg _ (funext fun L => (PMF.pure_map ..).trans (congrArg _ (propext ?_)))
    exact ⟨fun ⟨_, _, ⟨y, k⟩, a⟩ => ⟨y, a ((0, 1), y) (by simp [k])⟩,
      fun ⟨y, a⟩ => ⟨fun _ _ _ => Subsingleton.elim .., _, ⟨y, rfl⟩, fun z k => by cases List.mem_singleton.1 k; exact a⟩⟩
theorem fixed_after (H : X → Node) (seed) : fixed H (after e var (fun f σ => Holds (fun l => Injective f.1.1 ∧ slotOne f l) <$> checkWith e var f σ) seed) =
    (twoBeacons default).map (Accepted var (H ∘ e) seed) := by
  rw [after, fixed_seq, fixed_rest, PMF.bind_map]
  refine congrArg _ (funext fun β => ?_)
  show fixed H (_ <$> _ <$> _) = _
  rw [fixed_map, fixed_map, fixed_verify, PMF.pure_map, PMF.pure_map]
  refine congrArg _ (propext ?_)
  unfold Accepted; dsimp only
  generalize Terms.verify (M := Id) .. = v
  cases v with
  | none => exact ⟨fun ⟨_, ⟨_, y, k⟩, a⟩ => by simp [k] at a, fun k => (k rfl).elim⟩
  | some y => exact ⟨fun _ => nofun, fun _ => ⟨_, ⟨fun _ _ _ => Subsingleton.elim .., y, rfl⟩, List.Subset.refl _⟩⟩
theorem won_of (hv : Small var) {g seed β} (h : Accepted var g seed β) : Won var g seed β := by
  by_contra c
  simp only [Won, not_or, not_not] at c
  unfold Accepted at h; rw [c.1, c.2] at h
  obtain ⟨E, cap, x, i, β', t, r, k⟩ := hv β false
  simp only [chosen] at h; rw [k] at h
  obtain ⟨y, h⟩ := Option.ne_none_iff_exists'.1 h
  cases ((verify_iff _ g).1 h).2.1
theorem accepted_of (hv : Small var) {g seed β} (no : ¬ Clash g (S.audit (noted g) seed).2) (h : Won var g seed β) : Accepted var g seed β := by
  have ok (b c) (k : tried var g seed β b = some c) :
      (var β b).1.verify (M := Id) g (pkOf g seed) (fun _ => 0) (var β b).2.1 (var β b).2.2.1 (var β b).2.2.2 c.2 ≠ none := by
    obtain ⟨E, cap, x, i, β', t, r, e⟩ := hv β b
    unfold tried at k; rw [e] at k ⊢
    exact Option.ne_none_iff_exists'.2 ⟨c.1, (correct (small E cap x i) g seed).resolve_left no _ _ _ _ _ _ k⟩
  unfold Accepted
  cases a : tried var g seed β true with
  | some c => exact ok true c a
  | none => cases b : tried var g seed β false with
    | some c => exact ok false c b
    | none => exact (h.elim (· a) (· b)).elim
/-- The owner's chance is that of a win on uniform outputs, up to a collision. -/
theorem steers_near (hv : Small var) (E : (S.In → Node) → Beacons → Prop) (hE : ∀ g seed β, Won var g seed β ↔ E (S.honest g seed) β)
    {x : ℝ} (hx : ∀ β, pr (unif (S.In → Node)) (E · β) = x) :
    let P := steersWith twoBeacons slotOne (checkWith e var) (chooser e var); P ≤ x ∧ x ≤ P + 2 ^ (-200 : ℤ) := by
  let ψ (seed : Node) : Program X Node Prop := do
    let pk ← ChainTree.key (oracle e) S.shape seed; let β ← sample (twoBeacons default)
    let go (b : Bool) := let o := var β b; o.1.claim (oracle e) seed pk (fun _ => 0) o.2.1 o.2.2.1 o.2.2.2
    let a ← go true; (fun b => a ≠ none ∨ b ≠ none) <$> go false
  have f (H seed) : fixed H (ψ seed) = (twoBeacons default).map (Won var (H ∘ e) seed) := by
    simp only [ψ, fixed_seq, fixed_key, fixed_sample, fixed_map, fixed_claim, PMF.pure_bind, PMF.pure_map]; rfl
  have x0 : 0 ≤ x := hx default ▸ pr_pos ..
  have v : mean (random (sample (unif Node) >>= ψ)) (fun a => ind (id a)) = .ofReal x := by
    rw [random_factor e (F := fun g => (unif Node).bind fun seed => (twoBeacons default).map (Won var g seed)) fun H => by
      rw [fixed_seq, fixed_sample]; exact congrArg _ (funext (f H))]
    simp only [Common.mean_bind, Common.mean_map, id, hE]
    rw [mean_comm]
    refine (mean_congr _ fun seed _ => ?_).trans (Common.mean_const ..)
    rw [mean_comm]
    refine (mean_congr _ fun β _ => ?_).trans (Common.mean_const ..)
    exact (@mean_honest S (_) seed fun G => ind (E G β)).trans (by rw [← ofReal_pr, hx])
  intro P
  have p : P = pr (random (sample (unif Node) >>= after e var fun f σ => Holds (fun l => Injective f.1.1 ∧ slotOne f l) <$> checkWith e var f σ)) id := by
    unfold P steersWith Bias.steers; exact late_eq e var _
  rw [p]
  constructor
  · refine (pr_le_iff x0).2 (le_trans (random_le fun H => ?_) v.le)
    simp only [fixed_seq, fixed_sample, Common.mean_bind, f, fixed_after, Common.mean_map]
    exact mean_mono _ fun _ _ => mean_mono _ fun _ _ => ind_mono (won_of var hv)
  · have := S.clash_rare e (p := ψ) (φ := fun a => ind (id a)) (φ' := fun a => ind (id a)) (fun _ => ind_le_one _)
      (ψ := after e var fun f σ => Holds (fun l => Injective f.1.1 ∧ slotOne f l) <$> checkWith e var f σ) fun H seed no => by
        simp only [f, fixed_after, Common.mean_map]
        exact mean_mono _ fun _ _ => ind_mono (accepted_of var hv no)
    rw [v] at this
    have := toReal_le_add_ofReal (mean_ind_ne_top _ _) (by positivity) this
    rw [ENNReal.toReal_ofReal x0, ← pr_mean, show S.audits = 14 by decide] at this
    exact this.trans (add_le_add_right (by norm_num) _)
/-- The input of a gap. -/
abbrev cellOf (p : Fin 2) (k : ℕ) (b : Node) : S.In := (((0 : Fin 1), p), ⟨fun _ => 0, false, ix k, b⟩)
theorem pair_inj (b : Node) : Injective ![cellOf 0 0 b, cellOf 1 0 b] := by
  intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | cases congrArg (·.1.2.val) h
theorem cand_eq (T : Terms) (out a β) {t t' : ℕ} (e : t = t') (h : t' < T.window) : T.candidate (M := Id) out a β t ≠ none ↔
    (T.runI (T.skipOf out a β) (T.valueOf out a β) (t' + 1) ⟨0, 0⟩).find? (·.slot = t') ≠ none := by
  subst e
  show List.find? _ (T.runI _ _ _ (T.start _)) ≠ none ↔ _
  rw [Nat.div_eq_of_lt h, start, Nat.zero_mul]; rfl
theorem skip_two {cap i g seed β} (hc : cap = half ∨ cap = quarter) : let T := small 2 cap (by decide) i
    let skip := T.skipOf (T.outputs (M := Id) g seed (pkOf g seed)) (fun _ => 0) β
    skip ⟨0, 0⟩ = T.gap (S.honest g seed (cellOf 0 0 (β 0))) ∧ skip ⟨1, 1⟩ = T.gap (S.honest g seed (cellOf 1 0 (β 0))) := by
  have e (n : Fin 2) : (small 2 cap (by decide) i).input (fun _ => 0) β false ⟨n, n⟩ = cellOf n 0 (β 0) := by
    show ((small 2 cap (by decide) i).position (n / 2) n, Draw.mk _ false (ix (n / 2)) (β (n / 2))) = _
    rw [Nat.div_eq_of_lt n.2]
    exact Prod.ext (Prod.ext (Subsingleton.elim (α := Fin 1) ..) (Fin.ext ((position_snd _ 0 n.2).trans (by simp)))) rfl
  dsimp only [skipOf]; rw [show input _ _ _ _ ⟨0, 0⟩ = _ from e 0, show input _ _ _ _ ⟨1, 1⟩ = _ from e 1]
  rcases hc with rfl | rfl <;> exact ⟨congrArg (Terms.gap _) rfl, congrArg (Terms.gap _) rfl⟩
/-- A win in one epoch of two slots. -/
theorem won_two {cap i g seed β} (hc : cap = half ∨ cap = quarter := by simp) : (small 2 cap (by decide) i).claim (M := Id) g seed (pkOf g seed) (fun _ => 0) β (1 : Fin 2) cap ≠ none ↔
    let gap := (small 2 cap (by decide) i).gap; let G := S.honest g seed
    gap (G (cellOf 0 0 (β 0))) = 1 ∨ gap (G (cellOf 0 0 (β 0))) = 0 ∧ gap (G (cellOf 1 0 (β 0))) = 0 := by
  refine (claim_cap (small 2 cap (by decide) i) ..).trans ((cand_eq _ _ _ _ (t' := 1) rfl one_lt_two).trans (run_two.trans ?_))
  rw [(skip_two hc).1, (skip_two hc).2]
theorem won_zero {g seed β} : (small 2 half).claim (M := Id) g seed (pkOf g seed) (fun _ => 0) β (0 : Fin 2) half ≠ none ↔
    (small 2 half).gap (S.honest g seed (cellOf 0 0 (β 0))) = 0 := (claim_cap (small 2 half) ..).trans 
  ((cand_eq _ _ _ _ (t' := 0) rfl two_pos).trans (run_zero.trans (by rw [(skip_two (.inl rfl)).1])))
theorem won_one {g seed β} : S.claim (M := Id) g seed (pkOf g seed) (fun _ => 0) β (1 : Fin 2) half ≠ none ↔
    let G := S.honest g seed; bit (G (cellOf (if bit (G (cellOf 0 0 (β 0))) then 1 else 0) 1 (β 1))) := by
  refine (claim_cap S ..).trans (run_one.trans ?_)
  have a : S.skipOf (S.honest g seed) (fun _ => 0) β ⟨0, 0⟩ = S.gap (S.honest g seed (cellOf 0 0 (β 0))) := rfl
  have b : S.skipOf (S.honest g seed) (fun _ => 0) β ⟨1, 0⟩ = S.gap (S.honest g seed (cellOf 0 1 (β 1))) := rfl
  have c : S.skipOf (S.honest g seed) (fun _ => 0) β ⟨1, 1⟩ = S.gap (S.honest g seed (cellOf 1 1 (β 1))) := rfl
  show S.skipOf (S.honest g seed) (fun _ => 0) β ⟨1, if S.skipOf (S.honest g seed) (fun _ => 0) β ⟨0, 0⟩ = 0 then 1 else 0⟩ = 0 ↔ _
  rw [a, gap_one]; dsimp only
  cases bit (S.honest g seed (cellOf 0 0 (β 0))) <;> simp [b, c, gap_one]
abbrev onPair (E : (Fin 2 → Fin 16) → Prop) (G : S.In → Node) (β : Beacons) : Prop :=
  E fun i => nib (G (![cellOf 0 0 (β 0), cellOf 1 0 (β 0)] i))
theorem pairs (E : (Fin 2 → Fin 16) → Prop) [DecidablePred E] (n : ℕ) (h : (Finset.univ.filter E).card = n) (β : Beacons) :
    pr (unif (S.In → Node)) (onPair E · β) = n / 256 := by
  rw [count unif_nib (pair_inj _), h]; norm_num
theorem small_margin : (2 : ℝ) ^ (-200 : ℤ) ≤ 1 / 32 := by norm_num
theorem loseBias : LoseBias := fun X e => by
  have m := small_margin
  have s1 : Small forged := fun _ _ => ⟨_, _, _, _, _, _, _, rfl⟩
  have s2 : Small moved := fun _ _ => ⟨_, _, _, _, _, _, _, rfl⟩
  have s3 : Small uncapped := fun _ b => by cases b <;> exact ⟨_, _, _, _, _, _, _, rfl⟩
  refine ⟨⟨calls_chooser e _ s1, ?_⟩, ⟨calls_chooser e _ s2, ?_⟩, calls_chooser e _ s3, ?_⟩ <;> rw [allowed_half]
  · let c (β : Beacons) := ![cellOf 0 0 fun _ => 1, cellOf 0 0 fun _ => 0, cellOf 0 1 (β 1), cellOf 1 1 (β 1)]
    let E (u : Fin 4 → Bool) : Prop := (if u 0 then u 3 else u 2) ∨ if u 1 then u 3 else u 2
    have := (steers_near e forged s1 (fun G β => E fun i => bit (G (c β i))) (x := 5 / 8) (fun g seed β => ?_) fun β => ?_).2
    · linarith
    · refine or_congr (won_one.trans ?_) (won_one.trans ?_) <;> simp only [c, forged, update_self, update_of_ne one_ne_zero] <;> simp <;> split <;> simp [*]
    · rw [count unif_bit (s := c β), show (Finset.univ.filter E).card = 10 by decide]; · norm_num
      intro i j h
      have a := congrArg (fun x : S.In => (x.1.2.val, x.2.epoch.val)) h
      have b := congrArg (fun x : S.In => x.2.beacon 0) h
      fin_cases i <;> fin_cases j <;> first | rfl | (simp [c] at b; done) | cases a
  · let E (u : Fin 2 → Fin 16) : Prop := 8 ≤ u 0 ∨ (4 ≤ u 0 ∧ u 0 < 8) ∨ 8 ≤ u 0 ∧ 8 ≤ u 1
    have := (steers_near e moved s2 (onPair E) (fun g seed β => or_congr (won_zero.trans (gap_two _).1)
      ((won_two).trans (or_congr (gap_two _).2 (and_congr (gap_two _).1 (gap_two _).1)))) (pairs E 192 (by decide +kernel))).2
    norm_num at this ⊢; linarith
  · let E (u : Fin 2 → Fin 16) : Prop := ((9 ≤ u 0 ∧ u 0 < 12) ∨ 12 ≤ u 0 ∧ 12 ≤ u 1) ∨ (4 ≤ u 0 ∧ u 0 < 8) ∨ 8 ≤ u 0 ∧ 8 ≤ u 1
    have := (steers_near e uncapped s3 (onPair E) (fun g seed β => or_congr
      ((won_two).trans (or_congr (gap_quarter _).2 (and_congr (gap_quarter _).1 (gap_quarter _).1)))
      ((won_two).trans (or_congr (gap_two _).2 (and_congr (gap_two _).1 (gap_two _).1)))) (pairs E 152 (by decide +kernel))).2
    norm_num at this ⊢; linarith
theorem fair : Fair := fun X e => by
  refine ⟨allowed_half .., ?_⟩
  let E (u : Fin 2 → Fin 16) : Prop := (4 ≤ u 0 ∧ u 0 < 8) ∨ 8 ≤ u 0 ∧ 8 ≤ u 1
  have := steers_near e plain (fun _ _ => ⟨_, _, _, _, _, _, _, rfl⟩) (onPair E)
    (fun g seed β => or_self_iff.trans ((won_two).trans (or_congr (gap_two _).2 (and_congr (gap_two _).1 (gap_two _).1))))
    (pairs E 128 (by decide +kernel))
  rw [abs_le]; constructor <;> push_cast at this <;> linarith [this.1, this.2, show (0 : ℝ) < 2 ^ (-200 : ℤ) by positivity]
theorem loseUnique : LoseUnique := fun X e => by
  let T := small 2 half
  refine ⟨Hop.calls_le (Hop.calls_sample (n := 0) _) (fun seed => Hop.calls_add (T.plain_key e _).calls fun pk =>
    Law.calls_map.2 (Hop.calls_each fun n => (show Law.Plain _ (ChainTree.prove (oracle e) T.shape seed _) (T.shape.L + 1 + 0) from
      (plain_secret T e ..).bind fun _ => by exact trivial).calls)) (by decide), ?_⟩
  let x (n : Fin 2) := T.input (fun _ => 0) (fun _ _ => 0) true ⟨0, n⟩
  have hx : Injective x := fun i j h => by
    have := congrArg (·.1.2.val) h
    simp only [x, input, T.position_snd _ i.2, T.position_snd _ j.2] at this; exact Fin.ext (by omega)
  rw [pr_mean, random_factor e (F := fun g => (unif Node).map fun seed => (List.ofFn fun n => some (((), 0), T.honest g seed (x n))).reduceOption) fun H => ?_]
  · simp only [Common.mean_map]
    rw [mean_comm, ← ENNReal.ofReal_le_iff_le_toReal (mean_ne_top _ fun _ => mean_ind_le_one _ _)]
    refine le_mean _ fun seed _ => ?_
    refine le_trans ?_ (@mean_honest T (_) seed fun G => ind (T.Forked (List.ofFn fun n => some (((), 0), G (x n))).reduceOption)).ge
    refine le_trans ?_ (mean_ind_mono _ (E := fun G => (fun u : Fin 2 → Bool => u 0 ≠ u 1) fun i => bit (G (x i))) fun G _ h =>
      .inl ⟨((), 0), G (x 0), G (x 1), by simp, by simp, fun k => h (congrArg bit k)⟩)
    rw [← ofReal_pr, count unif_bit hx fun u : Fin 2 → Bool => u 0 ≠ u 1, show (Finset.filter _ _).card = 2 by decide]; norm_num
  · simp only [forker, LawfulMonad.bind_assoc, fixed_seq, fixed_sample, fixed_key, PMF.pure_bind]
    refine congrArg _ (funext fun seed => ?_)
    rw [fixed_each H fun n => ChainTree.sim_prove (Sim.fixed H) (H := oracle e) (H' := H ∘ e) (fun _ => rfl) .., PMF.pure_bind]
    show (PMF.pure _).bind _ = _
    rw [PMF.pure_bind, unreplayed, fixed_map, fixed_each H (v := fun n => some (((), 0), T.honest (H ∘ e) seed (x n))) fun n => ?_, PMF.pure_map]; · rfl
    rw [fixed_map, show fixed H _ = _ from ChainTree.sim_verify (Sim.fixed H) (H := oracle e) (H' := H ∘ e) (fun _ => rfl) .., PMF.pure_map]
    have := ChainTree.verify_prove (H ∘ e) T.shape seed (x n).1 (x n).2
    have p : (x n).1 = T.position 0 n := by simp only [x, input, Nat.zero_div]
    rw [p] at this
    refine congrArg PMF.pure (Eq.trans (congrArg (Option.map _) ?_) (Option.map_some ..))
    dsimp only
    rw [p]; refine this.trans ?_; rw [← p]; rfl
end Vrf.Hash.Lottery
