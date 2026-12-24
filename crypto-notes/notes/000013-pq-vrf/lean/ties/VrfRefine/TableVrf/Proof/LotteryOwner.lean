import VrfRefine.TableVrf.Proof.LotteryVerifier
/-! # The owner -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VrfRefine.TableVrf.Lottery
open Aeneas Aeneas.Std Result Aeneas.Std.WP Rust table_vrf Vrf.Hash Vrf.Hash.Lottery lottery
open Common (Bytes)
theorem ticket_clone (p : chains.Opening) : verifier.Ticket.Insts.CoreCloneClone.clone p = ok p := by
  have n (x : node.Node U32) : node.Node.Insts.CoreCloneClone.clone core.clone.CloneU32 x = ok x := by
    obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32 x fun _ _ => rfl)
    rw [node.Node.Insts.CoreCloneClone.clone, e, bind_tc_ok]
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := node.Node.Insts.CoreCloneClone.clone core.clone.CloneU32)
    (s := p.path.slice) fun x _ => n x)
  simp [verifier.Ticket.Insts.CoreCloneClone.clone, chains.Opening.Insts.CoreCloneClone.clone, merkle.Path.Insts.CoreCloneClone.clone,
    alloc.vec.CloneVec.clone, n, e, ← h]

variable (g : Bytes → Node) (T : Lottery.Terms) (seed pk account : Node) (β : Beacons)
def skipAt (s : State) : ℕ := T.gap (T.outputs (M := Id) (onDraws g) seed pk (T.input account β false s))
def valueAt (s : State) : Node := T.outputs (M := Id) (onDraws g) seed pk (T.input account β true s)
theorem skipAt_eq (s : State) : skipAt g T seed pk account β s = T.search (Lottery.val (onDraws g (.output pk
    (ix (T.position (s.slot / T.window) s.spent).1) (ix ((T.position (s.slot / T.window) s.spent).2 + 1))
    (ChainTree.secret (M := Id) (onDraws g) T.shape seed (T.position (s.slot / T.window) s.spent).1
      ((T.position (s.slot / T.window) s.spent).2 + 1)) ⟨account, false, ix (s.slot / T.epoch), β (s.slot / T.epoch)⟩))) T.bits 0 0 := by
  rw [← Terms.gap]; exact congrArg T.gap rfl
theorem candidate_eq {s : State} {u : ℕ} (r : T.Reach (skipAt g T seed pk account β) (T.start 0) s) (hs : s.slot < T.slots)
    (hu : u < T.slots) (l : T.lands s (skipAt g T seed pk account β s) = some u) :
    T.candidate (M := Id) (T.outputs (M := Id) (onDraws g) seed pk) account β u = some ⟨u, s.spent, valueAt g T seed pk account β s⟩ := by
  show (T.runI (skipAt g T seed pk account β) (valueAt g T seed pk account β) (u + 1) (T.start (u / T.window))).find? (·.slot = u) = _
  rw [T.find_whole hu, Terms.find_of_mem (T.runI_sorted _), T.mem_runI]
  exact ⟨⟨s, r, hs, l, rfl, rfl⟩, rfl⟩
variable {g T seed pk account β}
theorem claims {c : owner.Candidate} {c' : Candidate} (h : IsTerms c.terms T) (hs : c.slot.val = c'.slot) (hu : c'.slot < T.slots)
    (hc : T.candidate (M := Id) (T.outputs (M := Id) (onDraws g) seed pk) account β c'.slot = some c') (ho : full c.output = c'.output)
    (hp : Chain.proof c.ticket = ChainTree.prove (M := Id) (onDraws g) T.shape seed (T.position (c'.slot / T.window) c'.spent)) :
    Claims g T seed pk account β c c' := by
  refine ⟨(spec_ok _).2 hs, hu, fun r ρ hr => ?_⟩
  have e : T.claim (M := Id) (onDraws g) seed pk account β ⟨c'.slot, hu⟩ ρ =
      if T.allows ρ ∧ T.admits ρ c'.output then some (c'.output, Chain.proof c.ticket) else none := by
    unfold Terms.claim
    show (match T.candidate (M := Id) (T.outputs (M := Id) (onDraws g) seed pk) account β c'.slot with | some c => _ | none => _) = _
    rw [hc, hp]; rfl
  unfold owner.Candidate.claim
  refine spec_bind (threshold_spec h hr) fun v hv => ?_
  cases v with
  | Err _ => simp only [branch_err, bind_tc_ok, residual_eq, spec_ok]; exact hv
  | Ok θ =>
    simp only [branch_ok, bind_tc_ok, ticket_clone, e]
    refine spec_bind (hv.2 _) fun b hb => ?_
    rw [ho] at hb
    split
    · have := congrArg (·.2.length) hp
      have l : c.ticket.path.val.length = T.h := by
        simp only [Chain.proof, List.length_map] at this; exact this.trans (siblingsI_length ..)
      exact (spec_ok _).2 ⟨rfl, ho, ticket_bytes _ (by have := h.h_le; omega), by rw [if_pos ⟨hv.1, by rwa [← hb]⟩, ho]⟩
    · exact (spec_ok _).2 ⟨hv.1, if_neg fun q => by simp_all⟩

section
variable [X : Ext]
/-- The state d gives the draws of the position p. -/
def Draws (g : Bytes → Node) (T : Lottery.Terms) (seed pk account : Node) (p : chains.Position) (d : sha256.Sha256 U32) : Prop := ∀ e b,
  let y (v : Bool) := onDraws g (.output pk (ix p.chain.val) (ix p.step.val)
    (ChainTree.secret (M := Id) (onDraws g) T.shape seed p.chain.val p.step.val) ⟨account, v, index e, full b⟩)
  X.hash_gap_draw d e b ⦃ z => full z = y false ⦄ ∧ X.hash_value_draw d e b ⦃ z => full z = y true ⦄
/-- What a key keeps, apart from its schedule. -/
structure Kept (g : Bytes → Node) (t : terms.Terms) (T : Lottery.Terms) (seed pk : Node) (a : Digest) (k : owner.SecretKey) : Prop where
  pub : full k.public_key.root = pk ∧ k.public_key.terms = t ∧ k.public_key.account = a
  chains : Good (onDraws g) T.shape seed k.chains
  gaps : IsGaps k.gaps T
  draws : ∀ p d, k.draws = some (p, d) → Draws g T seed pk (fixed 32 a.val) p d
theorem draws_spec (hX : Computes g X) {t a k} (hk : Kept g t T seed pk a k) (p : chains.Position) (h1 : 1 ≤ p.step.val)
    (h2 : p.step.val ≤ T.shape.L) : owner.SecretKey.impl.draws k p ⦃ d k' =>
      Draws g T seed pk (fixed 32 a.val) p d ∧ Kept g t T seed pk a k' ∧ k'.schedule = k.schedule ⦄ := by
  have fresh : (do
      let (x, c) ← k.chains.cached_secret p
      let ac ← draw.Account.node k.public_key.account
      let d ← hash.draws k.public_key.root ac p.chain p.step x
      ok (d, { k with chains := c, draws := some (p, d) })) ⦃ (d : sha256.Sha256 U32) (k' : owner.SecretKey) =>
      Draws g T seed pk (fixed 32 a.val) p d ∧ Kept g t T seed pk a k' ∧ k'.schedule = k.schedule ⦄ := by
    have w := cached_secret_spec hX.lottery hk.chains p h1 h2
    step with w as ⟨x, c, hx, hc⟩
    step as ⟨ac, ha⟩
    refine spec_bind (hX.draws ..) fun d hd => ?_
    have : Draws g T seed pk (fixed 32 a.val) p d := fun e b => by
      have := hd e b
      simp only [draw, hx, ha, hk.pub.1, hk.pub.2.2] at this
      exact this
    exact (spec_ok _).2 ⟨this, ⟨hk.pub, hc, hk.gaps, fun _ _ q => by cases q; exact this⟩, rfl⟩
  unfold owner.SecretKey.impl.draws
  split
  · exact fresh
  · rename_i u hu
    obtain ⟨q, d⟩ := u
    show (_ >>= _ : Result _) ⦃ _ ⦄
    refine spec_bind (Pₘ := fun b => b = true → q = p) ?_ fun b hb => ?_
    · unfold chains.Position.Insts.CoreCmpPartialEqPosition.eq
      cases q; cases p; split <;> simp_all
    · split
      · exact (spec_ok _).2 ⟨hb ‹_› ▸ hk.draws _ _ hu, hk, rfl⟩
      · exact fresh
end

theorem owns : Owns := by
  intro g X hX t T h seed a s₀ account pk
  have hs := h.1
  let Any (β) (k : owner.SecretKey) (s : State) := Kept g t T s₀ pk a k ∧ IsState t T k.schedule s ∧
    T.Reach (skipAt g T s₀ pk account β) (T.start 0) s ∧ s.slot ≤ T.slots
  refine ⟨Any, ?_, fun β k s hk => ⟨(spec_ok _).2 hk.1.pub, fun c hc => ?_, fun B hB => ?_⟩⟩
  · simp only [types.Seed.from_bytes, then_ok, owner.SecretKey.generate, terms.Terms.impl.shape, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨L, hL⟩
    have w := generate_spec (s := T.shape) hX.lottery x _ L h.2.2.2.2.1.symm hL h.h_le
    step with w as ⟨k, hk⟩
    rw [hx] at hk
    have w := root_spec hk
    step with w as ⟨r, hr⟩
    step with gaps_new h as ⟨G, hG⟩
    step with at_window_spec h as ⟨y, hy⟩
    exact fun _ => ⟨⟨⟨hr, rfl, rfl⟩, hk, hG, fun _ _ q => by cases q⟩, hy, .refl, by simp⟩
  · unfold owner.SecretKey.seek_window
    rw [hk.1.pub.2.1]
    have := Nat.div_mul_le_self c.val T.window
    step as ⟨w, hw⟩
    have : w.val * T.window ≤ 2 ^ 20 := by rw [hw]; omega
    step with at_window_spec h as ⟨y, hy⟩
    rw [hw] at hy
    exact fun _ => ⟨⟨hk.1.pub, hk.1.chains, hk.1.gaps, hk.1.draws⟩, hy, T.reach_start _ (by simp) fun _ => rfl, by simp; omega⟩
  let skip := skipAt g T s₀ pk account β; let value := valueAt g T s₀ pk account β
  let rest := T.schedule (M := Id) (T.outputs (M := Id) (onDraws g) s₀ pk) account β T.slots
  have er (s) : rest s = T.runI skip value T.slots s := rfl
  let At := Any β
  unfold owner.SecretKey.next_candidate owner.SecretKey.next_candidate_loop
  refine spec_bind (loop.spec_decr_nat (fun k' => T.slots - k'.schedule.slot.val)
    (fun k' => ∃ s', At k' s' ∧ rest s = rest s' ∧ (s' = s ∨ B.first_epoch.val ≤ s'.slot / T.epoch))
    (fun r => ∃ s', At ⟨r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2⟩ s' ∧ match r.1 with
        | .Err e => e = .MissingBeacon ∧ s' = s ∧ s.slot < T.slots ∧ s.slot / T.epoch < B.first_epoch.val
        | .Ok none => rest s = rest s' ∧ (s'.slot = T.slots ∨ B.first_epoch.val + B.values.val.length ≤ s'.slot / T.epoch)
        | .Ok (some c) => ∃ c', rest s = c' :: rest s' ∧ Holds B (c'.slot / T.epoch) ∧ Claims g T s₀ pk account β c c')
    _ _ ?_ ⟨s, hk, rfl, .inl rfl⟩) (by rintro ⟨_, _, _, _, _, _⟩ q; exact (spec_ok _).2 q)
  clear hk k
  rintro k ⟨u, hk, hr, hf⟩
  have ⟨k1, ⟨b1, b2, b3, b4⟩, k3, k4⟩ := hk
  have ep : k.schedule.epoch ⦃ e => e.val = u.slot / T.epoch ⦄ := by rw [← b3]; exact epoch_of_spec (b1 ▸ h) _
  obtain ⟨e, ee, he⟩ := spec_imp_exists ep
  unfold owner.SecretKey.next_candidate_loop.body schedule.Schedule.impl.slot
  simp only [bind_tc_ok, ee]
  step as ⟨n, hn⟩
  split
  swap; · exact (spec_ok _).2 ⟨u, hk, hr, .inl (by scalar_tac)⟩
  have lt : u.slot < T.slots := by scalar_tac
  step with end_before_spec as ⟨b, hb⟩
  split
  · exact (spec_ok _).2 ⟨u, hk, hr, .inr (he ▸ hb.1 ‹_›)⟩
  have hm : u.spent < T.m := k3.good T T.places.1
  refine spec_bind (Pₘ := (IsPos · (T.position (u.slot / T.window) u.spent))) ?_ fun p ⟨p1, p2⟩ => ?_
  · unfold schedule.Schedule.position
    rw [b1, ← b2, ← b4]; exact position_spec h _ _ (b2 ▸ T.window_lt lt) (b4 ▸ hm)
  refine spec_bind (get_spec hB e) fun v hv => ?_
  cases v with
  | Err x =>
    simp only [branch_err, bind_tc_ok, residual_eq, spec_ok]
    have : u.slot / T.epoch < B.first_epoch.val := by
      have := hv.2; have := mt hb.2 ‹_›; unfold Holds at *; omega
    obtain rfl : u = s := hf.resolve_right (by omega)
    exact ⟨u, hk, hv.1, rfl, lt, this⟩
  | Ok bc =>
    simp only [branch_ok, bind_tc_ok]
    have pl : p.step.val ≤ T.shape.L := by rw [p2]; exact (T.position ..).2.2
    have w := draws_spec hX k1 p (by omega) pl
    step with w as ⟨d, k', hd, hk', sk⟩
    obtain ⟨d1, d2⟩ := hd e bc
    rw [p1, p2, index_eq he, hv.2, he] at d1 d2
    refine spec_bind d1 fun y hy => ?_
    step as ⟨f, hf'⟩
    step with gap_spec hk'.gaps as ⟨γ, hγ, hγ'⟩
    have eγ : γ.val = skip u := by rw [hγ, hf', hy]; exact (skipAt_eq ..).symm
    rw [sk]
    refine spec_bind (advance_spec h hk.2.1 lt hm γ (by omega)) ?_
    rintro ⟨o, x⟩ ⟨ho, hx⟩
    rw [eγ] at ho hx
    have := T.lt_next u (skip u); have := T.next_le u (skip u); have := wends_le h lt
    rw [er u, T.runI_eq, if_pos lt, ← ho, ← er] at hr
    cases o with
    | none =>
      rw [Option.map_none, Option.map_none, Option.toList_none, List.nil_append] at hr
      refine (spec_ok _).2 ⟨⟨_, ⟨⟨hk'.pub, hk'.chains, hk'.gaps, hk'.draws⟩, hx, .step k3, by omega⟩, hr, .inr ?_⟩, ?_⟩
      · exact (he ▸ hv.1.1).trans (Nat.div_le_div_right (by omega))
      · have := hx.2.2.1; dsimp only; omega
    | some c =>
      rw [Option.map_some, Option.map_some, Option.toList_some, List.singleton_append] at hr
      have w := cached_secret_spec hX.lottery hk'.chains p (by omega) pl
      step with w as ⟨z, ch, hz, hch⟩
      refine spec_bind d2 fun y' hy' => ?_
      have w := open_spec hch p.chain (p1 ▸ (T.position ..).1.2) z
      step with w as ⟨π, hπ⟩
      have l : u.slot + skip u < T.ends u ∧ c.val = u.slot + skip u := T.lands_eq.1 ho.symm
      have := T.ends_le u
      have cl : c.val < T.slots := by omega
      refine ⟨_, ⟨⟨hk'.pub, hch, hk'.gaps, hk'.draws⟩, hx, .step k3, by omega⟩, ⟨c.val, u.spent, value u⟩, hr, ?_,
        claims (hk'.pub.2.1 ▸ h) rfl cl (candidate_eq g T s₀ pk account β k3 lt cl ho.symm) hy' ?_⟩
      · dsimp only; rw [T.epoch_eq (s := u) (by omega) (by omega), ← he]; exact hv.1
      · dsimp only; rw [hπ, hz, p1, p2, T.window_eq (s := u) (t := c.val) (by omega) (by omega)]; rfl
end VrfRefine.TableVrf.Lottery
