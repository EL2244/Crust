import VrfRefine.TableVrf.Proof.LotteryLookahead
/-! # The two loops of the verifier -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VrfRefine.TableVrf.Lottery
open Aeneas Aeneas.Std Result Aeneas.Std.WP Rust table_vrf Vrf.Hash Vrf.Hash.Lottery lottery
open Common (Bytes)
section Model
variable (H : Point Node Node Draw → Node) (T : Lottery.Terms)
abbrev seekI (pk : Node) (c : ℕ) (path : List Node) (k n : ℕ) (x : Node) : Option ℕ := Terms.seek (M := Id) H pk c path k n x
theorem seekI_succ (pk c path k n x) : seekI H pk c path (k + 1) n x =
    if climbI (ChainTree.par (M := Id) H) 0 c x path = pk then some n else seekI H pk c path k (n + 1) (hop H x) := rfl
abbrev trailI (n : ℕ) (x : Node) : List Node := Terms.trail (M := Id) H n x
theorem trailI_get (n : ℕ) (x : Node) : (trailI H n x).length = n + 1 ∧ ∀ d, ∀ i ≤ n, (trailI H n x).getD i d = (hop H)^[n - i] x := by
  induction n generalizing x with
  | zero => exact ⟨rfl, fun d i hi => by obtain rfl := Nat.le_zero.1 hi; rfl⟩
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (hop H x)
    rw [show trailI H (n + 1) x = trailI H n (hop H x) ++ [x] from rfl]
    refine ⟨by simp [a], fun d i hi => ?_⟩
    rcases hi.eq_or_lt with rfl | c
    · rw [List.getD_append_right _ _ _ _ a.le]; simp [a]
    · rw [List.getD_append _ _ _ _ (by omega), b d i (by omega), show n + 1 - i = n - i + 1 by omega]; rfl
abbrev replayI (skip : State → ℕ) (t last : ℕ) (s : State) : Bool := T.replay (M := Id) skip t last s
theorem replayI_eq (skip t last s) : replayI T skip t last s = if s.slot ≤ t then
    if s.spent = last ∧ T.lands s (skip s) ≠ none then decide (T.lands s (skip s) = some t) else replayI T skip t last (T.next s (skip s))
    else false := by rw [replayI, Terms.replay]; rfl
end Model

theorem reversed_spec (v : Slice (node.Node U32)) (n : Usize) (h : n.val ≤ v.val.length) :
    verifier.reversed v n ⦃ r => r.val.length = n.val ∧ ∀ i < n.val, r.val[i]! = v.val[n.val - 1 - i]! ⦄ := by
  unfold verifier.reversed verifier.reversed_loop
  refine index_loop _ (fun k (r : Row) => r.val.length = k ∧ ∀ i < k, r.val[i]! = v.val[n.val - 1 - i]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    turn e verifier.reversed_loop.body
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨x, hx⟩
    step as ⟨r', hr⟩
    refine ⟨_, rfl, by simp [hr, h1], fun j hj => ?_⟩
    rw [hr]
    rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with rfl | c
    · rw [show n.val - 1 - i.val = b.val by omega, getElem!_pos v.val _ (by omega), ← hx, ← h1]; simp
    · rw [← h2 j c]; simp [List.getElem?_append_left (show j < r.val.length by omega)]
  · rintro it it' r e h
    leave e verifier.reversed_loop.body
    exact h

variable {g : Bytes → Node} [X : Ext] (hX : Computes g X) {T : Lottery.Terms}
include hX
theorem opened_loop (root x₀ : node.Node U32) (π : Row) (c j m z : U32) (hj : 1 ≤ j.val) (hz : z.val = j.val + m.val) :
    verifier.PublicKey.opened_secrets_loop ⟨0#u32, z⟩ root π c j m (alloc.vec.Vec.new _) x₀ ⦃ r =>
      let S := seekI (onDraws g) (full root) c.val (π.val.map full) m.val 0 ((hop (onDraws g))^[j.val] (full x₀))
      match r with
      | .Ok v => ∃ n < m.val, S = some n ∧ v.val.length = n + 1 ∧ ∀ i ≤ n, full v.val[i]! = (hop (onDraws g))^[n - i] (full x₀)
      | .Err _ => S = none ⦄ := by
  have := @usize_big; have : m.val < 2 ^ 32 := m.hBounds
  unfold verifier.PublicKey.opened_secrets_loop
  generalize hS : seekI (onDraws g) (full root) c.val (π.val.map full) m.val 0 ((hop (onDraws g))^[j.val] (full x₀)) = S
  refine span_loop steps32 _ (fun k s => full s.2 = (hop (onDraws g))^[k] (full x₀) ∧ s.1.val.length = min k m.val ∧
    (∀ i < min k m.val, full s.1.val[i]! = (hop (onDraws g))^[i] (full x₀)) ∧
    (j.val ≤ k → S = seekI (onDraws g) (full root) c.val (π.val.map full) (m.val - (k - j.val)) (k - j.val) (full s.2)))
    _ _ _ _ ⟨rfl, by simp, by simp, fun h => by simp at h; omega⟩ ?_ ?_
  · rintro i it it' ⟨w, x⟩ - hi e ⟨h1, h2, h3, h4⟩
    turn e verifier.PublicKey.opened_secrets_loop.body
    have go {P : _ → Prop} (hn : j.val ≤ i.val + 1 → S = seekI (onDraws g) (full root) c.val (π.val.map full) (m.val - (i.val + 1 - j.val))
        (i.val + 1 - j.val) (hop (onDraws g) (full x))) : (do
          let w' ← if i < m then w.push x else ok w
          let x' ← hash.step x
          ok (ControlFlow.cont (it', w', x'))) ⦃ (r : ControlFlow _ (core.result.Result Row error.Error)) =>
        (∃ s', r = .cont (it', s') ∧ full s'.2 = (hop (onDraws g))^[i.val + 1] (full x₀) ∧ s'.1.val.length = min (i.val + 1) m.val ∧
          (∀ u < min (i.val + 1) m.val, full s'.1.val[u]! = (hop (onDraws g))^[u] (full x₀)) ∧ (j.val ≤ i.val + 1 → S =
            seekI (onDraws g) (full root) c.val (π.val.map full) (m.val - (i.val + 1 - j.val)) (i.val + 1 - j.val) (full s'.2))) ∨ P r ⦄ := by
      refine spec_bind (Pₘ := fun w' => w'.val.length = min (i.val + 1) m.val ∧
        ∀ u < min (i.val + 1) m.val, full w'.val[u]! = (hop (onDraws g))^[u] (full x₀)) ?_ fun w' hw => spec_bind (hX.lottery.step x) fun x' hx =>
          (spec_ok _).2 (.inl ⟨_, rfl, by rw [hx, h1, Function.iterate_succ_apply'], hw.1, hw.2, by rw [hx]; exact hn⟩)
      split
      · have : i.val < m.val := by scalar_tac
        step as ⟨w', hw⟩
        refine ⟨by simp [hw, h2]; omega, fun u hu => ?_⟩
        rw [hw]
        by_cases q : u = w.val.length
        · rw [← show i.val = u by omega, ← h1, show i.val = w.val.length by omega]; simp
        · rw [← h3 u (by omega)]; simp [List.getElem?_append_left (show u < w.val.length by omega)]
      · have : m.val ≤ i.val := by scalar_tac
        exact (spec_ok _).2 ⟨by omega, fun u hu => h3 u (by omega)⟩
    show (if _ then _ else _ : Result _) ⦃ _ ⦄
    split
    · have hij : j.val ≤ i.val := by scalar_tac
      step with climb_chains hX.lottery as ⟨y, hy⟩
      rw [node_eq, bind_tc_ok]
      have h5 := h4 hij
      rw [show m.val - (i.val - j.val) = m.val - (i.val + 1 - j.val) + 1 by omega, seekI_succ, ← hy] at h5
      split
      · rw [if_pos (by simp_all)] at h5
        step as ⟨a, ha⟩
        step as ⟨b, hb⟩
        have hb : b.val = i.val - j.val := by rw [hb, U32.cast_Usize_val_eq, ha]
        step as ⟨d, hd⟩
        have : d.val ≤ w.deref.val.length := by rw [deref_val]; omega
        step with reversed_spec as ⟨v, hv, hv'⟩
        refine .inr ⟨_, rfl, i.val - j.val, by omega, h5, by omega, fun u hu => ?_⟩
        rw [hv' u (by omega), deref_val, h3 _ (by omega)]; congr 1; omega
      · rw [if_neg (by simp_all)] at h5
        exact go fun _ => by rw [h5]; congr 1; omega
    · refine go fun q => ?_
      have : j.val = i.val + 1 := by scalar_tac
      rw [← hS, this, h1, Function.iterate_succ_apply']; simp
  · rintro it it' ⟨w, x⟩ e ⟨h1, h2, h3, h4⟩
    leave e verifier.PublicKey.opened_secrets_loop.body
    have : max (0#u32).val z.val = j.val + m.val := by simp [hz]
    rw [this] at h4
    rw [h4 (by omega), show m.val - (j.val + m.val - j.val) = 0 by omega]; rfl

theorem replay_spec (k : verifier.PublicKey) (h : IsTerms k.terms T) {B β} (hB : Agrees B β) (t : U32) (ht : t.val < T.slots)
    (hb : Holds B (t.val / T.epoch)) (xs : Slice (node.Node U32)) {n : ℕ} (hn : n < T.m) (hx : xs.val.length = n + 1) (skip : State → ℕ)
    (hs : ∀ s : State, s.slot / T.window = t.val / T.window → s.spent ≤ n → skip s = T.gapQuick (gapDraw g k xs
      (T.position (t.val / T.window) 0).1 ((T.position (t.val / T.window) 0).2 + 1) s.spent (s.slot / T.epoch) (β (s.slot / T.epoch)))) :
    k.replay t xs B ⦃ r => r = .Ok () ↔
      Holds B (t.val / T.window * T.window / T.epoch) ∧ replayI T skip t.val n (T.start (t.val / T.window)) = true ⦄ := by
  have hw := T.window_lt ht
  have := h.1; have := h.chain_le
  have hle := Nat.div_mul_le_self t.val T.window
  have pos {x s} (hx : IsState k.terms T x s) (e : s.slot / T.window = t.val / T.window) (l : s.spent < T.m) : x.position ⦃ p =>
      p.chain.val = (T.position (t.val / T.window) 0).1 ∧ p.step.val = (T.position (t.val / T.window) 0).2 + 1 + x.spent.val ∧
      p.step.val ≤ 2 ^ 20 ⦄ := by
    obtain ⟨a, b, -, d⟩ := hx
    unfold schedule.Schedule.position
    rw [a]
    refine spec_mono (position_spec h _ _ (by omega) (by omega)) fun p ⟨u, v⟩ => ?_
    have := (T.position x.window.val x.spent.val).2.2
    rw [b, e, d] at *
    refine ⟨u, ?_, by rw [v]; exact this.trans_le ‹_›⟩
    rw [v, T.position_snd _ l, T.position_snd _ (show 0 < T.m by omega)]; omega
  unfold verifier.PublicKey.replay verifier.PublicKey.replay_loop
  step with gaps_new h as ⟨G, hG⟩
  step as ⟨w, ew⟩
  step with at_window_spec h as ⟨x₀, h0⟩
  rw [ew] at h0
  have p0 := pos h0 (T.start_window _) (show 0 < T.m by omega)
  rw [h0.2.2.2, T.start_spent, add_zero] at p0
  obtain ⟨p, -, p1, p2, p3⟩ := spec_imp_exists p0
  refine spec_bind (new_spec (B := B) (β := β) hX x₀ (spec_mono p0 fun _ q => ⟨q.1, q.2.1⟩) (p2 ▸ p3)) fun l₀ hl₀ => ?_
  generalize (T.position (t.val / T.window) 0).1.val = c at *
  generalize (T.position (t.val / T.window) 0).2.val + 1 = j at *
  generalize hs₀ : T.start (t.val / T.window) = s₀ at *
  have e₀ : s₀.slot = t.val / T.window * T.window := by rw [← hs₀]; rfl
  rw [← e₀] at hle ⊢
  refine loop.spec_decr_nat (fun x => t.val + 1 - x.1.slot.val) (fun x => Ahead g k xs B β c j x.2 ∧ ∃ s, IsState k.terms T x.1 s ∧
    s.spent ≤ n ∧ s₀.slot ≤ s.slot ∧ replayI T skip t.val n s = replayI T skip t.val n s₀ ∧ (s = s₀ ∨ Holds B (s₀.slot / T.epoch)))
    _ _ _ ?_ ⟨hl₀, s₀, h0, by rw [← hs₀]; exact Nat.zero_le _, le_rfl, rfl, .inl rfl⟩
  rintro ⟨x, l⟩ ⟨hl, s, hx', a1, a2, a3, a4⟩
  dsimp only at *
  unfold verifier.PublicKey.replay_loop.body schedule.Schedule.impl.slot schedule.Schedule.impl.spent
  rw [replayI_eq] at a3
  have ⟨b1, b2, b3, b4⟩ := hx'
  simp only [bind_tc_ok]
  split
  swap
  · rw [if_neg (by scalar_tac)] at a3
    simp [← a3]
  have le : s.slot ≤ t.val := by scalar_tac
  rw [if_pos le] at a3
  have win : s.slot / T.window = t.val / T.window :=
    le_antisymm (Nat.div_le_div_right le) ((Nat.le_div_iff_mul_le T.window_pos).2 (e₀ ▸ a2))
  have e1 : s₀.slot / T.epoch ≤ s.slot / T.epoch := Nat.div_le_div_right a2
  have e2 : s.slot / T.epoch ≤ t.val / T.epoch := Nat.div_le_div_right le
  have e3 : t.val / T.epoch ≤ t.val := Nat.div_le_self ..
  step as ⟨i4, e4⟩
  step as ⟨i6, e6⟩
  have last : i4 = i6 ↔ s.spent = n := by rw [UScalar.eq_equiv, e4, U32.cast_Usize_val_eq, e6]; simp [hx, b4]
  obtain ⟨p', -, -, q2, q3⟩ := spec_imp_exists (pos hx' win (by omega))
  refine spec_bind (next_draw_spec (k := k) (e := s.slot / T.epoch) hX hB hl x (by rw [← b3]; exact epoch_of_spec (b1 ▸ h) _)
    (spec_mono (pos hx' win (by omega)) fun _ q => ⟨q.1, q.2.1⟩) (by omega) (by omega) (by omega)) ?_
  rintro ⟨r, l'⟩ ⟨hl', hr⟩
  cases r with
  | Err x =>
    show (_ >>= _ : Result _) ⦃ _ ⦄
    simp only [branch_err, bind_tc_ok, residual_eq, spec_ok] at *
    refine ⟨fun q => (by cases q), fun q => (hr ?_).elim⟩
    have := q.1; unfold Holds at *; omega
  | Ok f =>
    show (_ >>= _ : Result _) ⦃ _ ⦄
    simp only [branch_ok, bind_tc_ok] at *
    have hh : Holds B (s₀.slot / T.epoch) := a4.elim (fun e => e ▸ hr.1) id
    step with gap_vartime_spec hG as ⟨γ, hγ, hγ'⟩
    have : γ.val = skip s := by rw [hs s win a1, hγ, hr.2, b4]; rfl
    rw [← this] at a3
    refine spec_bind (advance_spec h hx' (by omega) (by omega) γ (by omega)) ?_
    rintro ⟨o, x'⟩ ⟨ho, hx''⟩
    have lt := T.lt_next s γ.val
    have go (c' : ¬ (s.spent = n ∧ T.lands s γ.val ≠ none)) : Ahead g k xs B β c j l' ∧ (∃ s, IsState k.terms T x' s ∧
        s.spent ≤ n ∧ s₀.slot ≤ s.slot ∧ replayI T skip t.val n s = replayI T skip t.val n s₀ ∧ (s = s₀ ∨ Holds B (s₀.slot / T.epoch))) ∧
        t.val + 1 - x'.slot.val < t.val + 1 - x.slot.val := by
      refine ⟨hl', ⟨_, hx'', ?_, by omega, by rwa [if_neg c'] at a3, .inr hh⟩, by have := hx''.2.2.1; omega⟩
      rw [Ne, T.lands_none] at c'
      rcases T.next_cases s γ.val with u | u | u <;> rw [u.1] <;> simp <;> omega
    cases o with
    | none => exact (spec_ok _).2 (go fun q => q.2 ho.symm)
    | some y =>
      show (if _ then _ else _ : Result _) ⦃ _ ⦄
      split
      swap; · exact (spec_ok _).2 (go fun q => ‹¬ _› (last.2 q.1))
      rw [if_pos ⟨last.1 ‹_›, by rw [← ho]; simp⟩, ← ho] at a3
      split <;> simp [← a3, hh] <;> scalar_tac
end VrfRefine.TableVrf.Lottery
