import VrfRefine.TableVrf.Proof.LotteryReplay
import VrfRefine.TableVrf.Proof.ChainTree
/-! # The verifier and the parsers -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VrfRefine.TableVrf.Lottery
open Aeneas Aeneas.Std Result Aeneas.Std.WP Rust table_vrf Vrf.Hash Vrf.Hash.Lottery lottery
open Common (Bytes)
variable {T : Lottery.Terms}
/-- The output that the verifier reads at the state s. -/
def opened (H : Point Node Node Draw → Node) (T : Lottery.Terms) (pk a : Node) (β : Beacons) (x : Node) (n : ℕ) (v : Bool) (s : State) : Node :=
  ChainTree.output (M := Id) H T.shape pk (T.input a β v s).1 ((trailI H n x).getD s.spent x) (T.input a β v s).2
theorem verify_iff (H : Point Node Node Draw → Node) (pk a β) (t : Fin T.slots) (r π y) : T.verify (M := Id) H pk a β t r π = some y ↔
    T.allows r ∧ π.2.length = T.h ∧ ∃ n, seekI H pk (T.position (t / T.window) 0).1 π.2 T.m 0
      ((hop H)^[(T.position (t / T.window) 0).2 + 1] π.1) = some n ∧
    replayI T (fun s => T.gapQuick (opened H T pk a β π.1 n false s)) t n (T.start (t / T.window)) = true ∧
    T.admits r (opened H T pk a β π.1 n true ⟨t, n⟩) ∧ opened H T pk a β π.1 n true ⟨t, n⟩ = y := by
  rw [← ChainTree.down_eq]
  unfold Terms.verify
  dsimp only
  split_ifs with c
  · simp only [c.1, c.2, true_and]
    show (match seekI H pk _ π.2 T.m 0 (ChainTree.down (M := Id) H _ π.1) with | none => _ | some n => _) = _ ↔ _
    cases seekI H pk (T.position (t / T.window) 0).1 π.2 T.m 0 (ChainTree.down (M := Id) H ((T.position (t / T.window) 0).2 + 1) π.1) with
    | none => exact ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => (by cases h)⟩
    | some n =>
      show (if replayI T (fun s => T.gapQuick (opened H T pk a β π.1 n false s)) t n (T.start (t / T.window)) = true then
        (if T.admits r (opened H T pk a β π.1 n true ⟨t, n⟩) then some (opened H T pk a β π.1 n true ⟨t, n⟩) else none) else none) = _ ↔ _
      split_ifs <;> simp [*]
  · exact ⟨fun h => (by cases h), fun h => (c ⟨h.1, h.2.1⟩).elim⟩

theorem opened_spec {g : Bytes → Node} [X : Ext] (hX : Computes g X) (k : verifier.PublicKey) (h : IsTerms k.terms T) (w : U32)
    (hw : w.val < T.slots / T.window) (p : chains.Opening) : k.opened_secrets w p ⦃ r =>
      let S := seekI (onDraws g) (full k.root) (T.position w.val 0).1 (Chain.proof p).2 T.m 0
        ((hop (onDraws g))^[(T.position w.val 0).2 + 1] (Chain.proof p).1)
      match r with
      | .Ok v => (Chain.proof p).2.length = T.h ∧ ∃ n < T.m, S = some n ∧ v.val.length = n + 1 ∧
          ∀ i ≤ n, full v.val[i]! = (hop (onDraws g))^[n - i] (full p.secret)
      | .Err _ => (Chain.proof p).2.length ≠ T.h ∨ S = none ⦄ := by
  unfold verifier.PublicKey.opened_secrets merkle.Path.height terms.Terms.impl.shape
  simp only [bind_tc_ok]
  step as ⟨i, hi⟩
  have l : (Chain.proof p).2.length = p.path.val.length := by simp [Chain.proof]
  split
  · exact (spec_ok _).2 (.inl (by scalar_tac))
  have := T.places; have := h.m_le; have := h.chain_le; have hm := h.2.2.2.1
  step as ⟨q, hq⟩
  obtain ⟨h1, h2⟩ := hq
  have : (T.position w.val 0).2.val < T.per * T.m := (T.position w.val 0).2.2
  change _ = (T.position w.val 0).1.val at h1; change _ = (T.position w.val 0).2.val + 1 at h2
  step as ⟨z, hz⟩
  refine spec_mono (opened_loop hX _ _ _ _ _ _ z (by omega) hz) fun r hr => ?_
  rw [h1, h2, ← hm] at hr
  cases r with
  | Ok v => exact ⟨by scalar_tac, hr⟩
  | Err _ => exact .inr hr
theorem verifiesAny : VerifiesAny := by
  intro g X hX k T r ρ B β h hr hB c hc p
  simp only [verify_iff]
  have hw := T.window_lt hc
  unfold verifier.PublicKey.verify
  refine spec_bind (threshold_spec h hr) fun v hv => ?_
  cases v with
  | Err _ => simp only [branch_err, bind_tc_ok, residual_eq, spec_ok]; simp [hv.2]
  | Ok θ =>
  simp only [branch_ok, bind_tc_ok]
  step as ⟨w, ew⟩
  step as ⟨e, ee⟩
  refine spec_bind (get_spec hB e) fun v hb => ?_
  rw [ee] at hb
  cases v with
  | Err _ => simp only [branch_err, bind_tc_ok, residual_eq, spec_ok]; simp [Covers, hb.2]
  | Ok b =>
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (opened_spec hX k h w (ew ▸ hw) p) fun v ho => ?_
  rw [ew] at ho
  cases v with
  | Err _ => simp only [branch_err, bind_tc_ok, residual_eq, spec_ok]; rcases ho with ho | ho <;> simp [ho, -Function.iterate_succ]
  | Ok xs =>
  obtain ⟨hl, n, hn, hS, hx, hxs⟩ := ho
  simp only [branch_ok, bind_tc_ok, hS, hl, hv.1, Option.some.injEq, exists_eq_left', true_and, Covers, hb.1, and_true]
  have tr (i : ℕ) (hi : i ≤ n) : (trailI (onDraws g) n (Chain.proof p).1).getD i (Chain.proof p).1 = full xs.val[i]! := by
    rw [(trailI_get ..).2 _ i hi, hxs i hi]; rfl
  refine spec_bind (replay_spec hX k h hB c hc hb.1 xs.deref hn (by rw [deref_val, hx])
    (fun s => T.gapQuick (opened (onDraws g) T (full k.root) (fixed 32 k.account.val) β (Chain.proof p).1 n false s)) ?_) fun v hr => ?_
  · intro s h1 h2
    simp only [opened, gapDraw, ChainTree.output, Terms.input, tr _ h2, deref_val, h1, T.position_fst hw, T.position_snd _ (h2.trans_lt hn),
      T.position_snd _ T.places.1, add_zero, Nat.add_right_comm]
  cases v with
  | Err _ => simp only [branch_err, bind_tc_ok, residual_eq, spec_ok, ← and_assoc, ← hr]; simp
  | Ok u =>
  simp only [branch_ok, bind_tc_ok, ← and_assoc, ← hr, true_and]
  have := h.m_le
  step as ⟨i, hi⟩
  have hi : i.val = n + 1 := by rw [hi, UScalar.cast_val_eq, vec_len_val, hx]; exact Nat.mod_eq_of_lt (by simp; omega)
  step as ⟨i', hi'⟩
  step as ⟨q, hq⟩
  obtain ⟨h1, h2⟩ := hq
  rw [ew, show i'.val = n by omega] at h1 h2
  step as ⟨a, ha⟩
  refine spec_bind (hX.draws ..) fun d hd => spec_bind (hd e b).2 fun y hy => spec_bind (hv.2 y) fun z hz => ?_
  have : opened (onDraws g) T (full k.root) (fixed 32 k.account.val) β (Chain.proof p).1 n true ⟨c.val, n⟩ = full y := by
    rw [hy, draw, index_eq h1, index_eq h2, index_eq ee, hb.2, ha, opened, tr _ le_rfl, hxs _ le_rfl, Nat.sub_self]; rfl
  rw [this, ← hz]
  clear hz hy
  split <;> simp [*]

theorem key_parses (b : Slice U8) (t a) : Parses (verifier.PublicKey.from_bytes b t a) b 32 fun k =>
    bytes b.val = .ofFn (full k.root) ∧ k.terms = t ∧ k.account = a := by
  have : verifier.PublicKey.BYTES.val = 32 := by simp [verifier.PublicKey.BYTES, bytes_val]
  unfold Parses verifier.PublicKey.from_bytes
  rw [check_length_eq]
  split <;> rename_i c
  · simp only [bind_tc_ok, branch_ok]
    step as ⟨x, hx⟩
    exact ⟨by omega, by rw [ofFn_full, hx, List.take_of_length_le (by simp; omega)]; rfl⟩
  · simp only [bind_tc_ok, branch_err, residual_eq, WP.spec_ok]
    exact ⟨by omega, _, _, rfl, this, by simp⟩
theorem ticket_parses (b : Slice U8) {t} (h : IsTerms t T) : Parses (verifier.Ticket.from_bytes b t) b (32 * (1 + T.h))
    fun p => p.path.val.length = T.h ∧ bytes b.val = wire (Chain.proof p) := by
  have := h.h_le
  unfold Parses verifier.Ticket.from_bytes
  step as ⟨n, hn⟩
  obtain ⟨r, e, h⟩ := WP.spec_imp_exists (read_spec b n (by omega))
  rw [e]; rw [hn] at h
  cases r <;> simpa only [bind_tc_ok, branch_ok, branch_err, residual_eq, WP.spec_ok] using h
theorem ticket_bytes (p : chains.Opening) (h : p.path.val.length ≤ 32) :
    verifier.Ticket.to_bytes p ⦃ y => bytes y.val = wire (Chain.proof p) ⦄ := by
  unfold verifier.Ticket.to_bytes merkle.Path.height
  simp only [bind_tc_ok]
  step with size_spec as ⟨n, hn⟩
  step as ⟨v, hv⟩
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  have w := write_spec p v.slice (by show v.val.length = _; simp [hv, hn])
  step with w as ⟨r, _, hr⟩
  exact hr
theorem parsers : Parsers := by
  refine fun b t => ⟨fun a => spec_mono (key_parses b t a) fun r h => ?_, fun T h => ⟨?_, spec_mono (ticket_parses b h) fun r k => ?_⟩⟩
  · cases r with
    | Err _ => exact h
    | Ok k => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, spec_mono (to_bytes_spec _) fun y hy => bytes_injective (hy.trans h.2.1.symm)⟩
  · have := h.h_le
    unfold terms.Terms.ticket_bytes
    step as ⟨n, hn⟩
    exact spec_mono (size_spec n (by omega)) fun _ e => hn ▸ e
  · have := h.h_le
    cases r with
    | Err _ => exact k
    | Ok p => exact ⟨k.1, k.2.2, spec_mono (ticket_bytes p (by have := k.2.1; omega)) fun y hy => bytes_injective (hy.trans k.2.2.symm)⟩
theorem reads : Reads := by
  refine ⟨fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩, fun r r' ρ ρ' h h' => ?_, fun k => to_bytes_spec _⟩
  obtain ⟨⟨x, y⟩, e, hx, hy⟩ := spec_imp_exists (divide_spec r r')
  rw [terms.Rate.Insts.CoreCmpPartialEqRate.eq, e, bind_tc_ok, h.1, h.2, h'.1, h'.2, ← hx, ← hy]
  exact congrArg ok (decide_eq_decide.2 (UScalar.eq_equiv ..))
theorem verifies : Verifies := by
  intro g X hX t T r ρ B β a h hr hB pk c π
  unfold check
  rcases (key_parses pk t a).cases with ⟨k, e, -, hk, rfl, rfl⟩ | ⟨_, e, hk⟩
  swap
  · rw [given_err e]; simp only [WP.spec_ok, Option.map_none, reduceCtorEq, false_iff]
    rintro y ⟨-, k, p, _, h, -⟩; exact hk (by simpa using congrArg List.length h)
  rw [given_ok e]
  by_cases hc : c.val < 2 ^ 20
  swap
  · rw [given_err ((slot_new c).trans (congrArg ok (if_neg hc)))]; simp only [WP.spec_ok, Option.map_none, reduceCtorEq, false_iff]
    rintro y ⟨-, k, p, h', -⟩; exact hc (h.1 ▸ h')
  rw [given_ok ((slot_new c).trans (congrArg ok (if_pos hc)))]
  rcases (ticket_parses π h).cases with ⟨p, e, -, hl, hp⟩ | ⟨_, e, hp⟩
  · rw [given_ok e]
    obtain ⟨v, e, hv⟩ := spec_imp_exists (verifiesAny g X hX k T r ρ B β h hr hB c (h.1 ▸ hc) p)
    have same (y) : (Covers B T c.val ∧ ∃ k' p', ∃ h : c.val < T.slots, bytes pk.val = .ofFn k' ∧ bytes π.val = wire p' ∧
        T.verify (M := Id) (onDraws g) k' (fixed 32 k.account.val) β ⟨c.val, h⟩ ρ p' = some y) ↔ ∃ u, v = .Ok u ∧ full u = y := by
      rw [hv]
      refine and_congr_right fun _ => ⟨?_, fun u => ⟨_, _, _, hk, hp, u⟩⟩
      rintro ⟨k', p', _, h1, h2, h3⟩
      rwa [List.ofFn_injective (hk.symm.trans h1), wire_inj (hp.symm.trans h2)]
    simp only [same]
    cases v with
    | Err _ => rw [given_err e]; simp
    | Ok u =>
      rw [given_ok e, types.Output.to_bytes]
      step as ⟨b, hb⟩
      simp [fixed_of hb]
  · rw [given_err e]; simp only [WP.spec_ok, Option.map_none, reduceCtorEq, false_iff]
    rintro y ⟨-, k, p, _, -, h2, h3⟩
    have := congrArg List.length h2
    rw [wire_length, ((verify_iff ..).1 h3).2.1, bytes_length] at this
    omega
end VrfRefine.TableVrf.Lottery
