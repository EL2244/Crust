import VrfRefine.LatticeVrf.Proof.ClaimParts
/-! # Claims -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
/-- A negative v - s wraps modulo 2^256, and the two sides then differ in both forms. -/
theorem clear_wrap {v s u : ℕ} (hv : v < 2 ^ 200) (h0 : 0 < s) (hs : s ≤ 2 ^ 211) (hu : (u : ℤ) = (v - s) % 2 ^ 256) :
    u * 45045 % 2 ^ 256 / 2 ^ 166 = (v + s) % 2 ^ 256 * 45045 % 2 ^ 256 / 2 ^ 166 ↔
      (45045 * (v - s) : ℤ) / 2 ^ 166 = 45045 * (v + s) / 2 ^ 166 := by
  rw [Nat.mod_eq_of_lt (a := v + s) (by omega), Nat.mod_eq_of_lt (a := (v + s) * 45045) (by omega)]
  by_cases c : s ≤ v
  · rw [show u = v - s by omega, Nat.mod_eq_of_lt (by omega), show (45045 * (v - s) : ℤ) = ((v - s) * 45045 : ℕ) by omega,
      show (45045 * (v + s) : ℤ) = ((v + s) * 45045 : ℕ) by omega, show (2 ^ 166 : ℤ) = (2 ^ 166 : ℕ) from (Nat.cast_pow 2 166).symm,
      ← Int.natCast_div, ← Int.natCast_div, Int.natCast_inj]
  · rw [← mod_of (r := 2 ^ 256 - (s - v) * 45045) (k := 45044) (by omega) (by omega)]
    have : (45045 * (v - s) : ℤ) / 2 ^ 166 < 0 := by omega
    have : 0 ≤ (45045 * (v + s) : ℤ) / 2 ^ 166 := by omega
    exact iff_of_false (by omega) (by omega)
theorem clear_iff {b : Bytes} (h : b.length ≤ 99) : Clear cat1 b ↔ ∀ i, (45045 * (centres cat1 b i - (2 ^ (213 - 2 * b.length) : ℕ))) / 2 ^ 166
    = 45045 * (centres cat1 b i + (2 ^ (213 - 2 * b.length) : ℕ)) / 2 ^ 166 := by
  have e : (cat1.G * cat1.unit b.length : ℤ) = (2 ^ (213 - 2 * b.length) : ℕ) := by
    rw [← Nat.cast_mul, unit_eq h, show cat1.G = 2 ^ 13 by rfl, ← pow_add]; congr 2; omega
  simp only [Clear, e, Q_cast, mul_assoc, scale_eq, J, Nat.cast_ofNat]
theorem claim_from_bytes_spec (b : Slice U8) : claim.Claim.from_bytes b ⦃ r => match r with
    | .Ok c => IsClaim c (bytes b.val)
    | .Err e => ¬ ClaimOk cat1 (bytes b.val) ∧ e = if 0 < b.val.length ∧ b.val.length ≤ 99 then .UnclearClaim else .ProofLength ⦄ := by
  unfold claim.Claim.from_bytes claim.Claim.from_bytes_loop
  have := value_bits_val; have := scalars_val
  have h99 : params.MAX_CLAIM_BYTES.val = 99 := by simp [params.MAX_CLAIM_BYTES]
  have h13 : params.SLACK_BITS.val = 13 := by simp [params.SLACK_BITS]
  have l99 : cat1.longest = 99 := rfl
  simp only [core.slice.Slice.is_empty, bind_tc_ok, decide_eq_true_eq, Slice.length]
  split
  · exact (WP.spec_ok _).2 ⟨fun h => by have := h.1; rw [bytes_length] at this; omega, by rw [if_neg (by omega)]⟩
  split
  · have : 99 < b.val.length := by scalar_tac
    exact (WP.spec_ok _).2 ⟨fun h => by have := h.2.1; rw [bytes_length] at this; omega, by rw [if_neg (by omega)]⟩
  have hl : b.val.length ≤ 99 := by scalar_tac
  have h0 : 0 < b.val.length ∧ b.val.length ≤ 99 := ⟨by omega, hl⟩
  have hl' : (bytes b.val).length ≤ 99 := by rwa [bytes_length]
  step as ⟨p, hp⟩
  rw [Slice.len_val, Slice.length] at hp
  step as ⟨j, hj⟩
  replace hj : j.val = p.val := by rw [hj, cast32 _ (by omega)]
  step as ⟨k, hk⟩
  step as ⟨l, hl⟩
  step as ⟨s, hs⟩
  have q : 2 ^ (213 - 2 * b.val.length) ≤ 2 ^ 211 := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [num_one, one_mul, show l.val = 213 - 2 * b.val.length by omega, Nat.mod_eq_of_lt (by omega)] at hs
  have cl := clear_iff hl'
  rw [bytes_length, ← hs] at cl
  refine span_loop stepsSize _ (fun n (x : Array u256.U256 4#usize) => ∀ i : Fin cat1.m, i.val < n →
    value x i = centres cat1 (bytes b.val) i ∧ (45045 * (centres cat1 (bytes b.val) i - num s)) / 2 ^ 166 =
      45045 * (centres cat1 (bytes b.val) i + num s) / 2 ^ 166) _ _ _ _ (fun _ h => absurd h (Nat.not_lt_zero _)) ?_ ?_
  · intro i it it' x _ hi e hx
    simp only [claim.Claim.from_bytes_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    have i4 : i.val < 4 := by omega
    refine WP.spec_bind (centre_of_spec b ‹_› i i4) fun v hv => ?_
    have ev : centres cat1 (bytes b.val) ⟨i.val, i4⟩ = num v := by rw [centres_eq hl', bytes_length, hv]
    have w := fun u => clear_wrap (v := num v) (s := num s) (u := u) (by rw [hv]; exact centre_lt ‹_› (unpack_lt ..))
      (by rw [hs]; positivity) (by rwa [hs])
    step as ⟨u, hu⟩
    refine WP.spec_bind (scale_spec u) fun u1 h1 => ?_
    step as ⟨u2, h2⟩
    refine WP.spec_bind (scale_spec u2) fun u3 h3 => ?_
    obtain ⟨c, hc, hc'⟩ := WP.spec_imp_exists (eq_spec u1 u3)
    rw [ne_of_eq u256.U256.Insts.CoreCmpPartialEqU256 hc, bind_tc_ok]
    rw [h1, h3, h2, w _ hu, ← ev] at hc'
    cases c
    · refine (WP.spec_ok _).2 (.inr ⟨_, rfl, fun h => ?_, by rw [if_pos h0]⟩)
      exact absurd (hc'.2 (cl.1 h.2.2 _)) Bool.false_ne_true
    · simp only [Bool.not_true, Bool.false_eq_true, if_false]
      step as ⟨a, ha⟩
      refine .inl ⟨_, rfl, fun i' hi' => ?_⟩
      rw [value, ha, Array.set_val_eq, get_set _ (by scalar_tac)]
      split
      · obtain rfl : i' = ⟨i.val, i4⟩ := Fin.ext ‹_›
        exact ⟨ev.symm, hc'.1 rfl⟩
      · exact hx i' (by omega)
  · intro it it' x e hx
    simp only [claim.Claim.from_bytes_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v, hv⟩
    have m (i : Fin cat1.m) := hx i (by have : i.val < 4 := i.isLt; omega)
    exact ⟨_, rfl, by rw [hv], ⟨by rw [bytes_length]; exact h0.1, hl', cl.2 fun i => (m i).2⟩, funext fun i => (m i).1⟩
theorem shortest_spec (w) (hw : ∀ i, value w i < 2 ^ 200) : claim.Claim.shortest w ⦃ o => match o with
    | some c => ∃ b, claimOf cat1 (value w) = some b ∧ IsClaim c b
    | none => claimOf cat1 (value w) = none ⦄ := by
  unfold claim.Claim.shortest claim.Claim.shortest_loop
  have h99 : params.MAX_CLAIM_BYTES.val = 99 := by simp [params.MAX_CLAIM_BYTES]
  have l99 : cat1.longest = 99 := rfl
  step as ⟨m, hm⟩
  refine span_scan stepsSize _ (fun k => ∀ n, 1 ≤ n → n < k → ¬ Clear cat1 (prefixClaim cat1 (value w) n)) _ _ _
    (fun n h h' => absurd h' (Nat.not_lt.2 h)) ?_ ?_
  · intro n it it' h1 h2 e h
    replace h1 : 1 ≤ n.val := h1
    simp only [claim.Claim.shortest_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine WP.spec_bind (prefix_spec w hw n h1 (by omega)) fun v hv => ?_
    refine WP.spec_bind (claim_from_bytes_spec _) fun r hr => ?_
    rw [deref_val, hv] at hr
    cases r with
    | Ok c => exact (WP.spec_ok _).2 (.inr ⟨_, rfl, _, Claims.claimOf_iff.2 ⟨_, h1, by omega, rfl, hr.ok.2.2, h⟩, hr⟩)
    | Err _ =>
      refine (WP.spec_ok _).2 (.inl ⟨rfl, fun k hk hk' => ?_⟩)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with c | rfl
      · exact h k hk c
      · exact fun c => hr.1 ⟨by rw [fits.length]; exact hk, by rw [fits.length]; omega, c⟩
  · intro it it' e h
    simp only [claim.Claim.shortest_loop.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
    refine ⟨_, rfl, Option.eq_none_iff_forall_not_mem.2 fun c hc => ?_⟩
    obtain ⟨n, h1, h2, -, h3, -⟩ := Claims.claimOf_iff.1 hc
    exact h n h1 (by omega) h3
/-- A clear claim is long, and its centres are reduced. -/
theorem IsClaim.facts {c b} (h : IsClaim c b) : 32 ≤ b.length ∧ b.length ≤ 99 ∧ cat1.unit b.length = 2 ^ (200 - 2 * b.length) ∧
    ∀ i, Vrf.Lattice.centres cat1 b i < 2 ^ 200 := by
  have hl : b.length ≤ 99 := h.ok.2.1
  refine ⟨?_, hl, unit_eq hl, fun i => ?_⟩
  · by_contra c
    have := (clear_iff hl).1 h.ok.2.2 ⟨0, by decide⟩
    have q : 2 ^ 151 ≤ 2 ^ (213 - 2 * b.length) := Nat.pow_le_pow_right (by norm_num) (by omega)
    generalize 2 ^ (213 - 2 * b.length) = s at *
    omega
  · rw [centres_eq hl]; exact_mod_cast centre_lt hl (unpack_lt ..)
theorem unit_bits_spec {c b} (h : IsClaim c b) : c.unit_bits ⦃ n => n.val = 200 - 2 * b.length ⦄ := by
  unfold claim.Claim.unit_bits
  have := value_bits_val
  have hl := h.facts.2.1
  have e : c.bytes.len.val = b.length := by rw [← h.bytes, bytes_length, vec_len_val]
  step as ⟨p, hp⟩
  step as ⟨j, hj⟩
  replace hj : j.val = p.val := by rw [hj, cast32 _ (by omega)]
  step as ⟨k, hk⟩
  omega
end VrfRefine.LatticeVrf
