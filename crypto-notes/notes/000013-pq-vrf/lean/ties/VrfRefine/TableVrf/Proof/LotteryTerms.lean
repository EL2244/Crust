import VrfRefine.TableVrf.Proof.LotteryFraction
import VrfRefine.TableVrf.Proof.Words
import Vrf.Hash.Lottery.Proof.Run
/-! # Terms, schedules and beacons -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VrfRefine.TableVrf.Lottery
open Aeneas Aeneas.Std Result Aeneas.Std.WP Rust table_vrf Vrf.Hash Vrf.Hash.Lottery lottery
open terms
variable {t : terms.Terms} {T : Lottery.Terms}

theorem zeros_spec (x : U32) {k : ℕ} (h : x.val = 2 ^ k) : core.num.U32.trailing_zeros x ⦃ r => r.val = k ∧ k < 32 ⦄ := by
  have hk : k < 32 := (Nat.pow_lt_pow_iff_right (by decide)).1 (h ▸ x.hBounds : 2 ^ k < 2 ^ 32)
  have e : ∀ k < 32, (List.range 32).findIdx (2 ^ k).testBit = k := by decide
  simp only [core.num.U32.trailing_zeros, spec_ok, h, e k hk]
  exact ⟨u32_mk_val _ (by omega), hk⟩
theorem shift_spec (x y : U32) (h : x.val ∣ 2 ^ 20) :
    (core.num.U32.trailing_zeros x >>= fun i => y >>> i) ⦃ r => r.val = y.val / x.val ⦄ := by
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h
  refine spec_bind (zeros_spec x hk) fun i ⟨hi, _⟩ => ?_
  step as ⟨z, hz⟩
  rw [hz, hi, hk, Nat.shiftRight_eq_div_pow]
theorem IsTerms.window_dvd (h : IsTerms t T) : T.window ∣ 2 ^ 20 := h.1 ▸ T.cuts.1
theorem IsTerms.window_le (h : IsTerms t T) : T.window ≤ 2 ^ 20 := Nat.le_of_dvd (by decide) h.window_dvd
theorem IsTerms.epoch_le (h : IsTerms t T) : T.epoch ≤ 2 ^ 20 := (Nat.le_of_dvd T.window_pos T.cuts.2.1).trans h.window_le
theorem IsTerms.m_le (h : IsTerms t T) : T.m ≤ 2 ^ 20 := T.places.2.trans h.window_le
theorem IsTerms.length_le (h : IsTerms t T) : 2 ^ T.h * (T.per * T.m) ≤ 2 ^ 20 := by
  rw [← Nat.mul_assoc, ← T.windows, ← h.1]
  exact (Nat.mul_le_mul_left _ T.places.2).trans (Nat.div_mul_le_self ..)
theorem IsTerms.chain_le (h : IsTerms t T) : T.per * T.m ≤ 2 ^ 20 := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans h.length_le
theorem IsTerms.h_le (h : IsTerms t T) : T.h ≤ 20 :=
  (Nat.pow_le_pow_iff_right (by decide)).1 ((Nat.le_mul_of_pos_right _ T.sizes.2.1).trans h.length_le)
@[step] theorem epoch_of_spec (h : IsTerms t T) (c : U32) : t.epoch_of c ⦃ r => r.val = c.val / T.epoch ⦄ := by
  rw [h.2.2.1]; exact shift_spec _ _ (h.2.2.1 ▸ T.cuts.2.1.trans h.window_dvd)
@[step] theorem window_of_spec (h : IsTerms t T) (c : U32) : t.window_of c ⦃ r => r.val = c.val / T.window ⦄ := by
  rw [h.2.1]; exact shift_spec _ _ (h.2.1 ▸ h.window_dvd)
@[step] theorem tree_height_spec (h : IsTerms t T) : t.tree_height ⦃ r => r.val = T.h ⦄ := by
  unfold Terms.tree_height
  refine spec_bind (zeros_spec _ h.2.2.2.2.1.symm) fun i ⟨hi, _⟩ => ?_
  simp [hi]
@[step] theorem per_spec (h : IsTerms t T) : t.windows_per_chain ⦃ r => r.val = T.per ⦄ := by
  unfold Terms.windows_per_chain
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have := T.window_pos; have := Nat.two_pow_pos T.h
  step*
  simp only [*, Terms.per]
@[step] theorem chain_length_spec (h : IsTerms t T) : t.chain_length ⦃ r => r.val = T.per * T.m ⦄ := by
  unfold Terms.chain_length
  have := h.chain_le
  have := h.2.2.2.1
  step*
/-- The crate counts steps from one. -/
def IsPos (p : chains.Position) (q : T.shape.Pos) : Prop := p.chain.val = q.1.val ∧ p.step.val = q.2.val + 1
@[step] theorem position_spec (h : IsTerms t T) (w n : U32) (hw : w.val < T.slots / T.window) (hn : n.val < T.m) :
    t.position w n ⦃ p => IsPos p (T.position w.val n.val) ⦄ := by
  unfold terms.Terms.position
  have := h.chain_le
  have hm := h.2.2.2.1
  have := T.per_pos
  have l : w.val % T.per * T.m + n.val < T.per * T.m := by nlinarith [Nat.mod_lt w.val T.per_pos]
  step as ⟨p, e0⟩
  step as ⟨i, e⟩
  step as ⟨i1, e1⟩
  have l' : i1.val * t.shape.positions.val + n.val < 2 ^ 20 := by rw [e1, e0, ← hm]; omega
  step*
  rw [IsPos, T.position_fst hw, T.position_snd _ hn, hm, ← e0, ← e1]
  exact ⟨e, by simp only [*]⟩
theorem long_spec (t : terms.Terms) : t.has_long_epochs ⦃ _ => True ⦄ := by
  unfold Terms.has_long_epochs
  have : t.shape.epoch_slots.val * t.cap.numerator.val ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by scalar_tac) (by scalar_tac)
  step*
@[step] theorem divide_spec (a b : terms.Rate) : a.divide b ⦃ x y =>
    x.val = a.numerator.val * b.denominator.val ∧ y.val = b.numerator.val * a.denominator.val ⦄ := by
  unfold Rate.divide
  have m (x y : U32) : x.val * y.val ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by scalar_tac) (by scalar_tac)
  have := m a.numerator b.denominator; have := m b.numerator a.denominator
  step*
theorem threshold_spec (h : IsTerms t T) {r ρ} (hr : IsRate r ρ) : t.threshold r ⦃ v => match v with
    | .Ok x => T.allows ρ ∧ ∀ y, x.admits y ⦃ b => b = T.admits ρ (full y) ⦄
    | .Err e => e = .RateAboveCap ∧ ¬ T.allows ρ ⦄ := by
  unfold Terms.threshold
  obtain ⟨c1, c2⟩ := h.2.2.2.2.2
  obtain ⟨r1, r2⟩ := hr
  step as ⟨x, y, hx, hy⟩
  rw [← r1, ← c2] at hx; rw [← c1, ← r2] at hy
  split
  · simp only [spec_ok, Terms.allows, ← hx, ← hy]; scalar_tac
  · simp only [spec_ok, Terms.allows, ← hx, ← hy]
    refine ⟨by scalar_tac, fun z => ?_⟩
    unfold Threshold.admits
    step*
    simp only [Terms.admits, ← hx, ← hy, UScalar.lt_equiv, *]
theorem registers : Registers := by
  refine ⟨fun n d => ?_, fun s c => ?_, ?_, ?_, ?_⟩
  · have no (h : d.val = 0 ∨ d.val < n.val) : ¬ ∃ ρ, IsRate ⟨n, d⟩ ρ := fun ⟨ρ, a, b⟩ => by
      have := ρ.ok; dsimp only at a b; omega
    unfold Rate.new
    split
    · exact (spec_ok _).2 ⟨rfl, no (by scalar_tac)⟩
    split
    · exact (spec_ok _).2 ⟨rfl, no (by scalar_tac)⟩
    · exact (spec_ok _).2 ⟨rfl, ⟨n.val, d.val, by scalar_tac, by scalar_tac, d.hBounds⟩, rfl, rfl⟩
  · have no (h : ¬ (2 ^ 20 % s.window_slots.val = 0 ∧ s.window_slots.val % s.epoch_slots.val = 0 ∧
        2 ^ 20 / s.window_slots.val % s.chains.val = 0 ∧ 0 < s.positions.val ∧ s.positions.val ≤ s.window_slots.val ∧
        0 < c.numerator.val ∧ c.numerator.val < c.denominator.val)) : ¬ ∃ T, IsTerms ⟨s, c⟩ T := fun ⟨T, h1, h2, h3, h4, h5, h6, h7⟩ => by
      have := T.cuts; have := T.places; have := T.inside
      simp only [← Nat.dvd_iff_mod_eq_zero] at h
      simp_all
    unfold Terms.new
    simp only [core.num.U32.is_multiple_of, UScalar.is_multiple_of, BAD_WINDOW, BAD_EPOCH, BAD_CHAINS, BAD_POSITIONS, BAD_CAP, bind_tc_ok]
    step as ⟨n, hn⟩
    split
    swap; · exact (spec_ok _).2 ⟨⟨_, rfl⟩, no (by simp_all)⟩
    split
    swap; · exact (spec_ok _).2 ⟨⟨_, rfl⟩, no (by simp_all)⟩
    rename_i a1 a2
    have w0 : s.window_slots.val ≠ 0 := fun z => by simp [z, hn] at a1
    step as ⟨n', hn'⟩
    step as ⟨q, hq⟩
    split
    swap; · exact (spec_ok _).2 ⟨⟨_, rfl⟩, no (by simp_all)⟩
    rename_i a3
    iterate 4 (split; · exact (spec_ok _).2 ⟨⟨_, rfl⟩, no (by scalar_tac)⟩)
    simp only [beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero, hn, hq, hn'] at a1 a2 a3
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (a3.trans (Nat.div_dvd_of_dvd a1))
    exact (spec_ok _).2 ⟨rfl, ⟨2 ^ 20, _, _, s.positions.val, k, ⟨c.numerator.val, c.denominator.val, by scalar_tac, by scalar_tac,
      c.denominator.hBounds⟩, by decide, ⟨a1, a2, hk ▸ a3⟩, by scalar_tac, by scalar_tac⟩, rfl, rfl, rfl, rfl, hk.symm, rfl, rfl⟩
  · unfold Terms.ONE_BEACON Rate.ONE_IN_A_THOUSAND
    step*
    exact ⟨rfl, i_post.symm, i1_post.symm, rfl, rfl, rfl, rfl⟩
  · unfold Terms.PER_SLOT_ONE_CHAIN Rate.ONE_IN_A_THOUSAND; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · unfold Terms.PER_SLOT_EIGHT_CHAINS Rate.ONE_IN_A_THOUSAND; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Schedules -/
def IsState (t : terms.Terms) (T : Lottery.Terms) (x : schedule.Schedule) (s : State) : Prop :=
  x.terms = t ∧ x.window.val = s.slot / T.window ∧ x.slot.val = s.slot ∧ x.spent.val = s.spent
theorem at_window_spec (h : IsTerms t T) (w : U32) (hw : w.val * T.window ≤ 2 ^ 20) :
    schedule.Schedule.at_window t w ⦃ x => IsState t T x (T.start w.val) ⦄ := by
  unfold schedule.Schedule.at_window Terms.impl.shape
  have hw' := hw
  rw [h.2.1] at hw'
  step*
  exact ⟨rfl, (T.start_window _).symm, by rw [T.start_slot, h.2.1, i_post], rfl⟩
theorem wends_le (h : IsTerms t T) {s : State} (hs : s.slot < T.slots) : T.wends s ≤ 2 ^ 20 := by
  have := Nat.mul_le_mul_right T.window (T.window_lt hs)
  rwa [Nat.div_mul_cancel T.cuts.1, h.1] at this
theorem advance_spec (h : IsTerms t T) {x s} (hx : IsState t T x s) (hs : s.slot < T.slots) (hm : s.spent < T.m) (g : U32)
    (hg : g.val < 2 ^ 31) : x.advance g ⦃ o x' => o.map (·.val) = T.lands s g.val ∧ IsState t T x' (T.next s g.val) ⦄ := by
  obtain ⟨rfl, h2, h3, h4⟩ := hx
  have := wends_le h hs; have := T.ends_le s; have := h.m_le; have := h.1; have := T.epoch_pos; have := T.window_pos
  have he := h.2.2.1
  have : s.slot / T.epoch ≤ s.slot := Nat.div_le_self ..
  have : s.slot / T.window ≤ s.slot := Nat.div_le_self ..
  unfold schedule.Schedule.advance Terms.impl.shape schedule.Schedule.epoch
  simp only [bind_tc_ok]
  step as ⟨i, e⟩
  step as ⟨i1, e1⟩
  have : i1.val * x.terms.shape.epoch_slots.val = T.ends s := by rw [e1, e, h3, ← he]; rfl
  step as ⟨z, ez⟩
  step as ⟨l, el⟩
  refine spec_bind (Pₘ := fun (a, b, o) => o.map (·.val) = T.lands s g.val ∧ T.next s g.val = if b.val = T.m ∨
    a.val / T.window ≠ s.slot / T.window then T.start (s.slot / T.window + 1) else ⟨a.val, b.val⟩) ?_ ?_
  · unfold Terms.next
    split
    · rw [T.lands_eq.2 ⟨by scalar_tac, rfl⟩]
      step*
      simp only [*, Option.map_some, and_self]
    · rw [T.lands_none.2 (by scalar_tac)]
      simp only [spec_ok, Option.map_none, true_and, ez, this, h4]; rfl
  · rintro ⟨a, b, o⟩ ⟨ho, hab⟩
    have nx (w : U32) (hw : w.val = x.window.val + 1) : schedule.Schedule.at_window x.terms w ⦃ y =>
        IsState x.terms T y (T.start (s.slot / T.window + 1)) ⦄ := by
      rw [← h2, ← hw]; exact at_window_spec h w (by rw [hw, h2]; assumption)
    rw [hab]
    show (if _ then _ else _ : Result _) ⦃ _ ⦄
    have hp := h.2.2.2.1
    split
    · rw [if_pos (.inl (by scalar_tac))]
      step as ⟨w, hw⟩
      step with nx as ⟨y, hy⟩
      exact ⟨ho, hy⟩
    · step as ⟨v, hv⟩
      split
      · rw [if_pos (.inr (by scalar_tac))]
        step as ⟨w, hw⟩
        step with nx as ⟨y, hy⟩
        exact ⟨ho, hy⟩
      · rw [if_neg (by scalar_tac)]
        exact (spec_ok _).2 ⟨ho, rfl, by scalar_tac, rfl, rfl⟩

/-! ## Beacons -/
theorem end_before_spec (B : draw.Beacons) (e : U32) :
    B.end_before e ⦃ b => b = true ↔ B.first_epoch.val + B.values.val.length ≤ e.val ⦄ := by
  unfold draw.Beacons.end_before
  split
  · step*
  · simp only [spec_ok]; scalar_tac
theorem get_spec {B : draw.Beacons} {β} (h : Agrees B β) (e : U32) : B.get e ⦃ r => match r with
    | .Ok y => Holds B e.val ∧ full y = β e.val
    | .Err x => x = .MissingBeacon ∧ ¬ Holds B e.val ⦄ := by
  unfold draw.Beacons.get
  split
  · exact (spec_ok _).2 ⟨rfl, fun k => by have := k.1; scalar_tac⟩
  step with end_before_spec as ⟨b, hb⟩
  split
  · exact (spec_ok _).2 ⟨rfl, fun k => by have := k.2; scalar_tac⟩
  have k : Holds B e.val := ⟨by scalar_tac, by scalar_tac⟩
  have := k.2
  step*
  refine ⟨k, ?_⟩
  rw [h _ k, n_post, a_post, getElem!_pos _ _ (by scalar_tac)]
  congr 3; scalar_tac
@[step] theorem account_spec (a : Digest) : draw.Account.node a ⦃ y => full y = fixed 32 a.val ⦄ := from_bytes_spec a
end VrfRefine.TableVrf.Lottery
