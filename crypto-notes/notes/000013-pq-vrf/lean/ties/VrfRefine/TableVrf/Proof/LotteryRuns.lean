import VrfRefine.TableVrf.Statement.LotteryGames
import VrfRefine.TableVrf.Proof.Games
import Vrf.Hash.Lottery.Proof.Verify
/-! The composed calls of the lottery give the model's values. -/
noncomputable section
namespace VrfRefine.TableVrf.Lottery
open Classical Aeneas Aeneas.Std Result Rust table_vrf Vrf.Hash Vrf.Hash.Lottery lottery
open Common (Bytes)
variable {t : terms.Terms} {T : Terms} {β : Beacons}
theorem isRate (ρ : Rate) : IsRate (rate ρ) ρ :=
  have := ρ.ok; ⟨(word_val (by omega)).symm, (word_val (by omega)).symm⟩
theorem holds_supply {n e : ℕ} : Holds (supply β n) e ↔ e < min n (2 ^ 20) := by simp [Holds, supply]
theorem agrees_supply (n : ℕ) : Agrees (supply β n) β := fun e h => by
  have h := holds_supply.1 h
  have : (supply β n).values.val[e - (supply β n).first_epoch.val]! = arr 32#usize (β e) := by
    rw [getElem!_pos _ _ (by simpa [supply] using h)]; simp [supply]
  rw [this]; exact (fixed_arr 32#usize _).symm
theorem height_le (h : IsTerms t T) : T.h ≤ 20 := by
  have w := T.window_pos
  have : 2 ^ T.h ≤ 2 ^ 20 := (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd T.size.1 T.cuts.1) w) T.cuts.2.2).trans
    (h.1 ▸ Nat.div_le_self ..)
  exact (Nat.pow_le_pow_iff_right (by decide)).1 this
theorem slot_word (h : IsTerms t T) (c : Fin T.slots) : (word c).val = c.val := word_val (by have := c.2; have := h.1; omega)

theorem verifyOf_eq (V : Verifies) {g X} (hX : Computes g X) (h : IsTerms t T) (account c pk ρ π) :
    verifyOf X t T pk account β c ρ π = T.verify (M := Id) (onDraws g) pk account β c ρ π := by
  have hc := slot_word h c
  have c2 : c.val < 2 ^ 20 := h.1 ▸ c.2
  have cov : Covers (supply β (c / T.epoch + 1)) T (word c).val := by
    have := Nat.div_le_div_right (c := T.epoch) (Nat.div_mul_le_self c T.window)
    have := Nat.div_le_self c T.epoch
    rw [hc]; exact ⟨holds_supply.2 (by omega), holds_supply.2 (by omega)⟩
  refine verdict_of (V := fun k p => T.verify (M := Id) (onDraws g) k account β c ρ p) (by decide) (fun k p u => ?_) (fun k p => ?_) pk π
  · have : p.2.length = T.h := by
      by_contra n; exact u (by unfold Terms.verify; exact if_neg (n ·.2))
    have := height_le h
    rw [wire_length]; omega
  refine WP.spec_mono (V g X hX t T _ ρ _ β (arr 32#usize account) h (isRate ρ) (agrees_supply _) k (word c) p) fun r u y => (u y).trans ?_
  rw [show fixed 32 (arr 32#usize account).val = account from fixed_arr 32#usize _]
  have e (hh) : (⟨(word c).val, hh⟩ : Fin T.slots) = c := Fin.ext hc
  exact ⟨fun ⟨_, k, p, _, u⟩ => ⟨k, p, e _ ▸ u⟩, fun ⟨k, p, u⟩ => ⟨cov, k, p, hc.symm ▸ c.2, (e _).symm ▸ u⟩⟩

/-- The candidates from a state to the end. -/
abbrev tail (T : Terms) (out : T.shape.Pos × Draw → Node) (a : Node) (β : Beacons) (z : State) : List Candidate :=
  T.schedule (M := Id) out a β T.slots z
theorem candidate_rest {out a} {c : ℕ} (hc : c < T.slots) {u : Candidate} : T.candidate (M := Id) out a β c = some u ↔
    u ∈ tail T out a β (T.start (c / T.window)) ∧ u.slot = c := by
  show List.find? _ (T.runI ..) = _ ↔ _ ∈ T.runI .. ∧ _
  rw [Terms.find_of_mem (T.runI_sorted _), T.mem_runI, T.mem_runI]
  refine and_congr_left fun e => exists_congr fun s => and_congr_right fun _ => and_congr_left fun l => ?_
  have := T.lands_eq.1 l.1
  omega
theorem claim_cap {g : Fn} {s pk a} (c : Fin T.slots) : (T.claim (M := Id) g s pk a β c T.cap).map (·.1) =
    (T.candidate (M := Id) (T.outputs (M := Id) g s pk) a β c).map (·.output) := by
  have allows : T.allows T.cap = true := by simp [Terms.allows]
  have admits y : T.admits T.cap y = true := by
    have := Terms.val_lt y; have := T.inside
    simp only [Terms.admits, decide_eq_true_eq]
    exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right ‹_› (Nat.mul_pos this.1 T.cap.ok.2.1))
  refine Option.ext fun y => ?_
  rw [Option.map_eq_some_iff, Option.map_eq_some_iff]
  refine ⟨fun ⟨⟨y, π⟩, h, e⟩ => ?_, fun ⟨u, h, e⟩ => ⟨(y, _), (T.claim_iff _).2 ⟨allows, admits _, u.spent, ?_, rfl⟩, rfl⟩⟩
  · obtain ⟨-, -, n, h, -⟩ := (T.claim_iff _).1 h
    exact ⟨_, h, e⟩
  · rw [h, ← e, ← (T.candidate_iff.1 h).1]

/-- A loop whose measure is known through the invariant. -/
theorem loop_measure {σ α : Type} (I : σ → ℕ → Prop) (post : α → Prop) (body : σ → Result (ControlFlow σ α))
    (h : ∀ x n, I x n → body x ⦃ r => match r with | .done y => post y | .cont x' => ∃ n', I x' n' ∧ n' < n ⦄) (x n) (hx : I x n) :
    loop body x ⦃ post ⦄ := by
  induction n using Nat.strong_induction_on generalizing x with | _ n ih =>
  obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (h x n hx)
  rw [loop, e]
  cases r with
  | done y => simpa using hr
  | cont x' => obtain ⟨n', a, b⟩ := hr; simpa using ih n' b x' a
theorem runs_of (O : Owns) (V : Verifies) (R : Reads) : Runs := by
  intro g X hX t T h account β c
  refine ⟨verifyOf_eq V hX h account c, fun s => ?_⟩
  intro pk
  obtain ⟨At, h0, hA⟩ := O g X hX t T h (arr 32#usize s) (arr 32#usize account)
  replace hA := hA β
  rw [show fixed 32 (arr 32#usize account).val = account from fixed_arr 32#usize _,
    show fixed 32 (arr 32#usize s).val = s from fixed_arr 32#usize _] at hA
  obtain ⟨k₀, e₀, h0⟩ := WP.spec_imp_exists h0
  replace h0 := h0 β
  have hc := slot_word h c
  have c2 : c.val < 2 ^ 20 := h.1 ▸ c.2
  have call ρ : claimCall X t T s account β c ρ ⦃ r => r = T.claim (M := Id) (onDraws g) s pk account β c ρ ⦄ := by
    obtain ⟨k, e, hk⟩ := WP.spec_imp_exists ((hA _ _ h0).2.1 (word c) (hc.symm ▸ c.2))
    replace hk := hk β
    rw [hc] at hk
    let rest := tail T (T.outputs (M := Id) (onDraws g) s pk) account β
    have sorted (z) : (rest z).Pairwise (·.slot < ·.slot) := T.runI_sorted z
    have loop : reach X (supply β (c / T.epoch + 1)) (word c) k ⦃ r => match r with
        | some u => ∃ u', u' ∈ rest (T.start (c / T.window)) ∧ u'.slot = c.val ∧ Claims g T s pk account β u u'
        | none => ∀ u' ∈ rest (T.start (c / T.window)), u'.slot ≠ c.val ⦄ := by
      unfold reach
      refine loop_measure (fun k n => ∃ z pre, At β k z ∧ (rest z).length = n ∧
        rest (T.start (c / T.window)) = pre ++ (rest z) ∧ ∀ u ∈ pre, u.slot < c.val) _ _ ?_ _ _ ⟨_, [], hk, rfl, rfl, by simp⟩
      rintro k n ⟨z, pre, a, rfl, split, early⟩
      obtain ⟨⟨v, k'⟩, e, z', a', hv⟩ := WP.spec_imp_exists ((hA _ _ a).2.2 _ (agrees_supply (c / T.epoch + 1)))
      rw [e, bind_tc_ok]
      rcases v with (_ | u) | err
      · refine WP.spec_ok _ |>.2 fun u hu => ?_
        rw [split, show rest z = rest z' from hv.1] at hu
        rcases List.mem_append.1 hu with m | m
        · exact (early u m).ne
        · have le : z'.slot ≤ u.slot := T.le_of_mem m
          rcases hv.2 with l | l
          · have := c.2; omega
          · have l : min (c.val / T.epoch + 1) (2 ^ 20) ≤ z'.slot / T.epoch := by simpa [supply] using l
            have := Nat.div_le_self c T.epoch
            intro q
            have := Nat.div_le_div_right (c := T.epoch) (q ▸ le)
            omega
      · obtain ⟨u', cons, -, cl⟩ := hv
        have cons : rest z = u' :: rest z' := cons
        obtain ⟨w, ew, hw⟩ := WP.spec_imp_exists cl.1
        simp only [ew, bind_tc_ok, WP.spec_ok, hc]
        split_ifs with c1 c3
        · exact ⟨_, ⟨z', pre ++ [u'], a', rfl, by simp [split, cons], by
            intro x hx; rcases List.mem_append.1 hx with m | m
            exacts [early x m, by rw [List.mem_singleton.1 m]; omega]⟩, by simp [cons]⟩
        · exact ⟨u', by simp [split, cons], by rw [← hw, c3, hc], cl⟩
        · intro x hx ex
          have ne : w.val ≠ c.val := fun q => c3 (UScalar.eq_of_val_eq (q.trans hc.symm))
          have st := sorted z
          rw [split, cons] at hx; rw [cons] at st
          rcases List.mem_append.1 hx with m | m
          · have := early x m; omega
          · rcases List.mem_cons.1 m with rfl | m
            · omega
            · have := List.rel_of_pairwise_cons st m; omega
      · exact absurd hv.2.2.2 (by simp [supply])
    obtain ⟨r, er, hr'⟩ := WP.spec_imp_exists loop
    rw [claimCall, holder, e₀, bind_tc_ok, e, bind_tc_ok, er, bind_tc_ok]
    have none_of (n : ∀ y π, T.claim (M := Id) (onDraws g) s pk account β c ρ ≠ some (y, π)) :
        none = T.claim (M := Id) (onDraws g) s pk account β c ρ := Option.ext fun ⟨y, π⟩ => by simpa using n y π
    cases r with
    | none => exact WP.spec_ok _ |>.2 (none_of fun y π q => by
        obtain ⟨-, -, n, q, -⟩ := (T.claim_iff _).1 q
        exact hr' _ ((candidate_rest c.2).1 q).1 rfl)
    | some u =>
      obtain ⟨u', -, eu, -, lt, cl⟩ := hr'
      obtain ⟨v, ev, hv⟩ := WP.spec_imp_exists (cl _ ρ (isRate ρ))
      rw [show (⟨u'.slot, lt⟩ : Fin T.slots) = c from Fin.ext eu] at hv
      simp only [Option.elim, ev, bind_tc_ok]
      rcases v with (_ | ⟨y, π⟩) | err
      · exact WP.spec_ok _ |>.2 hv.2.symm
      · exact WP.spec_ok _ |>.2 hv.2.2.2.symm
      · exact WP.spec_ok _ |>.2 (none_of fun y π q => hv.2 ((T.claim_iff _).1 q).1)
  have claim ρ : claimOf X t T s account β c ρ = T.claim (M := Id) (onDraws g) s pk account β c ρ := got_of (call ρ)
  refine ⟨?_, claim, fun ρ => (WP.spec_imp_exists (call ρ)).imp fun _ u => u.1, by rw [claim]; exact claim_cap c⟩
  rw [keyOf, got_of (a := some pk)]; · rfl
  rw [holder, e₀, bind_tc_ok]
  have w := (hA _ _ h0).1
  step with w as ⟨u, hu, h2, h3⟩
  have w := R.2.2.2 u
  step with w as ⟨b, hb⟩
  rw [fixed_of hb, hu]
end VrfRefine.TableVrf.Lottery
