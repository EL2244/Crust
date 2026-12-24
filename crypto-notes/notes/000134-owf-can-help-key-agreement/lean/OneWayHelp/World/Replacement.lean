import OneWayHelp.World.Execution
import OneWayHelp.World.Visits
import Shared.Probability.Concentration.Rare

/-!
# The helper does not betray two new keys

Put the two entries of an action in the places of two old ones. A fixed query to the helper notices only if it hits one
of the two addresses, or if it is a call of `dec` that finds the new entry of Bob. For that it has to predict the bits
of the action's codeword at random positions, with the help of some other codeword. This is unlikely when the codewords
are far apart.
-/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography Function
variable {κ : Param}

/-! ## Good sessions -/

/-- The fraction of the positions at which two words differ by `c`. -/
def differBy (w w' : Word κ) (c : F2) : ℝ := (unif (Position κ)).pr fun p => w p.1 p.2 + w' p.1 p.2 = c

/-- No entry has the label `k`, and every other codeword agrees with that of `k` in between a quarter and three quarters
of the positions. -/
structure SessionData.GoodFor (D : SessionData κ) (k : Label κ) : Prop where
  lacks : D.Lacks k
  far : ∀ k', k' ≠ k → ∀ c, differBy (D.frame.code k') (D.frame.code k) c ≤ 3 / 4

/-- Hoeffding's inequality for a random word. -/
theorem pr_differBy_gt (w' : Word κ) (c : F2) :
    ((unif (Position κ → F2)).pr fun w => 3 / 4 < differBy (curry w) w' c) ≤ 1 / 2 ^ (κ.val ^ 10 + 1 + κ.val) := by
  have long : 2 * 4 ^ 2 * (κ.val ^ 10 + 1 + κ.val + 1) ≤ Fintype.card (Position κ) := by
    have twice : 2 * Fintype.card (Position κ) = κ.val ^ 11 := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← mul_assoc,
        Nat.mul_div_cancel' (dvd_pow κ.two_dvd (by omega)), ← pow_add]
    have : 1024 * κ.val ^ 10 ≤ κ.val ^ 11 := κ.pow_succ_ge 10
    have : 1024 * κ.val ≤ κ.val ^ 10 := κ.mul_le_pow 8
    have := κ.large
    omega
  refine ((rare_lt_abs_pr_sub (· = c) four_pos long).comp_equiv (.addRight (uncurry w'))).mono fun w h => ?_
  change _ < |differBy (curry w) w' c - _|
  rw [pr_unif_eq, ZMod.card]
  exact lt_abs.2 (.inl (by push_cast; linarith))

namespace SessionData

theorem pr_not_lacks (k : Label κ) :
    ((unif (SessionData κ)).pr fun D => ∃ a, (D.entryA a).1 = k) ≤ 1 / 2 ^ κ.val := by
  refine (Law.pr_exists_le_card_mul_const (p := 1 / 2 ^ κ.val ^ 10) _ fun a => ?_).trans_eq ?_
  · have entry : IsPart (fun D : SessionData κ => D.entryA a) (·.putA a) := by constructor <;> simp [putA]
    refine entry.pr_le fun D => ?_
    simp only [putA, update_self]
    exact ((pr_unif_fst (· = k)).trans (pr_str_eq k)).le
  · rw [card_str]
    exact κ.addresses_div 9

theorem pr_not_far (k : Label κ) : ((unif (SessionData κ)).pr fun D =>
    ∃ p : Label κ × F2, p.1 ≠ k ∧ 3 / 4 < differBy (D.frame.code p.1) (D.frame.code k) p.2) ≤ 1 / 2 ^ κ.val := by
  refine (Law.pr_exists_le_card_mul_const (p := 1 / 2 ^ (κ.val ^ 10 + 1 + κ.val)) _ fun p => ?_).trans_eq ?_
  · have codeword : IsPart (fun D : SessionData κ => uncurry (D.frame.code p.1))
        fun D w => { D with frame.code := update D.frame.code p.1 (curry w) } := ⟨by simp, by simp, by simp⟩
    refine codeword.pr_le fun D => (Law.pr_mono _ fun w h => ?_).trans (pr_differBy_gt (D.frame.code k) p.2)
    simpa only [update_self, update_of_ne h.1.symm] using h.2
  · rw [Fintype.card_prod, card_str, ZMod.card, pow_add, pow_add]
    push_cast
    field_simp

/-- Most sessions are good. -/
theorem pr_not_goodFor (k : Label κ) : ((unif (SessionData κ)).pr fun D => ¬D.GoodFor k) ≤ 2 / 2 ^ κ.val := by
  refine le_trans (Law.pr_le_add _ fun D bad => ?_) ((add_le_add (pr_not_lacks k) (pr_not_far k)).trans_eq (by ring))
  by_contra h
  exact bad ⟨fun a e => h (.inl ⟨a, e⟩), fun k' ne c => not_lt.1 fun close => h (.inr ⟨(k', c), ne, close⟩)⟩

/-! ## The three kinds of query -/

variable (D : SessionData κ) (act : Action κ)

theorem pr_hitsA (a : AddressA κ) : ((unif (Outcome κ)).pr fun o => o.1.1 = a) ≤ 1 / 2 ^ κ.val :=
  ((pr_unif_fst fun x : AddressA κ × Word κ => x.1 = a).trans (pr_unif_fst (· = a))).trans_le (pr_addressA_eq a)

theorem pr_hitsB (b : AddressB κ) : ((unif (Outcome κ)).pr fun o => o.2.1 = b) ≤ 1 / 2 ^ κ.val :=
  ((pr_unif_snd fun x : AddressB κ × Positions κ => x.1 = b).trans (pr_unif_fst (· = b))).trans_le (pr_addressB_eq b)

theorem answerA_replace_of_miss {o : Outcome κ} {a : SecretA κ} (h : o.1.1 ≠ a.1) :
    (D.replace act o).answerA a = D.answerA a := congrArg (D.frame.answerA a) (update_of_ne h.symm ..)

theorem answerB_replace_of_miss {o : Outcome κ} {b : AddressB κ} (h : o.2.1 ≠ b) :
    (D.replace act o).answerB b = D.answerB b := congrArg (D.frame.answerB b) (update_of_ne h.symm ..)

variable {D act}

/-- The new entry of Bob is unlikely to give the reply `m` to an old entry of Alice. -/
theorem GoodFor.pr_consistent (good : D.GoodFor act.1) (a : AddressA κ) (m : Reply κ) :
    ((unif (Positions κ)).pr fun T => bitsAt (D.frame.code (D.entryA a).1) T + (D.frame.newB act T).2 = m) ≤
      1 / 2 ^ κ.val := by
  have : 1024 * κ.val ≤ κ.val ^ 5 := κ.mul_le_pow 3
  let E (r : Fin (κ.val ^ 5)) (p : Position κ) : Prop :=
    D.frame.code (D.entryA a).1 p.1 p.2 + D.frame.code act.1 p.1 p.2 = m r - act.2 r
  calc _ ≤ (unif (Positions κ)).pr fun T => ∀ r, E r (T r) := Law.pr_mono _ fun T h r => by
        simp only [E, ← h, Frame.newB, bitsAt, Pi.add_apply]
        ring
    _ = ∏ r, (unif (Position κ)).pr (E r) := (congrArg (Law.pr · _) (unif_fun ..)).trans (Law.pr_pi_forall _ E)
    _ ≤ ∏ _r : Fin (κ.val ^ 5), (3 / 4 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => Law.pr_nonneg ..) fun r _ => good.far _ (good.lacks a) _
    _ ≤ (3 / 4) ^ (3 * κ.val) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ ≤ _ := by rw [pow_mul, ← one_div_pow]; gcongr; norm_num

/-- Making the test fail at one place changes the result of a search only if that place was the result. -/
theorem find?_congr_off {α : Type} {p p' : α → Bool} {b₀ : α} (same : ∀ b, b ≠ b₀ → p' b = p b) (fails : p' b₀ = false)
    {l : List α} (other : l.find? p ≠ some b₀) : l.find? p' = l.find? p := by
  induction l <;> grind

theorem GoodFor.pr_decode_ne (good : D.GoodFor act.1) (a : SecretA κ) (m : Reply κ) :
    ((unif (Outcome κ)).pr fun o => o.1.1 ≠ a.1 ∧ (D.replace act o).decode a m ≠ D.decode a m) ≤ 2 / 2 ^ κ.val := by
  let E (T : Positions κ) : Prop := bitsAt (D.frame.code (D.entryA a.1).1) T + (D.frame.newB act T).2 = m
  have consistent : ((unif (Outcome κ)).pr fun o => E o.2.2) ≤ 1 / 2 ^ κ.val :=
    ((pr_unif_snd fun x : AddressB κ × Positions κ => E x.2).trans (pr_unif_snd E)).trans_le (good.pr_consistent a.1 m)
  refine le_trans (Law.pr_le_add _ fun o ⟨miss, ne⟩ => ?_)
    ((add_le_add (pr_hitsB ((D.decode a m).getD 0)) consistent).trans_eq (by ring))
  by_contra h
  refine ne ?_
  have other : D.decode a m ≠ some o.2.1 := fun e => h (.inl (by rw [e]; rfl))
  rw [decode_eq] at other
  rw [decode_eq, decode_eq]
  refine find?_congr_off (fun b hb => decide_eq_decide.2 ?_) (decide_eq_false fun e => h (.inr ?_)) other
  · simp only [reply, replace, putA, putB, update_of_ne hb, update_of_ne miss.symm]
  · simp only [reply, replace, putA, putB, update_self, update_of_ne miss.symm] at e
    exact e

end SessionData

theorem Layer.pr_not_goodFor (σ : Session κ) (k : Label κ) :
    ((unif (Layer κ)).pr fun Z => ¬(Z.session σ).GoodFor k) ≤ 2 / 2 ^ κ.val :=
  (isPart_session σ).pr_le fun Z => by simpa only [update_self] using SessionData.pr_not_goodFor k

theorem Layer.session_replace_self (Z : Layer κ) (σ : Session κ) (act : Action κ) (o : Outcome κ) :
    (Z.replace σ act o).session σ = (Z.session σ).replace act o := update_self ..

/-- **A fixed query to the helper is unlikely to notice the new keys.** -/
theorem Layer.pr_ask_replace_ne {Z : Layer κ} {σ : Session κ} {act : Action κ} (good : (Z.session σ).GoodFor act.1)
    (x : Query (Helper κ)) :
    ((unif (Outcome κ)).pr fun o => ask (Z.replace σ act o).toHelper x ≠ ask Z.toHelper x) ≤ 3 / 2 ^ κ.val := by
  obtain ⟨m, same⟩ := Layer.ask_congr x
  -- The other sessions do not change at all.
  have lift {β : Type} (f : SessionData κ → β) {o : Outcome κ} (h : f ((Z.session σ).replace act o) = f (Z.session σ))
      (σ' : Session κ) : f ((Z.replace σ act o).session σ') = f (Z.session σ') := by
    by_cases e : σ' = σ
    · rw [e, session_replace_self, h]
    · exact congrArg f (update_of_ne e ..)
  generalize visit x = v at same
  rcases v with q | q
  · refine le_trans (Law.pr_le_add _ fun o ne => ?_) ((add_le_add (SessionData.pr_hitsA (Z.keyA q.1).2.1)
      (good.pr_decode_ne (Z.keyA q.1).2 m)).trans_eq (by ring))
    refine or_iff_not_imp_left.2 fun miss => ⟨miss, fun e => ne (same (Z.replace σ act o) Z _ _
      ⟨rfl, lift (·.answerA (Z.keyA q.1).2) (SessionData.answerA_replace_of_miss _ _ miss) _⟩ fun q' hq => ?_)⟩
    obtain rfl := Sum.inl.inj hq
    exact congrArg (Option.map fun b => Z.keyB.symm (q.2, b)) (lift (·.decode (Z.keyA q.1).2 m) e _)
  · refine (Law.pr_mono _ fun o ne => by_contra fun miss => ?_).trans
      ((SessionData.pr_hitsB (Z.keyB q.1).2).trans (by gcongr; norm_num))
    exact ne (same (Z.replace σ act o) Z _ _
      ⟨rfl, lift (·.answerB (Z.keyB q.1).2) (SessionData.answerB_replace_of_miss _ _ miss) _⟩ fun _ h => nomatch h)

end OneWayHelp
