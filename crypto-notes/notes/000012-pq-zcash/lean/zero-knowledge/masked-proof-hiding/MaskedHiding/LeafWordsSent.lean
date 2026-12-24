import MaskedHiding.ChainGoodCoins
/-! The messages of the wallet proof's protocol hold every word of the view, and passing coins meet the conditions of `fed_coins`. -/
open Finset Classical
noncomputable section
namespace MaskedHiding.HidingStatements
open Reproofs Law MaskedHiding LeafRounds
variable {F L K : Type} [Field F] [Field L] [Field K] [Algebra (ZMod 2) F] [Algebra F K] [Algebra F L]
  [Algebra (ZMod 2) K] [Finite F] [Finite L] [Finite K] {P : Prog F K}

theorem sel_sum (w : P.Wds L) : ∑ i ∈ range (P.q + 24), P.sel i w = w := by
  have := P.hq
  have k : ∀ {α : Type} [AddCommMonoid α] (a : α) (j), j < P.q + 24 → ∑ i ∈ range (P.q + 24), (if i = j then a else 0) = a :=
    fun a j l => by simp [l]
  refine Prod.ext (Prod.ext (Prod.ext (Prod.ext ?_ (funext fun n => ?_)) (funext fun i => ?_)) ?_) ?_ <;>
    simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Prog.sel] <;> refine k _ _ ?_
  exacts [by omega, by omega, by have := P.time_lt i; omega, by omega, by omega]

/-- After step 7, the messages sent so far add up to all words of steps 0 to 7, each of which has a place of its own.  The last message
opens the columns at the points. -/
theorem leaf_words_sent {J Val M T Nn Sn St V : Type} [AddCommGroup V] (Z : Sched P L J Val M T Nn Sn St V) (x md u m cs) :
    let v := view (P.fed Z.pF x (Z.xiOf cs) (Z.hOf cs)) (Z.pts (pre cs Z.tp)) md u m
    (P.q + 24 ≤ cs.length → (((Z.prover x md u).view m cs).map fun a => a.elim id 0).sum = v.1) ∧
    (Z.n ≤ cs.length → ∀ t, (Z.iop x).opens ((Z.prover x md u).view m cs) (Z.pts (pre cs Z.tp) t) = some (v.2.2 t)) := by
  intro v
  refine ⟨fun l => ?_, fun l t => ?_⟩
  · have k : ∀ cs, ((msgs (Z.out · v) cs).map fun a => a.elim id 0).sum = ∑ i ∈ range (min cs.length (P.q + 24)), P.sel i v.1 := fun cs => by
      induction cs with
      | nil => simp [msgs, fed, Sched.out]
      | cons y cs ih =>
        rw [msgs, show fed (Z.out · v) (y :: cs) = msgs (Z.out · v) cs from rfl, List.map_cons, List.sum_cons, ih, Sched.out, if_neg (by simp)]
        by_cases e : (y :: cs).length ≤ P.q + 24
        · rw [if_pos e, min_eq_left e, min_eq_left (by simp at e; omega), List.length_cons, sum_range_succ, add_comm]; rfl
        · rw [if_neg e, min_eq_right (not_le.mp e).le, min_eq_right (by simp at e; omega)]
          split_ifs <;> exact zero_add _
    rw [show (Z.prover x md u).view m cs = _ from Z.reads x md u m cs (fun _ _ => rfl) (fun _ => rfl) fun _ => rfl, k, min_eq_right l, sel_sum]
  · have := Z.htp
    simp only [Sched.iop, Prover.view, Sched.prover, Sched.out, List.head?_cons, Option.bind_some]
    rw [if_neg (by rintro rfl; simp at l; omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp only [Sum.elim_inr]
    rw [(Z.pts _).injective.extend_apply]

/-- Lemma 6 feeds Theorem 5 -/
theorem passing_fed (hF : Nat.card F = 2 ^ 16) (hK : Nat.card K = 2 ^ 128) :
    (∀ h, P.Passing (P.q + 24) h → CoinsGood P h) ∧ ∃ h, P.Passing (P.q + 24) h := by
  refine ⟨fun h p => ?_, (P.extend hF hK (i := 0) (h := 0) (fun i l => by omega) (P.q + 24)).imp fun h a => by simpa using a.2⟩
  have g := P.good hF le_rfl p
  have d := P.good_eq h g
  obtain ⟨g1, g2, g3, -, g5, g6⟩ := g
  rw [← P.lc3] at g2 g5 g6
  have := P.hq; have := P.ha; have := P.hk
  refine ⟨by rw [Prog.lc3]; exact g1, by rw [← Prog.al_link] at g2; exact g2, fun n => ?_, d, eq_top_iff.mpr ?_, eq_top_iff.mpr ?_⟩
  · have := g3 (P.q0 + 1 + 13 * n.val + 6) (by omega)
    simp only [add_assoc (P.q0 + 1 + 13 * n.val)] at this
    exact this
  · rw [← g5 ⟨P.na / 8, by omega⟩ ⟨P.na % 8 / 2, by omega⟩ ⟨P.na % 2 * 2, by omega⟩]
    refine Submodule.span_mono ?_
    rintro _ ⟨⟨d, c⟩, rfl⟩
    have b := fun i => Bool.toNat_le (c i)
    have := b 0; have := b 1; have := b 2; have := b 3; have := b 4; have := b 5
    have y : yv (Prog.mkY ⟨P.na / 8, by omega⟩ ⟨P.na % 8 / 2, by omega⟩ ⟨P.na % 2 * 2, by omega⟩ d) = 8 * P.na + d := by
      simp only [yv, Prog.mkY]; omega
    refine ⟨_, 32 * (c 0).toNat + 16 * (c 1).toNat + 8 * (c 2).toNat + 4 * (c 3).toNat + 2 * (c 4).toNat + (c 5).toNat, by omega,
      y.ge.trans' (by omega), y.trans_lt (by omega), ?_⟩
    simp only [Prog.wt, Prog.call_ex, Prog.rho_link]
    rw [if_neg (by omega), ← Prog.eq_link]; rfl
  · rw [← g6]
    refine Submodule.span_mono ?_
    rintro _ ⟨⟨c, d⟩, rfl⟩
    exact ⟨⟨(0, Prog.mkY 0 0 c d), .inl (by show 64 * 0 + 16 * 0 + 4 * c.val + d.val < _; omega)⟩, rfl,
      by show 64 * 0 + 16 * 0 + 4 * c.val + d.val < _; omega, Eq.symm (congrArg (· * _) (Fin.prod_univ_four _))⟩
end MaskedHiding.HidingStatements
