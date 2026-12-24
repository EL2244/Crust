import PrunedLedger.StepGameBreak
import PrunedLedger.HidingCorollary
/-! Lemmas for the privacy game: finding a row of the upgrade table by branch number, the word cc of a payment released in the either-order mode, and that a run of the game never fails the test Enter from a state that passes it, holds the plans' tokens and keeps their cc words. -/
namespace PrunedLedger.M
open Hide
variable {T : Table}
theorem pick_mem (hT : T.Ok) (br) : T.pick br ∈ T.rows := by
  obtain ⟨r, m, -⟩ := hT.zero
  unfold Table.pick; cases e : T.rows.find? _ with
  | some x => exact List.mem_of_find?_eq_some e
  | none => cases q : T.rows <;> simp_all
theorem pick_eq (hT : T.Ok) {r} (m : r ∈ T.rows) : T.pick r.br = r := by
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun x : Row => x.br = r.br)).2 ⟨r, m, by simp⟩)
  have a := List.find?_some e
  rw [Table.pick, e]
  exact List.inj_on_of_nodup_map (f := Row.br) (List.pairwise_map.2 (hT.rise.imp And.right)) (List.mem_of_find?_eq_some e) m
    (of_decide_eq_true a)
theorem rows_ok (hT : T.Ok) {w} (m : w ∈ T.rows) (g : ∀ r ∈ T.rows, r.ν ≤ w.ν) : (T.rowsAt w).Ok :=
  have a := hT.par w m
  ⟨a, fun _ => have q := pick_mem hT _; have b := hT.par _ q; ⟨b.C, b.M, a.L, b.ν.trans_le (g _ q), a.cap, a.d, a.d'⟩⟩
theorem ancs_tab (hT : T.Ok) (w H ch ℓ) : ancs (tab (T.par w)) H ch ℓ = ancs T H ch ℓ ∧ an (tab (T.par w)) H ch ℓ = an T H ch ℓ := by
  have s : span (tab (T.par w)) H = span T H := by
    rw [show tab (T.par w) = ⟨T.par w, T.lg, []⟩ by rw [tab, show (T.par w).E = _ from hT.E, Nat.log2_two_pow]]; rfl
  have a : ancs (tab (T.par w)) H ch ℓ = ancs T H ch ℓ := by
    induction ℓ with | zero => rfl | succ ℓ ih => rw [ancs, ih, s]; rfl
  exact ⟨a, by rw [an, a, s]; rfl⟩
theorem cc_len : ∀ l : List Nat, (ccCalls l).length = l.length / 2
  | [] | [_] => by simp [ccCalls]
  | _ :: _ :: l => by simp [ccCalls, cc_len l]; omega
/-- plans and the cc words kept for them -/
def Memos {U} (P : Rows) (E : Env U Nat) (h : Hon U Nat) (b : Bx) (μ : List (List Nat)) : Prop :=
  μ = h.plans.map (fun e => (ccCalls (e.ots P E)).map (·.val E.H)) ∧ (∀ e ∈ h.plans, e.ots P E ⊆ b.ots) ∧ Enter E b
open Classical in
theorem enter {U} {P : Rows} {S' dc S} {E : Env U Nat} {s} (A : AdvStep U) : ∀ R h b μ, Memos P E h b μ →
    gameStep P T S' dc S (fun _ _ b => ¬ Enter E b) E s A R h b μ = false := by
  induction A with
  | out => exact fun _ _ _ _ k => by simp [gameStep, k.2.2]
  | ask c k ih => exact ih _
  | put r x D k ih => exact fun R h b μ q => ih _ _ _ _ _ (by simpa only [Memos, Enter, (put_L x).2, Bx.list] using q)
  | move m c D k ih =>
    intro R h b μ ⟨q1, q2, q3⟩; rw [gameStep]; split; swap; · rfl
    refine ih _ _ _ _ _ ?_
    cases m with
    | plan x =>
      simp only [Pair.move, moveR]; split; swap; · exact ⟨q1, q2, q3⟩
      exact ⟨by simp [q1, Hon.add], List.forall_mem_append.2 ⟨fun e m _ a => List.mem_append_right _ (q2 e m a),
        List.forall_mem_singleton.2 fun _ a => List.mem_append_left _ (List.mem_reverse.2 a)⟩,
        fun ρ m => (q3 ρ m).imp fun _ a => ⟨fun _ b => List.mem_append_right _ (a.1 b), a.2⟩⟩
    | release p ch ℓ fee =>
      simp only [Pair.move, moveR]; split; · exact ⟨q1, q2, q3⟩
      rename_i Y e
      simp only [Option.bind_eq_some_iff, proveForm, Option.ite_none_right_eq_some, Option.some.injEq] at e
      obtain ⟨e, he, -, -, rfl⟩ := e
      refine ⟨q1, q2, List.forall_mem_cons.2 ⟨⟨_, q2 e (List.mem_of_getElem? he), fun f j hj => ?_⟩, q3⟩⟩
      have l : ((ccCalls (e.ots P E)).map (·.val E.H)).length = e.q.c (P.of e.q.ext) := by
        simp [cc_len, Entry.ots, show E.eo e.q.ext = true from f]
      have c : (e.plan P E).run.eff.A.length = e.q.c (P.of e.q.ext) := by simp [Entry.plan, PrunedLedger.plan]
      simp only [build, Eff.cc, Eff.c, q1, List.getD, List.getElem?_map, he, Option.map_some, Option.getD_some, c,
        List.length_append, l, Nat.add_sub_cancel] at hj ⊢
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem (l ▸ hj)]
      exact List.getElem_mem _
    | _ => exact ⟨q1, q2, q3⟩
end PrunedLedger.M
