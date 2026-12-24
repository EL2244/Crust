import PrunedLedger.CoinPlanEvidence
import PrunedLedger.AuthorityLocality
/-! Devices accept plans, and their evidence passes the file of the row (any H) -/
namespace PrunedLedger.M.Job
variable {T : Table} {H : Hash Nat} {S : Scheme Nat} {G : Tokens} {J : Job}
theorem eff_c : (J.eff T H).c = J.c T := plan_c
section
variable (hT : T.Ok) (k : J.Fit T H S)
include k
theorem Fit.lam : 1 ≤ J.r.lam := by have := k.thr; rcases h : J.r.lam with _ | _ <;> simp_all; omega
theorem Fit.who {n} : J.who n ∈ J.sg := by
  have := k.sg.1; have := k.thr.1
  rw [Job.who, ← List.getElem_eq_getD (h := by omega)]; exact List.getElem_mem _
theorem Fit.rise {n n'} (h : n < n') (h' : n' < J.A.thr) : (J.who n).place < (J.who n').place := by
  have := k.sg.1
  rw [Job.who, Job.who, ← List.getElem_eq_getD (h := by omega),
    ← List.getElem_eq_getD (h := by omega)]
  exact List.pairwise_iff_getElem.1 k.sg.2.1 _ _ _ _ (by omega)
theorem Fit.seat {s} (m : s ∈ J.sg) : (J.slot T H S s).Seated H (J.A.pol H).root ∧ (J.slot T H S s).place = s.place := by
  have a := k.sg.2.2.2 s m
  have := sibs_ok (h := H .mem) 4 (J.A.leaves H) s.place (H .lf [S.pub s.r, H .tk [s.ask]])
    ((List.getElem?_eq_some_iff.1 a).1.trans_le k.sg.2.2.1) (by simp [Roster.leaves, a, Signer.key])
  exact ⟨⟨sibs_len .., this.1⟩, this.2⟩
/-- the first t slots from number b, all below thr -/
theorem Fit.run {b m t} (h : ∀ i < m, i < t → b + i < J.A.thr) :
    let l := ((List.range m).map fun i => J.slot T H S (J.who (b + i))).take t
    Rise l ∧ ∀ s ∈ l, s.Seated H (J.A.pol H).root ∧ ∃ i < m, b + i < J.A.thr ∧ s.place = (J.who (b + i)).place := by
  simp only [← List.map_take, List.take_range, Rise, List.pairwise_map, List.forall_mem_map, List.mem_range]
  have p := fun i (a : i < min t m) => k.seat (k.who (n := b + i))
  exact ⟨List.pairwise_lt_range.imp_of_mem fun a c l => by
      rw [List.mem_range] at a c; rw [(p _ a).2, (p _ c).2]; exact k.rise (by omega) (h _ (by omega) (by omega)),
    fun i a => ⟨(p i a).1, i, by omega, h i (by omega) (by omega), (p i a).2⟩⟩
include hT
theorem Fit.rowOf : T.Lists (J.eff T H).br ∧ T.rowOf (J.eff T H) = J.r :=
  have l : T.Lists (J.eff T H).br := ⟨_, k.row, k.br.symm⟩
  ⟨l, List.inj_on_of_nodup_map (List.pairwise_map.2 (hT.rise.imp And.right)) l.mem.1 k.row (l.mem.2.trans k.br)⟩
theorem Fit.sigs (hS : S.Correct) (ne : J.r.file ≠ .Eo) : Files T H S G (J.eff T H) (J.sigs T H S) := by
  have hP := hT.par _ k.row
  rw [Files, Table.parOf, (k.rowOf hT).2]
  intro j hj; rw [eff_c] at hj
  have a : (J.sigs T H S).a j = J.au T H S j := by simp [Ev.a, Job.sigs, List.getD, hj]
  have lam := k.lam; have thr := k.thr
  have s1 : (J.au T H S j).S1 (T.par J.r) H ((J.eff T H).a j) := ⟨dcell_β _, plan_a hj⟩
  have sRange : (J.au T H S j).SRange (T.par J.r) H ((J.eff T H).a j) j := ⟨s1, Nat.zero_le _, hj⟩
  have pv : (J.au T H S j).Prev H ((J.eff T H).prev j) (H .rng [(J.au T H S j).ζ', 0, J.c T]) := by
    rw [Au.Prev, Eff.prev, eff_c]
    refine (plan_a (Nat.mod_lt _ (by exact Nat.zero_lt_of_lt hj))).trans
      (congrArg (fun l => H .cell [H .rk (H .rng [(J.au T H S j).ζ', 0, J.c T] :: l), (J.au T H S j).rest']) ?_)
    have := dcell_β (P := T.par J.r) (H := H) (K := J.A.keys H) (q := J.q) (z := J.coins H) (dec := id)
      ((j + J.c T - 1) % J.c T)
    simp only [au, Job.c] at this ⊢
    generalize DCell.β _ = β at this ⊢
    cases β with | nil => exact absurd this hP.C.ne | cons => rfl
  have sg : (J.au T H S j).AllSign H S ((J.eff T H).tx H) := by
    simp only [Au.AllSign, au, cell, List.forall_mem_map]
    exact fun i _ => ⟨(k.seat k.who).1, hS _ _⟩
  have len : J.r.file ≠ .Cy → (J.au T H S j).slots.length = J.r.lam := fun n => by simp [au, cell, n]
  have far : J.r.file ≠ .Cy → J.r.lam < J.A.thr → (J.au T H S j).slots =
      (List.range J.r.lam).map fun i => J.slot T H S (J.who (J.r.lam * j + i)) := fun n w => by
    simp only [au, cell, if_neg n, if_pos w, List.map_map]; rfl
  have near : J.A.thr ≤ J.r.lam → Rise ((J.au T H S j).slots.take J.A.thr) := fun w => by
    have := (k.run (b := 0) (m := if J.r.file = .Cy then J.A.thr else J.r.lam) (t := J.A.thr) (by omega)).1
    simp only [au, cell, Nat.not_lt.2 w, if_false, List.map_map, Nat.zero_add] at this ⊢; exact this
  have wide : J.r.file ≠ .Cy → J.r.lam < J.A.thr → (J.au T H S j).W H J.r.lam ((J.eff T H).prev j) j ∧
      ∀ s ∈ (J.au T H S j).live J.r.lam j, s.Seated H (J.A.pol H).root := fun n w => by
    obtain ⟨r1, r2⟩ := k.run (b := J.r.lam * j) (m := J.r.lam) (t := J.A.thr - J.r.lam * j) (by omega)
    rw [← far n w] at r1 r2
    refine ⟨⟨⟨by simp only [au, Au.Γ, coins, w, and_self, if_true], ?_⟩, thr.2.2, r1, fun p s m => ?_, fun p s m => ?_⟩,
      fun s m => (r2 s m).1⟩
    · simpa only [au, Au.Γ, Au.pred, coins, w, and_self, if_true, pred_mod hj] using pv
    · obtain ⟨i, -, b, c⟩ := (r2 s (List.mem_of_mem_head? m)).2
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
      rw [c]; simp only [au, bd, pred_mod hj, Nat.succ_ne_zero, if_false, Nat.succ_sub_one, Nat.mul_succ] at b ⊢
      exact k.rise (by omega) b
    · obtain ⟨i, l, b, c⟩ := (r2 s (List.mem_of_mem_getLast? m)).2
      rw [c]; change _ < J.A.thr at p
      rcases (show J.r.lam * j + i ≤ J.r.lam * j + J.r.lam - 1 by omega).lt_or_eq with e | e
      exacts [(k.rise e (by omega)).le, e ▸ le_rfl]
  have nr := k.narrow
  cases f : J.r.file <;> simp only [CellOk, a] <;> rw [f] at len far wide nr
  · exact ⟨sRange, len nofun, sg, nr nofun, near (nr nofun)⟩
  · exact ⟨sRange, len nofun, sg, (Nat.lt_or_ge _ _).symm.imp (fun w => ⟨w, near w⟩) fun w => ⟨w, (wide nofun w).1⟩⟩
  · have l : (J.au T H S j).slots.length = J.A.thr := by simp [au, cell, f]
    have := near (nr nofun); rw [List.take_of_length_le l.le] at this
    exact ⟨sRange, thr.1, l, sg, List.pairwise_map.2 (this.imp Nat.ne_of_lt)⟩
  · exact absurd f ne
omit hT in
theorem Fit.links (hG : J.Answered T H G) (f : J.r.file = .Eo) (cid) : LinkedMode.Pass (T.par J.r) H G cid (J.eff T H) (J.links T H S G) := by
  refine ⟨hG f _ (.head _), fun j hj => ?_⟩
  rw [Job.eff_c] at hj ⊢
  simp only [LinkedMode.Ev.k, Job.links, List.getD, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
  refine ⟨rfl, ⟨M.dcell_β _, M.plan_a hj⟩, rfl, by rw [List.length_map, k.sg.1]; exact (max_eq_right k.thr.1).symm, ?_, fun x m => ?_⟩
  · erw [List.map_map, List.map_congr_left (g := (·.place)) fun y m => (k.seat m).2]
    exact List.pairwise_map.2 (k.sg.2.1.imp Nat.ne_of_lt)
  · have m := List.mem_zipIdx_iff_getElem?.1 m
    rw [List.getElem?_map] at m
    obtain ⟨y, m, e⟩ := Option.map_eq_some_iff.1 m
    rw [← e]; refine ⟨(k.seat (List.mem_of_getElem? m)).1, ?_⟩
    split
    · rw [← ‹x.2 = J.li›, m]; rfl
    · exact hG f _ (.tail _ (List.mem_of_getElem? m))
theorem Fit.files (hS : S.Correct) (hG : J.Answered T H G) : LinkedOwners.Files T H S G (J.eff T H) (J.ev T H S G) := by
  rw [LinkedOwners.Files, Table.parOf, (k.rowOf hT).2]; split
  exacts [k.links hG ‹_› _, k.sigs hT hS ‹_›]
end
theorem Ok.fit (k : J.Ok T H S) : J.Fit T H S := ⟨k.row, k.br, k.thr, k.narrow, k.sg⟩
theorem Ok.press (hT : T.Ok) (k : J.Ok T H S) (n) : (J.press T H S n).Ok T H := by
  have hP := hT.par _ k.row
  obtain ⟨l, e⟩ := k.fit.rowOf hT
  obtain ⟨d1, d2, d3⟩ := plan_device (z := J.coins H) (dec := id) (memo := (J.eff T H).memo) hP k.req
  have c : (J.press T H S n).eff.c = J.c T := eff_c
  have e' : T.rowOf (J.press T H S n).eff = J.r := e
  have cp : 0 < J.c T := Req.c_pos hP k.req
  refine ⟨l, rfl, by rw [Table.parOf, e']; exact d1, ⟨rfl, c.symm, by rw [e', c]; exact k.full, ?_,
    Option.isSome_iff_exists.2 ⟨_, d2⟩, d3⟩, k.d3.imp_right fun a => ⟨_, List.mem_map_of_mem (List.mem_range.2 cp), a⟩,
    by rw [Press.D4, e', c]; exact k.thr.2, c ▸ cp⟩
  simp only [Job.press, Job.plan, M.plan, Run.acts, List.flatMap_map, dcell, flat_items hP, List.length_map, pitems_len]
end PrunedLedger.M.Job
