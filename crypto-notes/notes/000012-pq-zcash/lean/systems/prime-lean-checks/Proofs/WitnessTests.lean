import Proofs.EmptyBlocks
import Proofs.KernelSort
/-! The Bool tests imply the statements on runs. -/
namespace PrimeDesign.KernelDemo
variable {c : Cfg} {α : Type}
theorem meets_ok {p : Pg α} {f : α → List Ev → Bool} : meets p f = true ↔ ∃ a, p.run E = some a ∧ f a (p.log E) = true := by
  simp only [meets, go_eq, Option.any_eq_true]
theorem tidy_ok {L} (h : tidy L) : ¬ Pair E L ∧ ¬ Slip L := ⟨(clean_ok h).1, (clean_ok h).2.1⟩
theorem signs_ok {a k L} (h : signs a k L) : ∃ m, .sig a k m ∈ L := by
  obtain ⟨e, he, h⟩ := List.any_eq_true.mp h
  cases e with
  | sig b y m => obtain ⟨rfl, rfl⟩ := of_decide_eq_true h; exact ⟨m, he⟩
  | _ => cases h
theorem mined_take (l : List (Str × Nat)) (n : Nat) : mined (expand (l.take n)) ⊆ mined (expand l) := by
  conv => rhs; rw [← List.take_append_drop n l]
  simp only [mined, expand, List.flatMap_append, List.zipIdx_append]
  exact List.subset_append_left _ _
theorem forge_left {L M r s} (h : ¬ Forge (L ++ M) r s) : ¬ Forge L r s := fun ⟨a, k, m, x, y⟩ => h ⟨a, k, m, List.mem_append_left _ x, y⟩
theorem far_of {hist : Cfg → Hist} (e : histFile = hist) {I} (hI : Idle c (hist c) I) (K : HHost (hist c)) (h1 : testFar c I K) : Met c histFile ∧ Dormant c := by
  subst e
  obtain ⟨d, _, h1⟩ := (Option.any_eq_true _ _).mp h1
  simp only [isMet, meets_ok, decide_eq_true_eq] at h1
  obtain ⟨v, hv, r, hr, a1, a2, a3, a4, ⟨t, ht, a5⟩, a6, ⟨x, hx, a7, a8⟩, ⟨_, b1, b0⟩, b2, _, b3, b4, b5⟩ := h1
  obtain ⟨w1, w2⟩ := like_world hI d.l d.D d.N r ((run_bind _ _).trans (by rw [hv]; exact hr))
  obtain ⟨v1, v2⟩ := like_fast hI d.l v hv
  replace w2 := w2.trans (log_bind _ _)
  rw [hv] at w2
  obtain ⟨n1, n2, n3⟩ := clean_ok a1
  exact ⟨⟨E, all, _, d.D, d.N, r, v, _, d.o, w1, fun s hs _ _ _ _ _ => a2 hs, w2 ▸ n1, w2 ▸ n2, w2 ▸ n3, a3, a4, ⟨t, mined_take _ _ ht, a5⟩,
    ⟨x, hx, two, a7, rfl, a6, a8⟩, v1, b1, v2 ▸ (tidy_ok b0).1, b2⟩, E, _, v, _, d.n, v1, b3, b4, v2 ▸ (tidy_ok b5).1⟩
theorem near_of {hist : Cfg → Hist} (e : histFile = hist) {I} (K : HHost (hist c)) (h1 : testNear c I K) :
    Cashed c ∧ Replayed c ∧ Rekeyed c ∧ Sweepable c ∧ Merged c := by
  subst e
  obtain ⟨d, _, h1⟩ := (Option.any_eq_true _ _).mp h1
  simp only [Bool.and_eq_true, isCashed, isReplayed, isRekeyed, isSweepable, isMerged, meets_ok, go_eq, decide_eq_true_eq] at h1
  obtain ⟨⟨⟨⟨⟨r, hr, s, hs, a1, a2, a3, b, hb, a4, a5, a6⟩, ⟨v, hv, g, hg, s', hs', b1, b2, b3⟩⟩, ⟨ow, ho, g', hg', r', hr', c1, c2, c3⟩⟩,
    ⟨v', hv', _, hw, d1, d2, d3, d4⟩⟩, u, hu, _, e1, _, e2, e3, e4, e5, e6, e7, e8⟩ := h1
  obtain ⟨n1, n2, n3⟩ := clean_ok a1
  obtain ⟨m1, m2, m3⟩ := clean_ok c2
  exact ⟨⟨E, all, _, _, _, r, _, s.1, s.2, hr, fun s hs _ _ _ _ _ => a2 hs, hs, n1, n2, n3, a3, b, hb, a4, _, a5, a6⟩,
    ⟨E, all, _, _, v, g, _, s', hv, hg, b1, hs', (tidy_ok b2).1, (tidy_ok b2).2, b3⟩,
    ⟨E, _, _, _, _, _, r', ow, g', _, ho, hg', hr', c1, m1, m2, m3, c3⟩,
    ⟨E, _, v', _, _, _, _, _, 55, 2, 3, 9, fun _ => [], hv', fun _ => rfl, ⟨by decide, by decide, d1, d2, by decide⟩, hw, (tidy_ok d3).1, signs_ok d4⟩,
    E, _, u, _, _, _, _, _, _, hu, e1, e3, e4, e5, (tidy_ok e6).1, e2, e7, (tidy_ok e8).1⟩
open PrunedValidator in
theorem reach_on : ∀ (l : List Str) {bs k n m}, k ≤ 2 → Reach c all 2 E bs k n → (connect c n l).run E = some m → Reach c all 2 E (bs ++ l) (min (k + l.length) 2) m
  | [], _, k, _, _, hk, h, e => by cases e; simpa [Nat.min_eq_left hk] using h
  | s :: l, bs, k, n, m, _, h, e => by
    obtain ⟨u, e1, e2⟩ := Option.bind_eq_some_iff.mp ((run_bind _ _).symm.trans e)
    obtain ⟨y, e3, e4⟩ := Option.bind_eq_some_iff.mp ((run_bind _ _).symm.trans e1)
    cases e4
    have := reach_on l (Nat.min_le_right ..) (.on h e3) e2
    rwa [List.append_assoc, show min (min (k + 1) 2 + l.length) 2 = min (k + (s :: l).length) 2 by simp only [List.length_cons]; omega] at this
theorem stood_of {hist : Cfg → Hist} (e : histFile = hist) {I far m} (K : HHost (hist c)) (h1 : testStood c I K far m) : Stood c m := by
  subst e
  obtain ⟨d, _, h1⟩ := (Option.any_eq_true _ _).mp h1
  simp only [isStood, meets_ok, decide_eq_true_eq] at h1
  obtain ⟨n0, h0, n, hn, q, hq, v, hv, _, _, _, hz, r, hr, a1, a2, a3, a4, a5, a6⟩ := h1
  have R := reach_on _ (by decide) (.start h0) hn
  rw [show min _ 2 = 1 + 1 by simp only [List.length_append]; omega] at R
  have R := PrunedValidator.Reach.off R
  rw [List.nil_append, List.dropLast_concat] at R
  obtain ⟨n1, n2, n3⟩ := clean_ok a3
  exact ⟨E, all, 2, _, 1, _, _, _, q, iss, r, R, hq, fun u hu => by cases hv.symm.trans hu; exact a1, by rw [hz]; rfl, (tidy_ok a2).1, (tidy_ok a2).2, n1, n2,
    by decide, a4, a5, hr, n3, a6⟩
theorem asked : Asked := ⟨E, seed 1, ⟨(seed 1).acct, [item .spend ⟨0, 9, 0, 1⟩ 0 (some 0) 1, item .out ⟨7, 50, 0, 2⟩ 0 none 2, item .fee ⟨0, 9, 0, 3⟩ 9 (some 1) 3], [4]⟩,
  ⟨[⟨4, 50, 1, [1]⟩], [], [], 0, true, 0, [], 0, []⟩, fun r => by cases r <;> decide, by decide, ⟨2, by decide +kernel⟩,
  [⟨false, ⟨8, 5, 0, 5⟩, 5, 5⟩], [⟨false, 6, 6, 6, 0, 0, 0⟩], by simp, by simp, by decide +kernel⟩
kclone PrunedValidator.Nd.on
theorem _root_.PrimeDesign.PrunedValidator.Nd.on.k.eq : PrunedValidator.Nd.on = PrunedValidator.Nd.on.k := by
  delta PrunedValidator.Nd.on PrunedValidator.Nd.on.k PrunedValidator.Nd.view PrunedValidator.Nd.view.k PrunedValidator.hist PrunedValidator.hist.k
  rw [block.k.eq, PrunedValidator.tick.k.eq, histFile.k.eq]
kclone testFar
kclone testNear
kclone testStood
theorem idle_file : Idle c (histFile.k c) idleFile := by
  refine ⟨fun _ _ => rfl, fun s n t e => ?_⟩
  show FileHist.tick.k c _ _ _ = _
  simp [← FileHist.tick.k.eq, FileHist.tick, e, idleFile, List.replicate_succ]
  rfl
end PrimeDesign.KernelDemo
