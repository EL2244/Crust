import DecodingHard.Hardness

/-!
# The converses

If NP = RP, then every code can be decoded efficiently up to half its minimum distance. So the hypotheses of the
theorems are not contradictory in themselves: only the hardness of NP stands in the way of a decoder.
-/

noncomputable section

namespace DecodingHard

open Complexity PromiseProblem

/-- With or without a promise, the question whether there is a nearby codeword is in NP. -/
theorem exists_reducesTo_NP (promised : ℕ → ℝ) : ∃ L ∈ NP, (DecodingWithDistance promised).ReducesTo (ofSet L) :=
  let ⟨L, hL, f, hf, spec⟩ := PIn.exists_bounded (C := P)
    (q := fun (x : Instance × ℕ) (c : Word x.1.N) => c ∈ x.1.code ∧ hammingDist x.1.y c ≤ x.2) pdec_near.pIn
    (by polytime) (by polytime)
  ⟨L, hL, f, hf.polyTime, fun x h => (spec x).1 h.2, fun x h => mt (spec x).2 h.2⟩

/-- Search for a codeword within each radius, and return the result for the least radius at which the search succeeds. -/
theorem correctable_of_NP_subset_BPP (easy : NP ⊆ BPP) : Correctable fun I errors => I.code.DistanceAtLeast (2 * errors + 1) := by
  classical
  obtain ⟨find, c, hfind, finds⟩ := exists_finder (n := fun x : Instance × ℕ => x.1.N)
    (ok := fun x c => c ∈ x.1.code ∧ hammingDist x.1.y c ≤ x.2) easy (by polytime) pdec_near
  have coins : PTime (ext enc fun I : Instance => Fin (I.N + 1)) fun x => poly c (codeLength (x.1, x.2.val)) := by polytime
  obtain ⟨b, hb, le⟩ := coins.pbound.exists_forall_le (by polytime)
  obtain ⟨t, enough⟩ := hb.le_poly_size
  let found (x : Instance × List Bool) (w : ℕ) : Word x.1.N := find ((x.1, w), x.2)
  let works (x : Instance × List Bool) (w : ℕ) := found x w ∈ x.1.code ∧ hammingDist x.1.y (found x w) ≤ w
  have query : PTime (ext enc fun _ : Instance × List Bool => ℕ) fun p => ((p.1.1, p.2), p.1.2) := by polytime
  have hfound : PTime (ext enc fun _ => ℕ) fun p => found p.1 p.2 := hfind.ptime.pull _ query
  have hworks : PDec (ext enc fun _ => ℕ) fun p => works p.1 p.2 :=
    pdec_near.pull (fun p : Σ _ : Instance × List Bool, ℕ => ⟨(p.1.1, p.2), found p.1 p.2⟩) (PTree.node query.fst hfound)
  have stops (x) : ∃ w, works x w ∨ x.1.N < w := ⟨_, .inr (Nat.lt_succ_self _)⟩
  have radius : PTime enc fun x => Nat.find (stops x) := .find stops (hworks.or (by polytime))
    (PBound.of_le (n := fun x => x.1.N + 1) (by polytime) fun x => Nat.find_min' _ (.inr (Nat.lt_succ_self _)))
  refine ⟨fun x => found x (Nat.find (stops x)), t, (PTime.subst (f := found) hfound radius).polyTime, fun I sent hc far => ?_⟩
  have short : hammingDist I.y sent ≤ I.N := hammingDist_le_card_fintype.trans_eq (Fintype.card_fin _)
  refine (finds (I, hammingDist I.y sent) ⟨sent, hc, le_rfl⟩ _ ((le ⟨I, _, Nat.lt_succ_of_le short⟩).trans (enough I))).trans
    (coinProb_mono fun r _ success => ?_)
  have least : Nat.find (stops (I, r)) ≤ hammingDist I.y sent := Nat.find_min' _ (.inl success)
  obtain ⟨member, near⟩ := (Nat.find_spec (stops (I, r))).resolve_right (least.trans short).not_gt
  exact eq_of_near far ⟨member, near.trans least⟩ ⟨hc, le_rfl⟩

theorem Correctable.mono {allowed allowed' : Instance → ℕ → Prop} (h : Correctable allowed)
    (le : ∀ I errors, allowed' I errors → allowed I errors) : Correctable allowed' :=
  let ⟨decode, t, fast, corrects⟩ := h
  ⟨decode, t, fast, fun I c hc few => corrects I c hc (le _ _ few)⟩

theorem converses : Converses := by
  have easy (h : NP = RP) : NP ⊆ BPP := h ▸ RP_subset_BPP
  refine ⟨fun α h => ?_, fun α h => ?_, fun α hα half h => ?_, fun α h => ?_, fun R δ η few h => ?_⟩
  · obtain ⟨L, hL, reduces⟩ := exists_reducesTo_NP fun w => w / α
    exact reduces.inBPP (easy h hL)
  · obtain ⟨L, hL, reduces⟩ := exists_reducesTo_NP fun w => w / α
    exact hasSmallCircuits_iff.2 (reduces.separatedIn (separatedIn_ofSet.2 (.of_mem (PPoly_eq_withAdvice ▸ h hL) .self)))
  · exact (correctable_of_NP_subset_BPP (easy h)).mono fun _ _ => below_half_distance hα half
  · obtain ⟨find, c, hfind, finds⟩ := exists_finder (n := fun x : Instance × ℕ => x.1.N)
      (ok := fun x c => c ∈ x.1.code ∧ hammingDist x.1.y c ≤ x.2) (easy h) (by polytime) pdec_near
    exact ⟨find, c, hfind, fun x yes => finds x yes.2 _ le_rfl⟩
  · refine (correctable_of_NP_subset_BPP (easy h)).mono fun I errors ⟨_, far, le⟩ c hc nonzero => ?_
    obtain ⟨i, -⟩ := Function.ne_iff.1 nonzero
    have : (2 * errors : ℝ) < hammingNorm c := by
      linarith [far c hc nonzero, mul_lt_mul_of_pos_right few (Nat.cast_pos.2 i.pos)]
    exact_mod_cast (show 2 * errors < hammingNorm c by exact_mod_cast this)

end DecodingHard
