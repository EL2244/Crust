import Ledger.CreditedNodeRules
import Ledger.ProveEvidence
/-! Liveness for injective H. The version built from a due plan passes the validator, alone in a block or
at a later place, and a credited note within the age cap can be spent. -/
namespace PrunedLedger
variable {P : Params} {H : Hash Nat} {S : Scheme Nat} {K : Keys Nat} {r : Nat} {q : Req Nat} {z : Nat}
  {memo : List Nat} {ch : WChain} {ℓ fee : Nat}

theorem born_take {c : Chain} {x ℓ} (h : Leaf (c.take ℓ) x) :
    born (c.take ℓ) x < (c.take ℓ).length ∧ born (c.take ℓ) x = born c x := by
  have a : born (c.take ℓ) x < (c.take ℓ).length := List.findIdx_lt_length.2 (by simpa using h)
  refine ⟨a, ?_⟩
  unfold born at a ⊢
  rw [List.findIdx_take] at a ⊢; rw [List.length_take] at a; omega
theorem cell_ins (hP : P.Ok) {x} (hx : x ∈ (plan P H K q z id memo).cells) {N} (n : N ∈ x.ins) :
    ∃ y ∈ q.ins, K.full H y.1 y.2 = N := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  have hj := List.mem_range.1 hj
  exact List.mem_map.1 ((build_ins (z := z) (dec := id) (memo := memo) (sig := 0) (ch := []) (fee := 0) hP).mem_iff.1
    (mem_Yins.2 ⟨j, by rwa [build_c], by rw [build_v hj]; exact n⟩))
theorem due_wit (hP : P.Ok) (hH : Inj H) (W : Wd P H ch) (ok : q.Ok P H K)
    (d : Due P H K q (plan P H K q z id memo) ch.pub ℓ fee) :
    Ring P H (anchor P H (ch.pub.take ℓ)) (pform P H S K r q z memo ch.pub ℓ fee) := by
  obtain ⟨d1, -, d3, d4, d5, -, d7⟩ := d
  have len : (ch.pub.take ℓ).length = ℓ := List.length_take_of_le d1
  refine ⟨build_N1 hP ok, (build_iff hP (W.1.1.take ℓ) ok).2 ⟨by rwa [len], d4, fun x hx => ⟨fun N n => ?_, ?_⟩⟩⟩
  · obtain ⟨y, hy, rfl⟩ := cell_ins hP hx n
    refine ⟨(born_take (d5 y hy).2).1, fun f _ m => ?_⟩
    rcases List.mem_cons.1 m with m | m
    · exact hH.ne m
    · obtain ⟨u, hu, m⟩ := F_shows m
      obtain ⟨v, hv, rfl⟩ := of_mem_pub (mem_forms_take.1 hu).1
      have c := (W.credited_iff hP hH).1 (d5 y hy).1
      exact c.2 (mem_spent.2 ⟨v, hv, W.shown_nf hP hH c.1 hv m⟩)
  · rw [len, List.map_congr_left (g := fun N => ep P ℓ - born ch.pub (N.cm H) / P.E)]
    · exact d7 x hx
    · intro N n; obtain ⟨y, hy, rfl⟩ := cell_ins hP hx n; rw [(born_take (d5 y hy).2).2]
theorem spend_lands (hP : P.Ok) (hH : Inj H) (hS : S.Correct) (hr : K.avk = S.pub r) (q z memo ch ℓ fee ch' b) :
    SpendLands P H S K r q z memo ch ℓ fee ch' b := by
  intro W _ ok d W' t lt c u
  have R := due_wit (S := S) (r := r) hP hH W ok d
  have len : (ch.pub.take ℓ).length = ℓ := List.length_take_of_le d.1
  have hl : ℓ ≤ ch'.length := by have := congrArg List.length t; rw [len] at this; simp at this; omega
  have e1 : (pform P H S K r q z memo ch.pub ℓ fee).ℓ = ℓ := len
  have e2 : (pform P H S K r q z memo ch.pub ℓ fee).e = ep P ℓ := congrArg (ep P) len
  have pm : (pform P H S K r q z memo ch.pub ℓ fee).ins.Perm _ := build_ins hP
  rw [← t] at R
  have n := W'.n34 hP hH hl R (pm.nodup_iff.2 ?_) (build_pads hP hH) (fun N m => ?_) u
  · refine ⟨R.1, ⟨by rw [e1]; simpa, ?_, by rw [e1, e2]⟩, n.1, n.2, by rw [e1]; exact R.2, build_S hS hr rfl⟩
    rw [e2, pub_len]
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by have := hP.L; omega)).2 lt)
  · apply List.Nodup.of_map (·.cm H)
    rw [List.map_map, List.map_congr_left (g := fun x => (x.2.tri H).cm H)]
    · exact ok.2.2.2.2.2.2.2.1
    · intro y hy; simp only [Function.comp, Full.cm, Full.tri, full_note ok hy]
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (pm.mem_iff.1 m); exact c y hy
theorem spend_alone (hP : P.Ok) (hH : Inj H) (hS : S.Correct) (hr : K.avk = S.pub r) (q z memo ch ℓ fee) :
    SpendAlone P H S K r q z memo ch ℓ fee := by
  intro W h ok d
  have W' := W.empty h
  have f : forms (ch ++ [[]]) = forms ch := by simp [forms_concat]
  have u : Unused (WChain.pub (ch ++ [[]])) q.id := by
    have := d.2.2.2.2.2.1; rwa [Unused, forms_pub, f, ← forms_pub]
  have p := spend_lands hP hH hS hr q z memo ch ℓ fee ch [] W h ok d W' rfl (by simpa using d.2.1) (fun x hx => by
    have := (W.credited_iff hP hH).1 (d.2.2.2.2.1 x hx).1
    rwa [W'.credited_iff hP hH, made, spent, f]) u
  refine ⟨if_pos ⟨d.1, fun x hx => ⟨ok.2.2.2.2.2.2.2.2.1 x hx, (d.2.2.2.2.1 x hx).1⟩,
    (due_wit hP hH W ok d).2⟩, p, W'.snoc p ?_ u⟩
  have := p.1.2.1; have := p.1.2.2.1; have := hP.ν
  simp [leaves]; omega
theorem Ring.makes_le (hP : P.Ok) {an Y t} (R : Ring P H an Y) (m : t ∈ Y.makes H) : t.v ≤ P.M := by
  rcases List.mem_append.1 m with m | m
  · obtain ⟨j, hj, m⟩ := mem_Youts.1 m
    obtain ⟨_, _, _, m, _⟩ := Cell.mem_outs.1 m
    exact (R.2 j hj).2.2.2.2.1.1 _ m
  · rw [List.mem_singleton.1 m]; exact (Nat.sub_le ..).trans (R.last hP).2.2.1
theorem sweep_accepted (hP : P.Ok) (hH : Inj H) (hS : S.Correct) (hr : K.avk = S.pub r) (k N pk z ch) :
    SweepAccepted P H S K r k N pk z ch := by
  unfold SweepAccepted
  intro q W h a age
  obtain ⟨x, hx, m⟩ := mem_made.1 ((W.credited_iff hP hH).1 a.2).1
  have R := W.1.ring hx
  have v : N.v ≤ P.M := R.makes_le hP m
  have n : 1 ≤ P.nmax := R.1.1.trans R.1.2.1
  have ok : q.Ok P H K := by simp [Req.Ok, q, sweep, Req.n, v, n]; exact a.1
  have i : (pform P H S K r q z [] ch.pub ch.length 0).ins = [K.full H k N] :=
    List.perm_singleton.1 (build_ins hP)
  refine ⟨ok, spend_alone hP hH hS hr q z [] ch _ _ W h ok ⟨by simp, ?_, le_rfl, le_rfl, fun y hy => ?_, .inl rfl,
    fun c hc => ?_⟩, i⟩
  · have := heights hP ch.length; have := hP.L; rw [pub_len]; omega
  · obtain rfl := List.mem_singleton.1 hy
    exact ⟨a.2, by rw [List.take_of_length_le (by simp)]; exact a.2.1⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
    have s : (pcell P H K q z id j).ins.Sublist [K.full H k N] := by
      rw [← i, WForm.ins, pform, build_c]
      have := sub_flat (fun j => ((pform P H S K r q z [] ch.pub ch.length 0).v j).ins)
        (List.singleton_sublist.2 hj)
      simp only [pform, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        build_v (List.mem_range.1 hj)] at this
      exact this
    have e : (K.full H k N).cm H = (N.tri H).cm H := by
      rw [Full.cm, Full.tri, full_note ok (y := (k, N)) (by simp [q, sweep])]
    rcases List.sublist_singleton.1 s with s | s <;> rw [s] <;> simp
    rw [e]; omega
end PrunedLedger
