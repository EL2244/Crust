import Proofs.Coins
/-! Undo of coins. -/
namespace PrimeDesign.CoinSets
theorem undo : Undo := fun E iss s b u h0 => by
  have h1 : Ok E (fun _ => True) (take iss (s, []) b) u := ⟨h0, fun _ _ => trivial⟩
  simp only [take, ok_bind, ok_need, ok_pure] at h1
  obtain ⟨z, hz, ins, hi, ns, hn, _, ⟨a1, a2⟩, rfl⟩ := h1
  refine ⟨fun s' e p => ⟨_, (ok_bind.mpr ⟨z, hz, ok_bind.mpr ⟨ins, hi, ok_bind.mpr ⟨ns, hn, ok_bind.mpr ⟨(), ok_need.mpr ⟨fun _ m => p.symm.subset (a1 m), a2⟩,
    ok_pure.mpr rfl⟩⟩⟩⟩ : Ok E (fun _ => True) (take iss (s', e) b) _).1, (p.filter _).append_right _, rfl⟩, fun nd => ?_⟩
  cases (ok_h.mp hz).2
  simp only [owner, ok_mapM, ok_bind, ok_need, ok_h, ok_pure] at hi
  have e := All2.map_eq.mp (hi.imp (S := fun i k => (i.id, E.H (.ow, [num i.alg, E.H (.kd, pack i.key)]), i.amt) = id k)
    fun _ _ ⟨_, ⟨_, _, _, p, q⟩, r⟩ => by rw [p.2, q.2]; exact r)
  rw [List.map_id] at e
  have n1 : ins.Nodup := AuthorityProofs.nodup_of_map (·.1) (by rw [← e, List.map_map]; exact a2.1.sublist (List.filter_sublist.map _))
  rw [List.nil_append, List.map_append, List.nodup_append] at nd
  rw [e, List.nil_append, List.filter_append, List.filter_eq_self (l := s.filter _).mpr fun k m => by
    exact decide_eq_true fun q => nd.2.2 _ (List.mem_map_of_mem (List.mem_filter.mp m).1) _ q rfl,
    List.filter_eq_nil_iff (l := ns.flatten).mpr fun k m q => by exact of_decide_eq_true q (List.mem_map_of_mem m), List.append_nil]
  have n2 := AuthorityProofs.nodup_of_map _ nd.1
  refine (List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨n2.sublist List.filter_sublist, n1, fun a ha _ hb q => by
    exact of_decide_eq_true (List.mem_filter.mp ha).2 (q ▸ hb)⟩) n2).mpr fun k => ⟨fun m => (List.mem_append.mp m).elim (fun m => (List.mem_filter.mp m).1) (a1 ·), fun m =>
    List.mem_append.mpr ((Classical.em (k ∈ ins)).symm.imp_left fun n => List.mem_filter.mpr ⟨m, decide_eq_true n⟩)⟩
end PrimeDesign.CoinSets
#print axioms PrimeDesign.CoinSets.undo
