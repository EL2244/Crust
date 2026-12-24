import Proofs.GuardClauses
import Batteries.Data.List.Perm
/-! Shows, Words, Ids, Surplus. -/
namespace PrimeDesign.ShownClauses
open PlanSweep
theorem words : Words := ⟨fun E s wh G x seen far p h => by
  have h : Ok E (fun _ => True) _ _ := ⟨h, fun _ _ => trivial⟩
  simp only [press, ok_bind, ok_need, ok_pure] at h
  obtain ⟨_, _, ws, w7, fs, h7, gs, g7, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
  exact ⟨w7.1, by rw [List.map_snd_zip (Nat.le_of_eq (ok_mapM.mp h7).len.symm)]; exact h7.1, by rw [List.map_snd_zip (Nat.le_of_eq (ok_mapM.mp g7).len.symm)]; exact g7.1⟩,
  fun a safe l n e h => Nat.lt_of_le_of_lt ((List.subperm_of_subset (n.sublist List.filter_sublist) fun k m =>
    (h k (List.mem_filter.mp m).1).resolve_left (of_decide_eq_true (List.mem_filter.mp m).2)).length_le) e⟩
theorem ids : Ids := ⟨fun E iss safe s h => by
  have h := ok_true.mpr h
  simp only [coins, ok_bind, ok_pure, List.map_nil, List.zipIdx_nil, ok_foldlM_nil] at h
  obtain ⟨_, rfl, _, _, rfl⟩ := h
  rfl, fun E iss s b u h => by
  have h := ok_true.mpr h
  simp only [take, ok_bind, ok_need, ok_pure, ok_h, hs_all, ok_mapM] at h
  obtain ⟨z, _, ins, hi, ns, hn, _, _, rfl⟩ := h
  rw [List.flatMap_def]; show s.2 ++ ns.flatten = _; congr 2
  refine (List.map_id _).symm.trans (All2.map_eq.mp (hn.flip.imp fun n x ⟨t, ht, k⟩ => ?_))
  rw [ht.1]; exact (List.map_id _).symm.trans (All2.map_eq.mp (k.flip.imp fun _ _ ⟨_, p, q⟩ => by subst p; exact q.symm))⟩
theorem surplus : Surplus := fun E t => ⟨fun h => by
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp h
  have h := ok_true.mpr h
  simp only [Tx.ok, ok_bind, ok_need] at h
  obtain ⟨_, ⟨_, _, _, _, _, _, k, _⟩, _⟩ := h
  unfold Body.surplus amts; omega, by unfold Body.surplus amts; omega⟩
theorem shows : Shows := fun c Hi E acc bs D N => ⟨fun r h => by
  have h := ok_true.mpr h
  simp only [world, ok_bind, ok_pure] at h
  obtain ⟨v, hv, _, ho, _, hs, _, hp, _, hl, rfl⟩ := h
  refine ⟨v, hv.1, rfl, rfl, (run_ok ho.1).trans rfl, hs.1, hl.1, ⟨_, hp.1, List.subset_append_left ..⟩, fun p hp y hy ho => List.mem_append_right _
    (List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨hy, by simpa using ho⟩, rfl⟩⟩), ?_⟩
  unfold world stamps
  rw [log_ok hv.1, log_ok ho.1, log_ok ho.1, log_ok hs.1, log_ok hp.1, log_ok hl.1]
  exact congrArg _ (congr (congrArg _ (List.append_nil _).symm) (congrArg _ (congrArg _ (List.append_nil _)))), fun v hv hD h1 h2 h3 => by
  obtain ⟨_, hD⟩ := Option.isSome_iff_exists.mp hD
  obtain ⟨obs, ho, _⟩ := ok_bind.mp (ok_true.mpr hD)
  obtain ⟨_, a⟩ := Option.isSome_iff_exists.mp h1
  obtain ⟨_, b⟩ := Option.isSome_iff_exists.mp h2
  obtain ⟨_, d⟩ := Option.isSome_iff_exists.mp h3
  exact Option.isSome_iff_exists.mpr ⟨_, (ok_bind.mpr ⟨v, ok_true.mpr hv, ok_bind.mpr ⟨obs, ho, ok_bind.mpr ⟨_, ok_true.mpr a, ok_bind.mpr ⟨_, ok_true.mpr b,
    ok_bind.mpr ⟨_, ok_true.mpr d, ok_pure.mpr rfl⟩⟩⟩⟩⟩ : Ok E A (world c Hi acc bs D N) _).1⟩⟩
end PrimeDesign.ShownClauses
