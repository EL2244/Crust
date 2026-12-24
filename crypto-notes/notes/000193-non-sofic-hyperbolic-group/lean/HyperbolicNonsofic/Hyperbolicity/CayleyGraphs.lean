import HyperbolicNonsofic.Hyperbolicity.Geodesics
import Shared.Algebra.Graphs.Walks

/-! # Cayley graphs, and groups that act on graphs -/

namespace HyperbolicNonsofic

open SimpleGraph

variable {V Γ : Type} [Group Γ] {G : SimpleGraph V} {S : Set Γ} {g h : Γ}

/-- An action that preserves edges preserves distances. -/
theorem graph_dist_smul [MulAction Γ V] (hG : G.Connected) (adj : ∀ (g : Γ) u v, G.Adj u v → G.Adj (g • u) (g • v))
    (g : Γ) (u v : V) : G.dist (g • u) (g • v) = G.dist u v := by
  have le (g : Γ) (u v) : G.dist (g • u) (g • v) ≤ G.dist u v := by
    simpa using graph_dist_map_le hG hG (fun u v h => graph_dist_le_one_of_adj (adj g u v h)) u v
  exact (le g u v).antisymm (by simpa using le g⁻¹ (g • u) (g • v))

/-- If every vertex has finitely many neighbours, then balls are finite. -/
theorem graph_ball_finite (hG : G.Connected) (locallyFinite : ∀ v, (G.neighborSet v).Finite) (o : V) (r : ℕ) :
    {v | G.dist o v ≤ r}.Finite := by
  induction r with
  | zero => exact (Set.finite_singleton o).subset fun v h => (hG.dist_eq_zero_iff.1 (Nat.le_zero.1 h)).symm
  | succ r ih =>
    refine (ih.biUnion fun v _ => (locallyFinite v).insert v).subset fun w (hw : G.dist o w ≤ r + 1) => ?_
    obtain ⟨c, hc⟩ := exists_isGraphGeodesic hG o w
    have last : G.dist (c r) w ≤ 1 := by rw [hc.dist_finish]; omega
    exact Set.mem_biUnion (x := c r) ((hc.dist_start r).trans_le (min_le_left ..))
      (((graph_dist_le_one_iff hG).1 last).imp_left Eq.symm)

theorem mulCayley_eq_or_adj (mem : g⁻¹ * h ∈ S) : g = h ∨ (mulCayley S).Adj g h :=
  (em _).imp_right fun ne => (mulCayley_adj ..).2 ⟨ne, .inl mem⟩

theorem mulCayley_reachable (mem : g⁻¹ * h ∈ S) : (mulCayley S).Reachable g h :=
  (mulCayley_eq_or_adj mem).elim (· ▸ .rfl) Adj.reachable

theorem mulCayley_dist_le_one (mem : g⁻¹ * h ∈ S) : (mulCayley S).dist g h ≤ 1 :=
  (mulCayley_eq_or_adj mem).elim (fun e => by simp [e]) graph_dist_le_one_of_adj

theorem mulCayley_connected_iff : (mulCayley S).Connected ↔ Subgroup.closure S = ⊤ := by
  rw [Subgroup.eq_top_iff']
  constructor
  · refine fun connected g => (connected.1 1 g).imp (P := (· ∈ Subgroup.closure S)) ?_ (one_mem _)
    rintro a b ⟨-, ⟨s, mem, rfl⟩ | ⟨s, mem, rfl⟩⟩ ha
    · exact mul_mem ha (Subgroup.subset_closure mem)
    · simpa using mul_mem ha (inv_mem (Subgroup.subset_closure mem))
  · intro generates
    have reach (s) : ∀ g, (mulCayley S).Reachable g (g * s) := by
      induction generates s using Subgroup.closure_induction with
      | mem s hs => exact fun g => mulCayley_reachable (by simpa using hs)
      | one => simp
      | mul s t _ _ hs ht => exact fun g => mul_assoc g s t ▸ (hs g).trans (ht _)
      | inv s _ hs => exact fun g => by simpa using (hs (g * s⁻¹)).symm
    exact ⟨fun g h => by simpa using reach (g⁻¹ * h) g⟩

theorem mulCayley_locallyFinite (finite : S.Finite) (g : Γ) : ((mulCayley S).neighborSet g).Finite := by
  refine ((finite.image (g * ·)).union (finite.image (g * ·⁻¹))).subset ?_
  rintro h ⟨-, ⟨s, mem, rfl⟩ | ⟨s, mem, rfl⟩⟩
  exacts [.inl ⟨s, mem, rfl⟩, .inr ⟨s, mem, by simp⟩]

/-- If each generator moves `o` by at most `k`, then the orbit map stretches the edges of the Cayley graph by at most
`k`. -/
theorem graph_dist_orbit_le [MulAction Γ V] (hG : G.Connected) (adj : ∀ (g : Γ) u v, G.Adj u v → G.Adj (g • u) (g • v))
    {o : V} {k : ℕ} (hk : ∀ s ∈ S, G.dist o (s • o) ≤ k) (g h : Γ) (edge : (mulCayley S).Adj g h) :
    G.dist (g • o) (h • o) ≤ k := by
  have {g h : Γ} (mem : g⁻¹ * h ∈ S) : G.dist (g • o) (h • o) ≤ k := by
    simpa [← graph_dist_smul hG adj g o, smul_smul] using hk _ mem
  exact ((mulCayley_adj ..).1 edge).2.elim this fun mem => G.dist_comm ▸ this mem

end HyperbolicNonsofic
