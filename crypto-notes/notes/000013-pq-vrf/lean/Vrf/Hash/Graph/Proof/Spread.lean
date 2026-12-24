import Vrf.Hash.Graph.Proof.Owners
import Vrf.Hash.Graph.Proof.Serves
import Vrf.Hash.Graph.Statement.Spread
/-! # An order on several keys -/
noncomputable section
namespace Vrf.Hash.Graph
open Classical Common Vrf.Core Finset

theorem pos_injective {h L} : Function.Injective (pos (h := h) (L := L)) := fun a b e => by
  simp only [pos, Prod.mk.injEq, Fin.cast_inj] at e; exact Prod.ext e.1 e.2
theorem spread_of (hs : Serves) : Spread := fun X Msg ι _ may _ W n e s hW hn => by
  obtain ⟨f₀, inj, lay⟩ := everyOrder ι may W (n * (1 * 2 ^ s.h)) s.L hW s.hL.1 (by rwa [one_mul])
  let f (a : ι) : Fin n × Fin (1 * 2 ^ s.h) × Fin s.L :=
    ((finProdFinEquiv.symm (f₀ a).1).1, (finProdFinEquiv.symm (f₀ a).1).2, (f₀ a).2)
  have same {a b} (h1 : (f a).1 = (f b).1) (h2 : (f a).2.1 = (f b).2.1) : (f₀ a).1 = (f₀ b).1 :=
    finProdFinEquiv.symm.injective (Prod.ext h1 h2)
  have finj : Function.Injective f := fun a b q => inj (Prod.ext (same (by rw [q]) (by rw [q])) (congrArg (·.2.2) q))
  have pinj {a b} (q : ((f a).1, pos (f a).2) = ((f b).1, pos (f b).2)) : a = b :=
    finj (Prod.ext (Prod.mk.inj q).1 (pos_injective (Prod.mk.inj q).2))
  have t := (forests _ _ 1 s.h s.L).1 e
  obtain ⟨v, z⟩ := laidOut.1 _ _ _ _ _ _ _ f _ _ _ (copies_valid (n := n) t.1) (copies_sized t.2.1)
  refine ⟨f, finj, v, by simpa using z, fun m => ?_, fun a => ?_⟩
  · obtain ⟨O, c, o⟩ := (owners.2 X Msg n m).1 e s
    refine ⟨{ act := fun a => O.act (f a), entry := fun a => O.entry (f a), readKey := O.readKey, read := fun a => O.read (f a),
              out := fun a => O.out (f a), cost := O.cost, holds := fun g u h => O.holds g u (h.map f), calls := fun _ => O.calls _, start := O.start,
              step := fun g u h k σ a => O.step g u (h.map f) k σ (f a), output := fun g u h k σ a => O.output g u _ k σ (f a),
              closed := fun l i _ h => ?_ }, c, fun a => o _⟩
    rintro (⟨u, m⟩ | ⟨u, x, m, q⟩) <;> obtain ⟨j, hj, e⟩ := List.mem_map.1 m <;> simp only [(o _).1] at e
    · cases e
    · cases e; exact h j hj (q i j (by rw [(o _).2]) rfl)
  · have mono (B) := chance_mono (spread e s n may fun a => ((f a).1, pos (f a).2))
      ((ChainTree.scheme e s).system (ChainTree.users e s n)).opens (fun _ y o => by
        rcases o with ⟨l', s, -⟩ | ⟨x, u, m, o⟩
        · exact .inl ⟨_, s.subset (List.mem_cons_self ..)⟩
        refine .inr ⟨_, x, m, fun a b ha hb => ?_⟩
        obtain ⟨a1, a2⟩ := Prod.mk.inj ha
        obtain ⟨b1, b2⟩ := Prod.mk.inj hb
        have c : (pos (f a).2).1 = (pos (f b).2).1 ∧ (pos (f a).2).2 ≤ (pos (f b).2).2 := by
          rw [a2, b2]; exact o.elim (fun q => q ▸ ⟨rfl, le_rfl⟩) id
        exact lay a b ⟨same (a1.trans b1.symm) (Fin.ext (by simpa [pos] using congrArg Fin.val c.1)), c.2⟩) (rom X) a B rfl rfl
    have r : laid e s n chained id = ChainTree.users e s n := by
      unfold laid ChainTree.users; congr 1; funext x y; simp [chained]
    have u := (hs X Msg n).1 s.Pos e s chained id ⟨Function.injective_id, fun _ _ => id⟩
    rw [r] at u
    exact ⟨fun B c hB => (mono B).trans ((u a).1 B c hB), fun B q d c hB => (mono B.shadow).trans ((u a).2 B q d c hB)⟩
end Vrf.Hash.Graph
