import Vrf.Ring.Quantum.MainTrees
import Vrf.Ring.Witness.AnyKeyToy
/-! # A control and pins for two lists with one root -/
noncomputable section
namespace Vrf.Ring.Masks.Witness
open Common Classical Vrf.Ideal Vrf.Vole Vrf.Qrom Vrf.Ring.Witness
/-- With no side world the game is the classical one. -/
theorem twins_closed {W : Ideal.World} {V : Type} (T : Members W V) (ring) (r : List V × List (List V)) :
    T.twinsBy ring Env.closed (pure r) = T.twins ring (pure r) := by
  rw [twins_mean, Members.twinsBy, chanceBy, ← mean_ind_true, mean_bind]
  exact congrArg _ (congrArg _ (funext fun ω => (congrArg (mean · ind) (Env.law_pure ..)).trans ((mean_pure ..).trans (mean_pure r fun r => ind (∃ l ∈ r.2, l ≠ r.1 ∧
    ∃ g ∈ ring r.1, ∃ g' ∈ ring l, (T.root g).val ω = (T.root g').val ω)).symm)))
end Vrf.Ring.Masks.Witness
namespace Vrf.Ring.QMasked.Witness
open Common Classical Function Vrf.Ideal Vrf.Vole Vrf.Qrom Vrf.Nizk Scheme QHonest Fintype
/-- **Control:** where two lists name one ring a lister wins with no call, and a list is no twin of itself. -/
theorem twins_pin (f) : let S := Ring.Witness.toy f False False
    let L : S.Listed := ⟨fun l => some l.dedup, fun _ _ e _ => by cases e; exact List.mem_dedup, fun _ _ => .pure (),
      fun _ _ _ _ e m => by cases e; exact .inr (List.mem_dedup.2 m)⟩
    L.twinsBy .closed (pure ([true], [[true, true]])) = 1 ∧ L.twinsBy .closed (pure ([true], [[true], [false]])) = 0 := by
  intro S L
  constructor <;> rw [Listed.twinsBy, chanceBy, ← mean_ind_true, mean_bind]
  · rw [mean_congr _ (g' := fun _ => 1) fun ω _ => ?_, mean_const]; · rfl
    erw [Env.law_pure, mean_pure]; exact ind_pos ⟨_, List.mem_cons_self, by decide, _, rfl, _, rfl, by show List.dedup _ = List.dedup _; decide⟩
  · rw [mean_congr _ (g' := fun _ => 0) fun ω _ => ?_, mean_const]; · rfl
    erw [Env.law_pure, mean_pure]
    refine ind_neg fun ⟨l, m, ne, _, a, _, b, e⟩ => ?_
    cases a; cases b
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    exacts [ne rfl, absurd (show List.dedup [true] = List.dedup [false] from e) (by decide)]
variable {W : Ideal.World} {X M V : Type}
/-- The lister names the claim's list and those of the requests to prove, from a world with uniform values whose tests fail. -/
theorem lister_pins {K Y : Type} [Fintype K] [Nonempty K] [Fintype X] [Fintype V] [Nonempty V] {S : Scheme W K X M V} (L : S.Listed) (T : S.Told)
    {U} (B : L.Player Y U (Fin U × X × (L.vrf Y).Claim)) (c : Fin U × X × (L.vrf Y).Claim) (pk i l x m) :
    L.twinQ T B = (sample (unif _) >>= fun f => telling f (fun _ => false) (L.plays (T.telling U Y) (L.lists B))) ∧
    L.lists (fun _ => pure c) pk = pure (c.2.2.1, []) ∧
    L.lists (fun _ => .ask (.inr (.act (.prove i l x m ()))) fun _ => .ret c) pk = .ask (.inr (.act (.prove i l x m ()))) fun _ => .ret (c.2.2.1, [l]) :=
  ⟨rfl, rfl, rfl⟩
end Vrf.Ring.QMasked.Witness
