import Proofs.WorldRunContext
import Proofs.DeviceOpenings
/-! A body opens one way. -/
namespace PrimeDesign
theorem real_ok : Cfg.real.Ok ∧ Cfg.toy.Ok := by unfold Cfg.Ok; decide
/-- On an accepted chain every stamp has passed acc, so Extracted says just that each of them has a derivation in D. -/
theorem ext_iff {c Hi E acc bs D N r} (h : (world c Hi acc bs D N).run E = some r) : Extracted r acc bs ↔ ∀ s ∈ r.owed, s ∈ r.got :=
  ⟨(world_mined (ok_self h)).2, fun k s hs _ _ _ _ _ => k s hs⟩
theorem lines_same {E C} (G : Good E C) {t : W} : ∀ {l m : List Line} {ws : List W},
    All2 (fun y w => Ok E C (Act.rk y.toAct) w) l ws → All2 (fun y w => Ok E C (Act.rk y.toAct) w) m ws →
    (∀ y ∈ l, y.spend = false → y.o.psi = t) → (∀ y ∈ m, y.spend = false → y.o.psi = t) →
    l.map (fun y => (y.spend, y.o, y.au)) = m.map fun y => (y.spend, y.o, y.au)
  | _, _, _, .nil, .nil, _, _ => rfl
  | _, _, _, .cons (a := y) a as, .cons (a := z) b bs, p, q => by
    obtain ⟨h1, h2, h3, _⟩ := AuthorityProofs.act_inj G a b
    have : y.o = z.o := by
      cases hs : z.spend <;> rw [hs] at h1 h2
      · rw [h2, p y List.mem_cons_self h1, ← q z List.mem_cons_self hs]; rfl
      · exact h2
    simp only [List.map_cons, lines_same G as bs (fun _ h => p _ (List.mem_cons_of_mem _ h)) fun _ h => q _ (List.mem_cons_of_mem _ h), h1, this, h3]
theorem one_ok : One := fun c E L g g' e a b => Classical.or_iff_not_imp_left.mpr fun h1 => Classical.or_iff_not_imp_left.mpr fun h2 => by
  have G := good_of h1 h2
  have x := page_f (C := (· ∈ L)) ⟨a.1, fun _ h => a.2 h⟩
  have y := page_f (C := (· ∈ L)) ⟨b.1, fun _ h => b.2 h⟩
  have k := (AuthorityProofs.fcw_inj G x.fee.2 y.fee.2 x.fcw (e ▸ y.fcw))
  have t : g.t = g'.t := x.t.1.fn (e ▸ y.t.1)
  have j : g.chg = g'.chg := AuthorityProofs.note_inj G (by have := x.chg'.1; have := x.fee.2; omega) (by have := y.chg'.1; have := y.fee.2; omega) x.chg (e ▸ y.chg)
  exact ⟨lines_same G x.rks (e ▸ y.rks) (fun u hu hs => x.t.2 (u.o, c.ep g.ht) (mem_made.mpr ⟨rfl, .inr ⟨u, hu, hs, rfl⟩⟩))
    fun u hu hs => t ▸ y.t.2 (u.o, c.ep g'.ht) (mem_made.mpr ⟨rfl, .inr ⟨u, hu, hs, rfl⟩⟩), by rw [k.1, ← x.chg'.2, j, y.chg'.2]; rfl, j, k.2.2.2⟩
end PrimeDesign
