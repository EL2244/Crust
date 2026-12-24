import TowerProofs.MaskedRun
namespace TowerProofs.ReferenceVerifier.Mk
open Fmt
variable (k : Mk)
theorem bc {α β} {m m' : G α} {f f' : α → G β} (a : m = m') (b : ∀ x, f x = f' x) : m >>= f = m' >>= f' := by rw [a, funext b]
attribute [local irreducible] Mk.rounds Mk.plain Mk.rv Mk.az Mk.res Mk.ipm Mk.rpd Fmt.ch eqt eql pw tabT Mk.dt List.foldlM List.mapM pins levels Fmt.rounds coins ip dot ck prod in
theorem run_eq (c : k.cs = true) (s) : k.run s = k.run2 (k.f.lv.headD ⟨0, 0, 0, 0, 0, 0, 0⟩) s >>= fun z => pure z.1 := by
  simp (config := { maxSteps := 3000000 }) only [run, run2, secA, secK, secT, secB, secF, secQ, tl2, c, if_true, gm_bind, gm_liftM, gm_pure, G.assoc, G.pure_bind, cjM, qsT, List.zipIdx_map, List.map_map]
  repeat (refine bc ?_ fun _ => ?_; first | with_reducible rfl | rfl)
  rfl
end TowerProofs.ReferenceVerifier.Mk
