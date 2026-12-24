import Hiding.Code.Owe
import NextBlock.Proofs.ListOrder
/-! The sites of a list follow from the kinds of its groups; V takes 2^21 at most. -/
set_option linter.deprecated false
namespace ByteValidator
open SealFront SealLevels
theorem SealFront.sites_unit {ι : Type} (zs : List (Prog × Array ι)) : sites (groups zs) = sites (groups (zs.map fun z => (z.1, Array.replicate z.2.size ()))) := by
  let ψ : Grp ι → Grp Unit := fun g => ⟨g.G, .replicate g.its.size (), g.c⟩
  have b : ∀ g, (ψ g).bat = g.bat := fun g => by simp [ψ, Grp.bat]
  have l : ∀ g c d, Grp.len {ψ g with c := c} = Grp.len {g with c := d} := fun g _ _ => by simp [ψ, Grp.len, Grp.s, Grp.bat]
  have s : ∀ t (x : List (Grp ι)), (((x.map ψ).filter (·.bat == t)).map (·.len)).sum = ((x.filter (·.bat == t)).map (·.len)).sum := fun t x => by
    rw [List.filter_map, List.map_map]; simp only [Function.comp_def, b]; exact congrArg _ (List.map_congr_left fun g _ => l g g.c g.c)
  have e : ((zs.map fun z => (z.1, Array.replicate z.2.size ())).filter (0 < ·.2.size)).map (fun z => (⟨z.1, z.2, 0⟩ : Grp Unit)) =
      ((zs.filter (0 < ·.2.size)).map fun z => (⟨z.1, z.2, 0⟩ : Grp ι)).map ψ := by
    rw [List.filter_map, List.map_map, List.map_map]; simp only [Function.comp_def, Array.size_replicate, ψ]
  unfold sites groups
  dsimp only
  rw [e]
  generalize List.map (fun z : Prog × Array ι => (⟨z.1, z.2, 0⟩ : Grp ι)) _ = x
  rw [List.zipIdx_map, List.map_map, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun z _ => ?_)
  simp only [Function.comp_def, Prod.map, id, ← List.map_take, s, b]
  exact congrArg _ (l _ _ _).symm
theorem need_eq (fl : Files Lib) {l l' : List Item} (p : l.Perm l') : sites (fl.groups l) = fl.need (l'.map (·.st.kind)) := by
  have c : ∀ s t (q : Item → Bool), (∀ i, q i = (i.pair == t)) → ((l.filter (·.st.step = s)).filter q).toArray.size = (l'.map (·.st.kind)).count (s, t) := fun s t q h => by
    rw [List.size_toArray, List.filter_filter, ← List.countP_eq_length_filter, p.countP_eq, List.count, List.countP_map]
    exact List.countP_congr fun i _ => by simp [h, Stmt.kind, Item.pair, and_comm]
  rw [Files.groups, sites_unit, Files.need]
  simp only [List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, c _ true (·.pair) (by simp), c _ false (!·.pair) (by simp)]
theorem ents_le : ∀ E ∈ xents, E.J ≤ 2 ^ 21 := by decide +kernel
attribute [local irreducible] xents in
theorem seal_sites {fl : Files Lib} {g its y z} (v : sealV theM fl g its y = .ok z) : fl.need (y.1.map (its[·]!.st.kind)) ≤ 2 ^ 21 := by
  simp only [sealV, bind_ok, orE_ok, pure_ok, test_ok] at v
  obtain ⟨-, -, _, -, r, v, -⟩ := v
  rw [show y.1.map (its[·]!.st.kind) = (y.1.map (its[·]!)).map (·.st.kind) by rw [List.map_map]; rfl, ← need_eq fl (sortL_perm _)]
  generalize sortL _ = l at v
  have f : ∀ g sid s, XP.verify g sid (XP.fail : XP Seal) s = none := fun _ _ _ => by unfold XP.verify; dsimp only; split <;> rfl
  rw [show theM.ver = Files.ver from rfl, Files.ver, XP.test] at v
  split at v
  · dsimp only at v
    unfold back at v
    split at v
    · cases (f ..).symm.trans v
    · exact (of_decide_eq_true (List.find?_some ‹_› :)).trans (ents_le _ (List.mem_of_find?_eq_some ‹_›))
  · cases (f ..).symm.trans v
end ByteValidator
#print axioms ByteValidator.seal_sites
