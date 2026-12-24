import Join.PairContents
/-! The kit of four types works: good contents merge into good contents, under either node, against
any answers. -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxRecDepth 4000
namespace LoggedLedger.NarrowNodeRig.Full
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame ApprovalProof WitnessLedger WitnessLedger.Real
variable {B K' K1 K ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [Field E] [Algebra E B] [Algebra E K] [IsScalarTower E B K]
  [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg]
  (T : Full B K' K1 K ι E Gc Gs Cs Sp Tg) (r : NRow) (δ δ' sl) (hd : T.car.Hd)
  (G : List (bytes T.car).Step → (bytes T.car).Dig → K → (Fin 256 → Bool) × T.Cg)
/-- x has the header hd, the answers of G and the native values of the contents l. -/
def Over (l : Fin 8 → List (bytes T.car).Rec) (x : (bytes T.car).Rec) : Prop := let S := (framed (T.kit r (T.gam r δ δ') sl) T.std.w).sys
  x.hd = hd ∧ (∀ i ≤ S.last x.id, ((x.st i).lk, (x.st i).ρ) = G (x.past i) (x.st i).d (x.st i).cl) ∧ (∀ i, S.last x.id < i → x.st i = x.st 0) ∧
    ∀ c ∈ S.slots x.id, x.nv c = S.Nat x.id hd c (l c) (x.past (S.last x.id + 1))
theorem merges (l : Fin 8 → List (bytes T.car).Rec) : ((∀ c ∈ Ty.four.slots, T.Good r (hd.1 c).2.2 (l c)) →
    ∃ x, T.Over r δ δ' sl hd G l x ∧ T.Good r .four [x]) ∧ (T.Good r (hd.1 0).2.2 (l 0) → ∃ x, T.Over r δ δ' sl hd G l x ∧ T.Good r .one [x]) := by
  obtain ⟨-, -, -, c4, c1⟩ := T.slots r δ δ'
  refine ⟨fun g => ?_, fun g => ?_⟩
  · obtain ⟨W, z, e⟩ := c4 _ _ fun c => g _ (mem_map_of_mem _ (mem_univ c))
    have s : ∀ c : Fin 4, Fin.ofNat 4 (Fin.castAdd 4 c) = c := by decide
    obtain ⟨⟨_, _, st, nv⟩, b, rfl, rfl, a, n, v, k⟩ := (T.is4 r (fun _ _ => 0) fun _ _ _ _ _ _ => T.b0).proves T.sp.1 (fun _ _ => id) id
      (fun _ => rfl) s hd _ W z e G
    refine ⟨_, ⟨rfl, a, n, fun c m => ?_⟩, rfl, fun _ => b, trivial, fun | ⟨0, _⟩, _, rfl => k⟩
    obtain ⟨c, -, rfl⟩ := mem_map.mp m
    refine (v _).trans ?_
    fin_cases c <;> rfl
  · obtain ⟨W, z, e⟩ := c1 _ _ g
    obtain ⟨⟨_, _, st, nv⟩, b, rfl, rfl, a, n, v, k⟩ := (T.is1 r (fun _ _ => 0) fun _ _ _ _ _ _ => T.b0).proves T.sp.2 (fun _ _ => id) id
      (fun _ => rfl) hd _ W z e G
    exact ⟨_, ⟨rfl, a, n, fun c m => mem_singleton.mp m ▸ v 0⟩, rfl, fun _ => b, trivial, fun | ⟨0, _⟩, _, rfl => k⟩
/-- So a one over a four over four pairs passes Check. -/
theorem nested : ∃ p x y, T.Good r .pair p ∧ T.Over r δ δ' sl (fun _ => (default, 8, .pair), hd.2) G (fun _ => p) x ∧
    T.Over r δ δ' sl (fun _ => (default, 33, .four), hd.2) G (fun _ => [x]) y ∧ T.Good r .four [x] ∧ T.Good r .one [y] := by
  obtain ⟨p, g⟩ := T.pair r
  obtain ⟨x, a, b⟩ := (T.merges r δ δ' sl (fun _ => (default, 8, .pair), hd.2) G fun _ => p).1 fun _ _ => g
  obtain ⟨y, c, d⟩ := (T.merges r δ δ' sl (fun _ => (default, 33, .four), hd.2) G fun _ => [x]).2 b
  exact ⟨p, x, y, g, a, c, b, d⟩
end LoggedLedger.NarrowNodeRig.Full
