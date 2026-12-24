import Verifier.ProofLayers.KeccakFrontTree
import Verifier.ProofLayers.GeneratedSystemHashes
import Verifier.ProofLayers.MiddleReference
/-! TerminalVerifier.middle on the circuit of KeccakLayerWeights.make: one tree, followed by the checker, sound for 'true Keccak calls meet the generated system'. -/
namespace TerminalVerifier.KeccakLayerWeights
open Finset SampledLists SampledLists.Pt SampledLists.BuiltInstances SampledLists.TerminalLayers TerminalVerifier.FieldLiftQuotients
variable {f : GF} (K : GF) [Fact (f.ok = true)] [Fact (K.ok = true)] {p : LP} {jobs : Array Job} {ex : Extra} (G : Good p true jobs ex (shape p jobs)) (hf : f.s = p.i "s")
  {P : Type} [Fintype P] [DecidableEq P] (sn : P → ℕ) {hs : List (ℕ × ℕ)} (h : TerminalLayers.Steps 1 K.s hs)
local notation "B" => shape p jobs
local notation "a" => wA f ex jobs (Sh.N B) (Sh.ht B)
local notation "k" => wK f ex jobs (Sh.ht B)
noncomputable def mid : Pt (Out P K.K) := (tr K G hf a k sn).bind fun o => o.elim (ret (False, 0, 0)) ((Γ K G hf a k sn).fin (K.fb hs h) (εm f K) (Θm f K))
/-- the places' bits, a function of the table's symbols, are true calls and meet every equation -/
def Wit (Om : P → K.K) : Prop := let v := val K G hf a k sn fun x => (bas _ _).repr (Om x)
  (∀ n < (B).N, ∀ l, lanes (fun j => v (3200 * n + j)) l → lanes (fun j => v (3200 * n + (1600 + j))) (TowerProofs.KeccakPerm.fL l)) ∧
    Sat jobs 0 ex fun x => if x < 3200 * (B).N then v x else 0
theorem mid_sound (Om) (n : ¬ Wit K G hf sn Om) : Holds (Out.no Om) (mid K G hf sn h) :=
  tr_sound G hf _ _ sn _ (Θm_ok f K) Om fun r => have c := calls_sound G hf _ _ sn r
    n ⟨c.1, (congrArg (Sat jobs · ex _) (sch G).ht).mp (packs jobs _ _ G.2.1.1 c.2)⟩
theorem mid_lab : ∃ A, LabS A (mid K G hf sn h) ∧ ∀ ε ∈ A, 0 ≤ ε := by
  rw [mid, tr, ← front_eq]
  refine ⟨[εu f (uas p) + 1 / Fintype.card f.K, 1 / Fintype.card f.K, εm f K, 1 / Fintype.card K.K] ++ (((uas p).flatMap fun x => [2 * x, 3 * x]) ++
    (List.range (B).J).flatMap fun i => (ps B p (i + 1)).map fun s : ℕ × ℕ => 2 * s.1).map fun n : ℕ => (n : ℚ) / Fintype.card f.K, FG.labJ _ _ _ _ _ _ _ _ (fun _ => List.mem_append_left _)
    (fun x e n y => List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_left _ (List.mem_flatMap.2 ⟨x, e, y⟩)))) fun i y s e => List.mem_append_right _
      (List.mem_map_of_mem (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 y, List.mem_map_of_mem e⟩))),
    List.forall_mem_append.2 ⟨?_, List.forall_mem_map.2 fun _ _ => by positivity⟩⟩
  simp only [List.forall_mem_cons, εu, εm]
  exact ⟨by positivity, by positivity, by positivity, by positivity, nofun⟩
theorem mid_ref {e0 c} (L : Last e0 c f) (L' : Last e0 c K) (hp : p = c.par.ly[c.ly]!) (hK : K.s = p.i "L" * p.i "D") (hi : sn.Injective)
    (e : hs = steps (p.v "ra") 1 64 0 K.s) (h9 : ∀ s ∈ hs, s.1 ≤ 9999) : Ref e0 c (fun _ : Unit => True) (fun _ => middle (circ p jobs ex B) f K (p.v "ra")) (mid K G hf sn h)
      fun _ u s => s.1 ∧ K.i u.2.2.c = s.2.2 ∧ ∀ x, K.i (u.2.1.getD (sn x) 0) = s.2.1 x :=
  middle_ref _ sn L' h e h9 (circ_ref G hf _ _ sn L hp hK (by rw [MM, hf]; exact G.2.1.2.1) (fun x => system_lin jobs _ _ G.2.1.1 x) hi)
end TerminalVerifier.KeccakLayerWeights
#print axioms TerminalVerifier.KeccakLayerWeights.mid_sound
#print axioms TerminalVerifier.KeccakLayerWeights.mid_lab
#print axioms TerminalVerifier.KeccakLayerWeights.mid_ref
