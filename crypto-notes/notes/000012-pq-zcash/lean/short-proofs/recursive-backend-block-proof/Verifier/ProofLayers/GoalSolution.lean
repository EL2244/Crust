import Verifier.ProofLayers.FormatInstances
import Verifier.ProofLayers.KeccakLaneExistence
import Std.Data.String.ToNat
/-! Goal gives a solution of the generated system, and needs s.a columns in the logged table. The tower's class of statements has a member. -/
namespace TerminalVerifier
open SampledLists SampledLists.BuiltInstances KeccakLayerWeights
theorem Goal.sat {s a T l} (h : Goal s a T l) : ∃ v : ℕ → Z2, (∀ n < (a.1.jobs.map (·.nb)).sum, ∀ x, lanes (fun j => v (3200 * n + j)) x →
    lanes (fun j => v (3200 * n + (1600 + j))) (TowerProofs.KeccakPerm.fL x)) ∧ Sat a.1.jobs 0 a.1.extra fun x => if x < 3200 * (a.1.jobs.map (·.nb)).sum then v x else 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, -, _, _, ⟨E, e⟩, g⟩ := h
  obtain ⟨π, -, -, w⟩ := g E e.1 e.2.1 e.2.2
  exact ⟨_, w⟩
/-- Goal is about the table: s.a of its slots are present. -/
theorem Goal.slots {s a T l} (h : Goal s a T l) : ∃ S : Finset ℕ, S.card = s.a ∧ ∀ n ∈ S, T n ≠ none := by
  obtain ⟨_, _, _, _, _, _, _, _, _, -, _, _, ⟨E, -, c, e⟩, -⟩ := h
  refine ⟨E.map Fin.valEmbedding, by rw [Finset.card_map, c], fun n m => ?_⟩
  obtain ⟨j, u, rfl⟩ := Finset.mem_map.1 m
  have := e j u
  split at this <;> simpa using this.1
/-- It fails on a table that holds fewer slots, such as the columns that a run opens and no others. -/
theorem Goal.few {s a T l} (O : Finset ℕ) (h : ∀ n, T n ≠ none → n ∈ O) (c : O.card < s.a) : ¬ Goal s a T l := fun g =>
  let ⟨_, e, p⟩ := g.slots; c.not_ge (e ▸ Finset.card_le_card fun n m => h n (p n m))
/-- the equation 0 = 1; the hidden layers hand over no such system, since theirs has terms in this group -/
theorem Goal.not {s a T l} (e : a.1.extra.tm = #[]) (k : 0 < a.1.extra.kap) (c : a.1.extra.c.bit 0 = true) : ¬ Goal s a T l := fun h => by
  obtain ⟨v, -, h⟩ := h.sat
  have := h.grp (m := a.1.extra.nf + 1) (b := 0) (by omega) (by simp [len, k])
  simp [e, c] at this
/-- The rounds of the last layer at the two certified shapes. -/
noncomputable def towerFits : Fits Prop (1 / 2 ^ 132) (Cls sT true) (Goal sT) := fits sT_ok sT_closed
noncomputable def recursiveFits : Fits Prop (1 / 2 ^ 132) (Cls sR true) (Goal sR) := fits sR_ok sR_closed
/-- the last line of shapes/tower-fast-512.txt, without its two decimal keys -/
def lastLine : LP := [("sch", "4,8,4,8"), ("s", "120"), ("L", "23"), ("D", "5"), ("k", "450"), ("k2", "15"), ("eta", "2"), ("q", "8"), ("a", "708"),
  ("t", "348"), ("m0", "8,7,4"), ("sp", "1"), ("sig0", "6"), ("thrgam", "31994531967617"), ("thrpin", "140737488355328"), ("thrq", "1297340296030"),
  ("ua", "2"), ("up", "2"), ("m31", "187"), ("iid", "1"), ("dep", "21x4"), ("gx", "4"), ("maxpath", "38656")]
/-- that layer over 534 calls on empty inputs -/
def towerLast : Next × Ch := (⟨.empty, .replicate 534 { bits := 0, ob := 0, tg := 0 }, 22, 21, 126, #[], 0⟩,
  { img := .empty, list := .empty, table := .empty, ep := .empty, fmt := 0, par := ⟨[("lam", "132")], #[lastLine]⟩ })
theorem LP.i_eq {p : LP} {k : String} {n : ℕ} (h : p.lookup k = some n.repr) : p.i k = n := by simp [LP.i, h]
theorem lastLine_i : ∀ x ∈ [("s", 120), ("L", 23), ("D", 5), ("k", 450), ("k2", 15), ("q", 8), ("t", 348), ("sp", 1), ("sig0", 6), ("thrgam", 31994531967617),
    ("thrpin", 140737488355328), ("thrq", 1297340296030), ("up", 2), ("m31", 187)], lastLine.i x.1 = x.2 :=
  fun x h => LP.i_eq (by revert x; decide +kernel)
theorem lastLine_v : lastLine.v "dep" = [21, 21, 21, 21] ∧ lastLine.v "sch" = [4, 8, 4, 8] ∧ lastLine.v "ua" = [2] := by
  have s : ∀ x ∈ [("21x4", "/", ["21x4"]), ("21x4", ",", ["21x4"]), ("21x4", "x", ["21", "4"]), ("4,8,4,8", "/", ["4,8,4,8"]),
      ("4,8,4,8", ",", ["4", "8", "4", "8"]), ("4", "x", ["4"]), ("8", "x", ["8"]), ("2", "/", ["2"]), ("2", ",", ["2"]), ("2", "x", ["2"])],
      x.1.splitOn x.2.1 = x.2.2 := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [String.splitOn, if_neg (by decide)]
      repeat (rw [String.splitOnAux]; repeat (first | rw [if_neg (by decide +kernel)] | rw [if_pos (by decide +kernel)] | dsimp only))
      decide +kernel
  have n : "21".toNat? = some 21 ∧ "4".toNat? = some 4 ∧ "8".toNat? = some 8 ∧ "2".toNat? = some 2 :=
    ⟨Nat.toNat?_repr 21, Nat.toNat?_repr 4, Nat.toNat?_repr 8, Nat.toNat?_repr 2⟩
  have l : lastLine.s "dep" = "21x4" ∧ lastLine.s "sch" = "4,8,4,8" ∧ lastLine.s "ua" = "2" := by decide +kernel
  simp only [List.forall_mem_cons] at s
  simp [LP.v, l, s, n]
/-- The class of towerFits has a member. -/
theorem towerLast_cls : Cls sT true towerLast := tower_cls (by
  have i := lastLine_i
  simp only [List.forall_mem_cons] at i
  have e : towerLast.2.par.ly[towerLast.2.ly]! = lastLine := rfl
  have g : towerLast.2.par.g.i "lam" = 132 := LP.i_eq (by decide +kernel)
  have n : (towerLast.1.jobs.map (·.nb)).sum = 534 := by simp [towerLast, Job.nb, nblk]
  have z : lastLine.v "ra" = [] ∧ lastLine.i "ht" = 0 := by decide +kernel
  simp only [clsB, e, g, n, z, circ, shape, uas, i, lastLine_v]
  decide +kernel)
end TerminalVerifier
#print axioms TerminalVerifier.towerFits
#print axioms TerminalVerifier.towerLast_cls
#print axioms TerminalVerifier.Goal.not
#print axioms TerminalVerifier.Goal.few
