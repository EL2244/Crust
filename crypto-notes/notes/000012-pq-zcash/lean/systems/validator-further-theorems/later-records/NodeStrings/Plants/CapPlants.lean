import Validator.Statement
/-! Plants on caps and words: any V that takes one of these chains fails Always. The control meets the same clauses. -/
namespace ByteValidator.CapPlants
def Mon (c : Cfg) (bs : List Str) : Prop := ∃ ch ∈ parse c bs, (c.Sane ∧ ch.Timely c) ∧ ∃ u ∈ ch.purse, bs.foldlM (announce c) 0 ≠ none ∧
  let y := fun h => ∑ t ∈ Finset.range h, (c.br t).sub; let p := ch.pool c + (((ch.mints.filter (ch.len ≤ ·.t + c.delay)).map (·.v)).sum : ℕ)
  u + p ≤ (min c.cap (c.flow * bs.length) : ℕ) ∧ u + p ≤ (y ch.len : ℕ) ∧ y (max ch.len (min c.stop (2 ^ 32))) ≤ c.cap
set_option synthInstance.maxSize 999 in
instance (c bs) : Decidable (Mon c bs) := by unfold Mon Cfg.Sane Chain.Timely; infer_instance
theorem fails {V : Validator} {c f r g bs} (h : V.run c f r g bs ≠ none) (n : ¬ Mon c bs) : ¬ Always V := fun a =>
  let ⟨R, e⟩ := Option.ne_none_iff_exists'.1 h; let ⟨_, ch, x, ⟨s, t, u, y, w, o, p, _, q⟩, _⟩ := a c f r g bs R e; n ⟨ch, x, ⟨s, t⟩, u, y, w, o.2, p, q⟩
def cl (v : ℕ) : Str := zero 76 ++ le 7 v
def blk (ms : List Str) (p : Str) : Str := let c := 0 :: le 1 ms.length ++ ms.flatten
  zero 196 ++ le 1 (c.length % 128 + 128) ++ le 1 (c.length / 128) ++ c ++ zero 10 ++ le 1 p.length ++ p
/-- Subsidy 10, nine blocks. -/
def net (cap : ℕ) : Cfg := {(default : Cfg) with
  E := 16, lag := 2, life := 8, delay := 3, stop := 9, cap := cap, dear := 1, flow := 13, b0 := ⟨0, [], 2, 10, 4, 1⟩}
theorem control : Mon (net 90) [blk [cl 4, cl 6] [], blk [cl 10] []] := by decide +kernel
/-- Over the subsidy; bytes after the signatures; over the cap. -/
theorem plants : ∀ z ∈ [(net 90, [blk [cl 11] []]), (net 90, [blk [cl 4] [4]]), (net 89, [])], ¬ Mon z.1 z.2 := by decide +kernel
/-- A later record at height t, with subsidy s; notice n. -/
def late (t s : ℕ) (n := 0) : Cfg := {net 120 with notice := n, brs := [{(net 0).b0 with t0 := t, bd := [7], sub := s}]}
theorem controlLate : Mon (late 1 13) [blk [] [], blk [cl 23] []] ∧ Mon (late 3 10 2) [blk [cl 4] [0], blk [] [2, 7], blk [] [0]] ∧
    Mon {net 90 with notice := 2, stop := 3} [blk [] [0], blk [] [1], blk [] [0]] := by decide +kernel
/-- Past flow; a start inside the notice; a word missing, wrong, early, withdrawn; a stop unsaid. -/
theorem plantsMore : ∀ z ∈ [(late 8 14, []), (late 1 10 2, []), (late 3 10 2, [blk [] []]), (late 3 10 2, [blk [] [0], blk [] [0]]), (late 3 10 2, [blk [] [0], blk [] [2, 8]]),
    (late 3 10 2, [blk [] [2, 7]]), ({net 90 with notice := 2}, [blk [] [0], blk [] [2, 7]]), ({net 90 with notice := 2, stop := 3}, [blk [] [0], blk [] [0]])],
    ¬ Mon z.1 z.2 := by decide +kernel
end ByteValidator.CapPlants
#print axioms ByteValidator.CapPlants.controlLate
#print axioms ByteValidator.CapPlants.plantsMore
#print axioms ByteValidator.CapPlants.fails
#print axioms ByteValidator.CapPlants.control
#print axioms ByteValidator.CapPlants.plants
