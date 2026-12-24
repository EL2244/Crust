import Mathlib.Tactic.IntervalCases
import LatticeNode.TableHash
/-! If an epoch records a value twice, the evidence can show that value as absent. -/
namespace LatticeNode.Repeat
open Polynomial Table

def tbl : List Row := [(.x 0, [4, 4], 101), (.x 0, [], 102), (.op, [0], 103), (.st, [103, 0, 101, 0], 104),
  (.leaf, [0, 101], 105), (.ec, [0, 0, 104, 105], 106), (.node, [102, 102, 102, 102], 107)]
noncomputable def E : Env Fp := env tbl (by decide +kernel) fun _ _ _ _ => False
instance (t x y) : Decidable (E.Hs t x y) := inferInstanceAs (Decidable (Call tbl t x y))
theorem chunk : E.Named 101 (lin [4, 4]) := ⟨_, by decide +kernel, rfl⟩
theorem empty : E.Named 102 (lin []) := ⟨_, by decide +kernel, rfl⟩

/-- one chunk, which holds the value 4 twice, and the close of its epoch -/
noncomputable def K : Chain E where
  len := 1
  tick := fun _ => .st 0 101 0 [4, 4]
  anc := fun _ => 1
  side := fun j k => if j = 0 ∧ k ≠ 0 then 104 else 103
  T := fun j => if j = 0 then 0 else 106
  Tg := 0
  cl := fun k j => k = 1 ∧ j = 0
  gen := no_row (by decide +kernel)
  genT := no_row (by decide +kernel)
  linkS := by intro k e nm lh c _ ht; cases ht; exact ⟨rfl, by norm_num, chunk⟩
  linkE := by intro k n r w _ ht; cases ht
  close := by
    rintro k j ⟨rfl, rfl⟩
    exact ⟨le_rfl, by norm_num, ⟨105, 0, 101, by decide +kernel, by decide +kernel,
      .leaf ⟨0, _, _, by norm_num, rfl⟩ chunk⟩, by decide +kernel⟩
  sideS := by
    rintro b j k nm lh c ⟨rfl, rfl⟩ hk ht
    interval_cases k; cases ht; exact ⟨by norm_num, by decide +kernel⟩
  sideK := by
    intro j k _ ht
    have : j ≠ 0 := by rintro rfl; exact ht _ _ _ rfl
    simp [this]
  order := by rintro k j ⟨rfl, rfl⟩; exact Or.inl (no_row (by decide +kernel))

theorem neither {F : Type} [Field F] (cn R x : F) (b : Bool) : SideOf cn (lin [x, x]) R b (lin []) :=
  Or.inr ⟨lin [x, x], by simp [lin], Or.inl ⟨1, X - C x, 0, one_ne_zero, by simp [lin, pow_two]⟩⟩
end Repeat

open Repeat in
/-- The value is left out of both sides of a split, so it passes the exclusion test of a closed epoch that
records it twice. This is why fact_root needs its premise Sqf. -/
theorem sqf_needed : ∃ (E : Env Fp) (K : Chain E) (x : Fp), Hyp E 5 ∧ K.cl 1 0 ∧ K.InBase 0 x 1 ∧
    K.rng 0 0 K.len = [x, x] ∧ ¬ K.Sqf 0 ∧ Excl E 5 0 (K.T 0) (K.T 1) x := by
  have twice : K.rng 0 0 K.len = [4, 4] := by simp [K, Chain.rng, Chain.chunk]
  refine ⟨E, K, 4, Table.hyp, ⟨rfl, rfl⟩, ⟨0, _, _, _, by norm_num, by decide, rfl, by simp⟩,
    twice, by simp [Chain.Sqf, twice],
    0, 0, 107, 0, (· = 1), 2, 102, _, .store (a := 103) (b := 104) (bh := 105) 0
      (.ingest (lh := 0) chunk (by decide +kernel)) (by simp) (by norm_num) (neither ..) (neither ..) empty empty
      (by decide +kernel) (by decide +kernel) ⟨by simp, fun _ => by decide +kernel⟩,
    .down (c0 := 102) (c1 := 102) (c2 := 102) (c3 := 102) (by decide +kernel) .stop, empty, fun i hi => ?_,
    by simp [lin]⟩
  interval_cases i
  · exact ⟨14474011154664524427946373126085988481681528240970780357977338382174983815169, by decide +kernel⟩
  · exact ⟨1, by decide +kernel⟩

end LatticeNode
#print axioms LatticeNode.sqf_needed
