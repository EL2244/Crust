import PlainWords.PlainStatements
/-! Toy witnesses of the two plain relations on one body: a group that spends an older note, and a 2-of-2 approval of it. -/
set_option maxRecDepth 20000
namespace PlainRecursion.Example
open LedgerRules.ChainCircuits Kit
attribute [local irreducible] H chid kaB
def leaf (k : W4) : W4 := H 194 [k, .z]
def keys (k k' : W4) : W4 := climb 193 (H 193 [leaf k, leaf k']) (.replicate 3 (false, .z))
/-- the 2-of-2 policy of the keys k and k' -/
def au (k k' : W4) : W4 := H 192 [⟨2, 1, 4, 0⟩, keys k k', .z]
def pos (sp : Bool) (v : U) (n : U) : Ps := ⟨sp, sp, false, v, H 1 [au (num 7) (num 8), num n], num (n + 1), num (n + 2), num (n + 3), num (n + 4), .replicate 57 (false, .z), ⟨[], [], [], []⟩⟩
/-- a note of value 1,000, born in epoch 0, whose spend clears ρ -/
def spend : Ps := pos true 1000 10
def gr : W4 := cm .z spend
def rho : W4 := H 34 [num 1, gr]
def picks (b : Bool) : Row W4 U Bool := ⟨[], [], b :: .replicate 7 false, []⟩
def w₀ : VWit W4 U Bool := ⟨1, climb 18 gr spend.path, num 2, num 3, num 4, rho, num 1, gr, true, false, 1, [spend, pos false 900 20, pos false 0 0, pos false 0 0],
  ⟨.z, .z, .z, 0, 0, false⟩, num 5, 100, 80,
  ⟨[kaB 1 chid (mk spend)], [0], [true], []⟩ :: .replicate 7 ⟨[.z], [0], [false], []⟩ ++ [picks true, picks false, picks false, picks false]⟩
def x (A F : W4) : VPub W4 U Bool := ⟨H 17 [num 1, w₀.rt, w₀.hr, w₀.sp], true, true, false, A, A, .z,
  [(true, nf (mk spend) 1, nf (mk spend) (1 + 1)), (true, cm rho (pos false 900 20), psi rho (pos false 900 20)), (false, .z, .z), (false, .z, .z)], 0, 50, F, 1⟩
/-- the only group of its bundle, so it follows itself -/
def w : VWit W4 U Bool := { w₀ with prev := ⟨H 13 (w₀.al :: w₀.pos.map (·.o)), acts (x .z .z) w₀, rho, 0, 1, false⟩ }
theorem cm_spend (ρ) : cm ρ spend = gr := by simp only [gr, cm, psi, show spend.sp = true from rfl, if_true]
theorem same (A F) : acts (x A F) w = acts (x .z .z) w₀ ∧ sum (x A F) w = 0 ∧ clear (x A F) w = true :=
  ⟨by simp only [acts, qs, x, w], by simp only [sum, qs, x]; decide, by simp only [clear, qs, x]; decide⟩
/-- In epoch 1, a group spends the note, pays 900 and sets 100 aside for the fee; the spend picks port 0 of the history proof. -/
theorem v_instance : ∃ A F, VOut (x A F) w (H 27 [hv (dC (x A F)), (x A F).anc]) ∧ Picks (x A F) w ∧
    (true, spend) ∈ qs (x A F) w ∧ spend.sp ∧ birth spend < w.e ∧ sum (x A F) w = 0 := by
  generalize e : cell (H 13 (w.al :: w.pos.map (·.o))) (acts (x .z .z) w₀) w.rho 0 false w.x1 = A
  refine ⟨A, H 5 [w.kF, A, num (100 - 50)], ⟨rfl, ⟨rfl, rfl, by decide⟩, ⟨rfl, rfl⟩, e.symm, ?_, ⟨fun _ => rfl, fun _ => rfl, nofun, fun _ => rfl, nofun, ?_⟩,
    ⟨by decide, (by decide : (50 : U) ≤ 80), by decide, by decide, fun _ => rfl, ?_⟩, ?_, ?_, ?_⟩, ⟨⟨by decide, by decide⟩, ?_⟩, .head _, rfl, by decide, (same ..).2.1⟩
  · rw [(same ..).1, (same ..).2.1, (same ..).2.2]; exact e.symm
  all_goals simp only [qs, x, w, w₀, List.map, List.zip_cons_cons, List.zip_nil_right, List.forall_mem_cons, List.not_mem_nil, List.replicate, List.cons_append, List.nil_append,
    List.drop_succ_cons, List.drop_zero]
  · exact ⟨fun _ _ _ => (cm_spend _).symm, nofun, nofun, nofun, nofun⟩
  · exact ⟨by decide, by decide, by decide, by decide, nofun⟩
  · exact ⟨fun _ => rfl, fun _ => rfl, nofun, nofun, nofun⟩
  · exact ⟨fun _ _ => by rw [cm_spend], nofun, nofun, nofun, nofun⟩
  · exact ⟨fun _ _ _ => ⟨0, by decide, 0, by decide, rfl⟩, nofun, nofun, nofun, nofun⟩
  · have n : ∀ j < 8, ¬ (picks false).bs.getD j false = true := by decide
    have o : ∀ j < 8, (picks true).bs.getD j false = true → j = 0 := by decide
    exact ⟨⟨fun _ _ _ => ⟨0, by decide, rfl⟩, fun j l b => by rw [o j l b]; exact ⟨0, by decide, rfl⟩⟩, ⟨nofun, fun j l b => (n j l b).elim⟩,
      ⟨nofun, fun j l b => (n j l b).elim⟩, ⟨nofun, fun j l b => (n j l b).elim⟩, nofun⟩
/-- two members at places 0 and 1 of a key tree of depth 4 -/
def members (k k' : W4) : List (W4 × W4 × List (Bool × W4)) :=
  [(k, .z, (false, leaf k') :: .replicate 3 (false, .z)), (k', .z, (true, leaf k) :: .replicate 3 (false, .z))]
/-- a stand-in for the signature check: only the keys k and k', only on the message for m -/
def only (k k' m y z : W4) : Bool := (y = k ∨ y = k') ∧ z = H 20 [m, ⟨0, 1, 0, 0⟩]
theorem climb_first (t x s p) : climb t x (s :: p) = climb t (H t (if s.1 then [s.2, x] else [x, s.2])) p := List.foldl_cons ..
/-- Both members of a 2-of-2 policy sign. -/
theorem s_instance (k k' m Ap al rest b₀ b₁ b₂ b₃ : W4) : ∃ D u, u.au = au k k' ∧
    SAny D (only k k' m) ⟨H 16 [H 13 (al :: [b₀, b₁, b₂, b₃].map fun b => H 1 [au k k', b]), rest], 0, m, Ap⟩ u := by
  let rt := keys k k'
  let u : SWit W4 U Bool := ⟨au k k', al, rest, [b₀, b₁, b₂, b₃], 0, 1, []⟩
  let c := fun y : W4 × W4 × List (Bool × W4) => (194, [y.1, y.2.1]) :: climbC 193 (H 194 [y.1, y.2.1]) y.2.2
  refine ⟨(192, [⟨2, 1, 4, 0⟩, rt, .z]) :: (members k k').flatMap c, u, rfl, ⟨⟨rfl, rfl⟩, (by decide : (0 : U) ≤ 0 ∧ (0 : U) < 1), 2, rt, .z, members k k', rfl, .head _, nofun, Nat.le_refl 2,
    (by decide : [bits [false, false, false, false], bits [true, false, false, false]].Nodup), fun y p => ⟨?_, ?_, ?_, fun _ q => .tail _ (List.mem_flatMap.2 ⟨y, p, q⟩)⟩⟩⟩ <;>
    simp only [members, List.mem_cons, List.not_mem_nil, or_false] at p <;> rcases p with rfl | rfl
  all_goals first | exact climb_first .. | rfl | simp [u, only]
/-- Both relations hold on the one group of a body, with the approval on the body's id. -/
theorem cell_instance : ∃ b a c D u, cells a b = [c] ∧ VOut c.1 w (H 27 [hv (dC c.1), a]) ∧ Picks c.1 w ∧ SAny D (only (num 7) (num 8) (txid b.toHd)) c.2 u := by
  obtain ⟨A, F, v, p, -⟩ := v_instance
  let b : Body W4 := { n := 2, As := [A], vbal := 0, branch := 0, till := 0, coin := 0, lane := .z, memo := [], x := 1, pairs := ((x A F).g.take 2).map (·.2), fee := 50, cmF := F }
  obtain ⟨D, u, -, s⟩ := s_instance (num 7) (num 8) (txid b.toHd) A w.al _ (num 10) (num 20) (num 0) (num 0)
  exact ⟨b, _, (x A F, ⟨A, 0, txid b.toHd, A⟩), D, u, rfl, v, p, (show A = _ from v.V3) ▸ s⟩
end PlainRecursion.Example
#print axioms PlainRecursion.Example.v_instance
#print axioms PlainRecursion.Example.s_instance
#print axioms PlainRecursion.Example.cell_instance
