import SlhCircuit.RootCall
import SlhCircuit.LittleEndianWords
namespace SlhRows
open TowerField
/-- The leaf, with every witness named as words of the table: public words 1..4 are keyed BLAKE3 (key ka) of id, rank (public words 5, 6), four key words and a root u; u is the last BLAKE3 compression (from cv) of pk | y; and slh_verify(y, sig, ctx, pk) holds. -/
theorem leaf_explicit {E : Env} {w : Nat → K} {ctx c0 c1 c2 c3 k0 k1 k2 k3 id p1 p2 o} (c : checkCut E ctx [c0, c1, c2, c3] [k0, k1, k2, k3] id p1 p2 = some o) (s : Sat E w)
    (b : ∀ k ∈ [511, 512, 1023], Block.Sat fun j => w (256 * k + j)) :
    verify (un [w (256 * 1023 + 172), w (256 * 1023 + 173), w (256 * 1023 + 174), w (256 * 1023 + 175)]) (o.sig w) ctx (un [w (256 * 1023 + 168), w (256 * 1023 + 169), w (256 * 1023 + 170), w (256 * 1023 + 171)]) = true ∧ w 173 = id ∧ w 175 = 0#64 ∧
      hv [w (256 * 1023 + 184), w (256 * 1023 + 185), w (256 * 1023 + 186), w (256 * 1023 + 187)] = BlakeCompression.compress (hv [c0, c1, c2, c3]) (hv [w (256 * 1023 + 168), w (256 * 1023 + 169), w (256 * 1023 + 170), w (256 * 1023 + 171), w (256 * 1023 + 172), w (256 * 1023 + 173), w (256 * 1023 + 174), w (256 * 1023 + 175)]) 0#64 64#32 10#32 ∧
      hv [w 169, w 170, w 171, w 172] = BlakeCompression.compress (BlakeCompression.compress (hv [k0, k1, k2, k3]) (hv [id, w 174, w (256 * 511 + 170), w (256 * 511 + 171), w (256 * 511 + 172), w (256 * 511 + 173), w (256 * 1023 + 184), w (256 * 1023 + 185)]) 0#64 64#32 17#32) (hv (w (256 * 1023 + 186) :: w (256 * 1023 + 187) :: List.replicate 6 0#64)) 0#64 16#32 26#32 := by
  have Z : S0' E w := ⟨s.2.1, s.2.2.1, s.2.2.2⟩
  unfold checkCut at c; split at c; swap; cases c
  rename_i p q
  have W := (rows_verify c s).words
  obtain ⟨n, a1, a2, a3⟩ := (Ok.bind need_ok (fun _ n => .bind (eqs_ok Z _ _) fun _ a1 => .bind (eqs_ok Z _ _) fun _ a2 => (eqs_ok Z _ _).imp fun _ a3 => And.intro n (And.intro a1 (And.intro a2 a3))) _ p.1 p.2 trivial q).1
  rw [of_decide_eq_true n] at W
  obtain ⟨⟨r0, r1, r2, r3, r4, r5⟩, v⟩ := W
  simp only [vs, evs, List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, List.cons_append, List.nil_append, ev_var, ev_ck Z, List.cons.injEq, List.replicate, ev, Nat.reduceAdd, Nat.reduceMul] at a1 a2 a3
  have x := call (b 1023 (by simp)) r0 r1 rfl; have y := call (b 511 (by simp)) a1.1 a1.2.1 rfl; have z := call (b 512 (by simp)) a2.1 a2.2.1 rfl
  simp only [Nat.reduceAdd, Nat.reduceMul] at x y z r2 r3 r4 r5
  refine ⟨v, by simp only [a3], by simp only [a3], ?_, ?_⟩
  · simp only [r2, r3, r4, r5] at x; exact x
  · simp only [a1, a3] at y; simp only [a2, y] at z; simp only [a3]; exact z
end SlhRows
#print axioms SlhRows.leaf_explicit
#print axioms SlhRows.rows_verify
