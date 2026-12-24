import CircuitGadgets.GadgetArithmetic
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace Glue
open TowerField GadgetData
variable {w : Nat → K}
attribute [local irreducible] IsH IsC Node3 Node2
theorem xsol2 (n m : Nat) (a : K) : (BitVec.ofNat 64 n = BitVec.ofNat 64 m ^^^ a) ↔ BitVec.ofNat 64 n ^^^ BitVec.ofNat 64 m = a := by
  rw [BitVec.xor_comm, xsol, eq_comm]
def tw (tag level step sid idx : Nat) : K := BitVec.ofNat 64 (tag * 2^54 + level * 2^50 + step * 2^40 + sid * 2^32 + idx)
/-- the pair (hi, lo) -/
def hilo (c0 c1 c2 : Bool) : Nat × Nat := if !c2 then (c1.toNat, c0.toNat) else if !c1 then (c0.toNat, 2) else (2, c0.toNat)
theorem hilo_inj : ∀ a b c a' b' c', hilo a b c = hilo a' b' c' → a = a' ∧ b = b' ∧ c = c' := by decide
/-- the verifier's open step: level 1, 15 data words, stratum 3 of depth 4, shape id 5, index bits c0..c3; blocks 65 to 69 hold the calls -/
theorem opn_ok (h : Valid opn_g w) (c0 c1 c2 c3 : Bool) (hb : kvs w opn_i 0 4 = [ob c0, ob c1, ob c2, ob c3]) :
    let x := 3 * 16 + c0.toNat + 2 * c1.toNat + 4 * c2.toNat + 8 * c3.toNat
    IsH (tw 2 1 0 5 x) (kvs w opn_o 4 4) (kvs w opn_o 8 8) (out w 65) ∧
      IsH (tw 2 1 1 5 x) (out w 65) (kvs w opn_o 16 3 ++ [0#64, 0#64, 0#64, 0#64, 0#64]) (out w 66) ∧
      Node3 w 67 (tw 3 1 (hilo c0 c1 c2).1 5 (x / 8)) (out w 66) (hilo c0 c1 c2).2 (out w 67) ∧
      Node3 w 68 (tw 3 1 3 5 (x / 8)) (out w 67) (hilo c0 c1 c2).1 (out w 68) ∧
      Node2 w 69 (tw 3 1 4 5 (x / 16)) (out w 68) c3.toNat (kvs w opn_o 0 4) := by
  obtain ⟨h1, hs, hg⟩ := h
  unfold one at h1
  rows [opn_i, List.cons.injEq] at hb
  obtain ⟨e0, e1, e2, e3⟩ := hb
  have s1 := fun e => (blkH 0x100001b00000040#64 (hs 65 (by decide) (by decide)) e (by decide)).1
  have s2 := fun e => (blkH 0x100001b00000040#64 (hs 66 (by decide) (by decide)) e (by decide)).1
  have s3 := fun e => (n3 (hilo c0 c1 c2).2 (by cases c0 <;> cases c1 <;> cases c2 <;> decide) (hs 67 (by decide) (by decide)) e).1
  have s4 := fun e => (n3 (hilo c0 c1 c2).1 (by cases c0 <;> cases c1 <;> cases c2 <;> decide) (hs 68 (by decide) (by decide)) e).1
  have s5 := fun e => (n3 (c3.toNat + 1) (by cases c3 <;> decide) (hs 69 (by decide) (by decide)) e).2 (by omega)
  clear hs
  intro x
  rows [opn_g, h1, e0, e1, e2, e3] at hg
  obtain ⟨⟨p, q, -⟩, hg⟩ := hg
  rw [← p] at q hg; rw [← q] at hg
  clear p q e0 e1 e2 e3
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;>
    rows [x, out, opn_o, tw, hilo, ob, xsol2, Bool.toNat_true, Bool.toNat_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false, Nat.reducePow, Nat.reduceDiv, Nat.reduceSub,
      List.cons_append, List.nil_append] at hg s1 s2 s3 s4 s5 ⊢ <;> grind
/-- the verifier's round step and transcript extension: one absorb of the message (h0,h2), held in block 65, challenge = first three state words, claim update, second output block on the same input -/
theorem round_ok (h : Valid round_g w) : let m := fun i => blk w 65 (168 + i)
    IsH (tw 1 0 0 5 1) (kvs w round_i 0 4) [m 0, m 1, m 2, m 3, m 4, m 5, 0#64, 0#64] (kvs w round_o 0 4) ∧
    IsH (tw 1 0 1 5 1) (kvs w round_i 0 4) [m 0, m 1, m 2, m 3, m 4, m 5, 0#64, 0#64] (kvs w round_o 4 4) ∧
    fv w round_o 8 = ⟨kv w round_o 0, kv w round_o 1, kv w round_o 2⟩ ∧
    ff w round_o 9 = iF ⟨m 0, m 1, m 2⟩ + ff w round_o 8 * (ff w round_i 4 + iF ⟨m 3, m 4, m 5⟩) + ff w round_o 8 ^ 2 * iF ⟨m 3, m 4, m 5⟩ := by
  obtain ⟨h1, hs, hm, hl, -⟩ := h
  unfold one at h1
  have s1 := fun e => (blkH 0x100001b00000040#64 (hs 65 (by decide) (by decide)) e (by decide)).1
  have s2 := fun e => (blkH 0x100001b00000040#64 (hs 66 (by decide) (by decide)) e (by decide)).1
  simp only [blk, Nat.reduceMul, Nat.reduceAdd]
  refine ⟨?_, ?_, ?_, ?_⟩
  · clear hm; rows [round_g, round_i, round_o, h1, tw, Nat.reducePow] at hl s1 ⊢; grind
  · clear hm; rows [round_g, round_i, round_o, h1, tw, Nat.reducePow] at hl s2 ⊢; grind
  · rows [round_o] at ⊢
  · clear hl s1 s2 hs
    frows [round_g, round_i, round_o] at hm ⊢
    simp only [iF, uu] at hm ⊢
    have rr : ∀ r m u A B t g : FF, r * m = A → r * u = B → t + g + r * (r * m + A) + (r * u + B) = 0 → t = g := by
      intro r m u A B t g a b c; rw [a, b] at c; clear a b hm; grind
    refine rr _ _ _ _ _ _ _ hm.1 hm.2 ?_
    clear hm rr; grind

/-! field constants used by the gadgets -/
def kd (l : List K) (i : Nat) : K := l.getD i 0#64
theorem cantor_ok : kd cantor 0 = 1#64 ∧ ∀ i, i < 63 → kmul (kd cantor (i+1)) (kd cantor (i+1)) ^^^ kd cantor (i+1) = kd cantor i := by decide +kernel
theorem fixedR_ok : ∀ b, b < 6 → kmul (kd fixedR b) (1#64 ^^^ BitVec.twoPow 64 (2^b)) = BitVec.twoPow 64 (2^b) := by decide +kernel
/-- dotW(i) * eq(r_3..r_5, i) = 1: the weighted relation on the pre-divided columns is the plain sum_i a_i b_i = c -/
theorem dotW_ok : ∀ i, i < 8 → kmul (kd dotW i) ((List.range 3).foldl (fun s b => kmul s (if i.testBit b then kd fixedR (3+b) else 1#64 ^^^ kd fixedR (3+b))) 1#64) = 1#64 := by decide +kernel
theorem dot_lane {R} [CommRing R] (o d a b : Fin 8 → R) (c : R) (h : ∀ i, d i * o i = 1) :
    ∑ i, o i * (d i * a i * b i + if i = 0 then d 0 * c else 0) = ∑ i, a i * b i + c := by
  have : ∀ i, o i * (d i * a i * b i + if i = 0 then d 0 * c else 0) = a i * b i + if i = 0 then c else 0 := by
    intro i; split
    · next e => subst e; linear_combination (a 0 * b 0 + c) * h 0
    · linear_combination (a i * b i) * h i
  simp [this, Finset.sum_add_distrib]
/-- s_6 as used by the verifier -/
theorem s6_ok (z : FF) : (fun s => s ^ 2 + s)^[6] z = z ^ 64 + z ^ 16 + z ^ 4 + z := by
  have q : ∀ s : FF, (s ^ 2 + s) ^ 2 + (s ^ 2 + s) = s ^ 4 + s := by intro s; grind
  have p : ∀ s t : FF, (s + t) ^ 4 = s ^ 4 + t ^ 4 := by intro s t; grind
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, q, p, ← pow_mul]
  grind
/-- the Lagrange weights of the block omit the normalisation: the product of the nonzero points of span(b_0..b_5) is 1 -/
def omg (x : Nat) : K := (List.range 6).foldl (fun s b => if x.testBit b then s ^^^ kd cantor b else s) 0#64
theorem lagr_ok : (List.range' 1 63).foldl (fun s x => kmul s (omg x)) 1#64 = 1#64 := by decide +kernel
def t3 (l : List K) (i : Nat) : T := ⟨kd l i, kd l (i+1), kd l (i+2)⟩
theorem fvec_ok : ∀ n, n < 24 → (let a := t3 fvec (18*n); let b := t3 fvec (18*n+3)
    fmul a b = t3 fvec (18*n+6) ∧ fmul a a = t3 fvec (18*n+9) ∧ fmul a (t3 fvec (18*n+12)) = unitT ∧ fmul a ⟨b.c0, 0#64, 0#64⟩ = t3 fvec (18*n+15)) := by decide +kernel
end Glue
