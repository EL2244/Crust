import SlhCircuit.RegionCopy
namespace SlhRows
open Fast
open TowerField
theorem stp16 (s t a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) : stp (s, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15]) t =
  (rnd s (Kc t) (s1 a1 + (a6 + (s0 a14 + a15))), [s1 a1 + (a6 + (s0 a14 + a15)), a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14]) := by
  rw [← BitVec.add_assoc, ← BitVec.add_assoc]; rfl
theorem f16 {α} (f : α → Nat → α) (h) : (List.range 16).foldl f h = f ([10, 11, 12, 13, 14].foldl f (f (f (f (f (f ([0, 1, 2, 3, 4].foldl f h) 5) 6) 7) 8) 9)) 15 := (rfl)
theorem f5 {α} (f : α → Nat → α) (h a b c d e) : [a, b, c, d, e].foldl f h = f (f (f (f (f h a) b) c) d) e := (rfl)
theorem f48 {α} (f : α → Nat → α) (h) : (List.range' 16 48).foldl f h = f ((List.range' 20 43).foldl f (f (f (f (f h 16) 17) 18) 19)) 63 := (rfl)
theorem m16 {α} (m : Nat → α) : ((List.range 16).map m).reverse = [m 15, m 14, m 13, m 12, m 11, m 10, m 9, m 8, m 7, m 6, m 5, m 4, m 3, m 2, m 1, m 0] := (rfl)
theorem m17 {α} (m : Nat → α) : (List.range 17).map m = [m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7, m 8, m 9, m 10, m 11, m 12, m 13, m 14, m 15, m 16] := (rfl)
theorem rn_h (a b c d e f g h h' v) : rn ⟨a, b, c, d, e, f, g, h⟩ v = rn ⟨a, b, c, d, e, f, g, h'⟩ v := (rfl)
theorem r58 (s : St W) (k5 k6 k7 k8 m5 m6 m7 m8 : W) : rn (rn (rn ⟨m5 + (T1 s (s.h + k5) + T2 s), s.a, s.b, s.c, m5 + (T1 s (s.h + k5) + s.d), s.e, s.f, 0#32⟩ (k6 + s.g + m6)) (k7 + s.f + m7)) (k8 + s.e + m8) = rnd (rnd (rnd (rnd s k5 m5) k6 m6) k7 m7) k8 m8 := by
  have b : rnd s k5 m5 = ⟨m5 + (T1 s (s.h + k5) + T2 s), s.a, s.b, s.c, m5 + (T1 s (s.h + k5) + s.d), s.e, s.f, s.g⟩ := by
    simp only [rnd, T1, T2]; congr 1 <;> ac_rfl
  have c : ∀ a b c : W, a + b + c = b + (a + c) := by intros; ac_rfl
  rw [b, c k6, c k7, c k8, rn_h _ _ _ _ _ _ _ _ s.g]; generalize m5 + (T1 s (s.h + k5) + T2 s) = x; generalize m5 + (T1 s (s.h + k5) + s.d) = y
  rw [rnd_rn _ k8, rnd_rn _ k7, rnd_rn _ k6]; rfl
theorem fnum_eq (h : St W) (m c : Nat → W) (hc : (List.range 17).map c = cs h m) (z0 : m 10 = 0#32) (z1 : m 11 = 0#32) (z2 : m 12 = 0#32) (z3 : m 13 = 0#32) (z4 : m 14 = 0#32) (e : m 15 = 816) :
    fnum h (Kc 63 + h.a) (fq c (m 5) (m 6) (m 7) (m 8) (m 9)) = ((comp h m).a ++ (comp h m).b, (comp h m).c ++ (comp h m).d) := by
  have o1 : s1 0#32 = 0#32 := by decide
  have : fq c (m 5) (m 6) (m 7) (m 8) (m 9) = stp (stp (stp (stp ((List.range 16).foldl (fun s t => rnd s (Kc t) (m t)) h, ((List.range 16).map m).reverse) 16) 17) 18) 19 := by
    rw [m17, cs] at hc; simp only [List.cons.injEq] at hc
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, _⟩ := hc
    rw [f16, m16, stp16, stp16, stp16, stp16, fq, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, r58, ← rnd_rn, ← rnd_rn, f5 _ _ 10, f5 _ _ 10, z0, z1, z2, z3, z4, e, o1, BitVec.zero_add, BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]
  rw [this, fnum, comp, f48]
  generalize (List.range' 20 43).foldl stp _ = q
  simp only [fo, stp, rnd, T1, T2]; congr 2; ac_rfl
end SlhRows
