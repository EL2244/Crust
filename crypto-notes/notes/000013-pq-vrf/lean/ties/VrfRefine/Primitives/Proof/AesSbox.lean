import VrfRefine.Primitives.Proof.AesCipher
/-! # The S-box as a circuit -/
namespace VrfRefine.Primitives.AesProof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust vrf_primitives
open Faest (B8 sbox)

/-- One gate: its value goes to the rest of the circuit. -/
def gate {β : Type} (v : Bool) (k : Bool → β) : β := k v
/-- The circuit of the code on one byte, whose bit i is b i. code/primitives/sbox.py prints it. -/
def circuit (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : List Bool :=
  gate (b4 ^^ b5) fun u0 => gate (b5 ^^ b6) fun u1 => gate (b1 ^^ b3) fun u2 =>
  gate (u1 ^^ u2) fun u3 => gate (u0 ^^ u3) fun u4 => gate (b7 ^^ u4) fun u5 =>
  gate (b6 ^^ u5) fun u6 => gate (b0 ^^ u6) fun u7 => gate (u1 ^^ u7) fun u8 =>
  gate (b2 ^^ u5) fun u9 => gate (u2 ^^ u9) fun u10 => gate (u8 ^^ u10) fun u11 =>
  gate (b3 ^^ u11) fun u12 => gate (u3 ^^ u12) fun u13 => gate (u6 ^^ u11) fun u14 =>
  gate (b7 ^^ u13) fun u15 => gate (u1 ^^ u14) fun u16 => gate (u5 ^^ u12) fun u17 =>
  gate (b1 ^^ u4) fun u18 => gate (u0 ^^ u14) fun u19 => gate (b0 ^^ u15) fun u20 =>
  gate (u5 && u7) fun m0 => gate (u12 && u6) fun m1 => gate (u17 && b0) fun m2 =>
  gate (u0 && u10) fun m3 => gate (u4 && u8) fun m4 => gate (u3 && u11) fun m5 =>
  gate (u13 && u14) fun m6 => gate (u15 && u16) fun m7 => gate (b7 && u1) fun m8 =>
  gate (m6 ^^ u18) fun d0 => gate (m8 ^^ u20) fun d1 => gate (m0 ^^ d0) fun d2 =>
  gate (m1 ^^ m7) fun d3 => gate (d2 ^^ d3) fun d4 => gate (m2 ^^ u2) fun d5 =>
  gate (d1 ^^ d5) fun d6 => gate (d3 ^^ d6) fun d7 => gate (d4 ^^ d7) fun d8 =>
  gate (m3 ^^ d1) fun d9 => gate (m4 ^^ d0) fun d10 => gate (d9 ^^ d10) fun d11 =>
  gate (m5 ^^ m7) fun d12 => gate (u19 ^^ d12) fun d13 => gate (d10 ^^ d13) fun d14 =>
  gate (d11 ^^ d14) fun d15 => gate (d4 && d15) fun n0 => gate (d8 && d14) fun n1 =>
  gate (d7 && d11) fun n2 => gate (d4 ^^ d14) fun e0 => gate (n0 ^^ n2) fun e1 =>
  gate (e0 ^^ e1) fun e2 => gate (d8 ^^ d11) fun e3 => gate (n0 ^^ n1) fun e4 =>
  gate (e3 ^^ e4) fun e5 => gate (e2 ^^ e5) fun e6 => gate (d4 && e6) fun p0 =>
  gate (d8 && e2) fun p1 => gate (d7 && e5) fun p2 => gate (d15 && e6) fun p3 =>
  gate (d14 && e2) fun p4 => gate (d11 && e5) fun p5 => gate (p0 ^^ p1) fun v0 =>
  gate (p0 ^^ p2) fun v1 => gate (v0 ^^ v1) fun v2 => gate (p3 ^^ p4) fun v3 =>
  gate (v2 ^^ v3) fun v4 => gate (p3 ^^ p5) fun v5 => gate (v0 ^^ v5) fun v6 =>
  gate (v3 ^^ v5) fun v7 => gate (v4 ^^ v6) fun v8 => gate (u5 && v7) fun q0 =>
  gate (u12 && v3) fun q1 => gate (u17 && v5) fun q2 => gate (u0 && v0) fun q3 =>
  gate (u4 && v1) fun q4 => gate (u3 && v2) fun q5 => gate (u13 && v4) fun q6 =>
  gate (u15 && v6) fun q7 => gate (b7 && v8) fun q8 => gate (u7 && v7) fun q9 =>
  gate (u6 && v3) fun q10 => gate (b0 && v5) fun q11 => gate (u10 && v0) fun q12 =>
  gate (u8 && v1) fun q13 => gate (u11 && v2) fun q14 => gate (u14 && v4) fun q15 =>
  gate (u16 && v6) fun q16 => gate (u1 && v8) fun q17 => gate (q8 ^^ q7) fun w0 =>
  gate (q3 ^^ w0) fun w1 => gate (q4 ^^ w1) fun w2 => gate (q6 ^^ q7) fun w3 =>
  gate (w2 ^^ w3) fun w4 => gate (q14 ^^ q15) fun w5 => gate (q16 ^^ w5) fun w6 =>
  gate (q13 ^^ w4) fun w7 => gate (w6 ^^ w7) fun w8 => gate (q5 ^^ w1) fun w9 =>
  gate (w8 ^^ w9) fun w10 => gate (q2 ^^ w0) fun w11 => gate (q0 ^^ w2) fun w12 =>
  gate (w10 ^^ w11) fun w13 => gate (w12 ^^ w13) fun r4 => gate (q11 ^^ r4) fun w14 =>
  gate (q12 ^^ w6) fun w15 => gate (q10 ^^ q16) fun w16 => gate (w14 ^^ w16) fun w17 =>
  gate (q1 ^^ w11) fun r2 => gate (q17 ^^ w17) fun r3 => gate (q9 ^^ w14) fun w18 =>
  gate (w15 ^^ w18) fun w19 => gate (q15 ^^ w15) fun w20 => gate (w17 ^^ w20) fun r7 =>
  gate (!w8) fun r0 => gate (!w4) fun r1 => gate (!w10) fun r5 =>
  gate (!w19) fun r6 =>
  [r0, r1, r2, r3, r4, r5, r6, r7]
/-- The bits of a byte. -/
def bits8 (b : B8) : List Bool := (List.range 8).map b.val.getLsbD
theorem circuit_eq (b : B8) : circuit (b.val.getLsbD 0) (b.val.getLsbD 1) (b.val.getLsbD 2) (b.val.getLsbD 3) (b.val.getLsbD 4)
    (b.val.getLsbD 5) (b.val.getLsbD 6) (b.val.getLsbD 7) = bits8 (sbox b) := by
  rw [Faest.sbox_affine, Faest.Enc.pow254]
  exact of_decide_eq_true (Faest.allB8k (p := fun b => decide (circuit (b.val.getLsbD 0) (b.val.getLsbD 1) (b.val.getLsbD 2)
    (b.val.getLsbD 3) (b.val.getLsbD 4) (b.val.getLsbD 5) (b.val.getLsbD 6) (b.val.getLsbD 7) =
      bits8 (Faest.sboxAffine (Faest.Enc.inv8 b)))) (by decide +kernel) b)

/-- Bit p of a word. -/
def at' (p : ℕ) (x : U128) : Bool := x.bv.getLsbD p
section
variable {γ β : Type} {p : ℕ} {a b : U128} {k : U128 → Result γ} {k' : Bool → β} {F : γ → β}
theorem gate_step {v : U128} {v' : Bool} (h : at' p v = v') (H : ∀ y, k y ⦃ r => F r = k' (at' p y) ⦄) :
    Std.bind (lift v) k ⦃ r => F r = gate v' k' ⦄ := by
  subst h; exact spec_bind' (Pₘ := (· = v)) ((spec_ok _).2 rfl) fun _ _ => by subst_vars; exact H _
theorem gate_xor (H : ∀ y, k y ⦃ r => F r = k' (at' p y) ⦄) :
    Std.bind (lift (a ^^^ b)) k ⦃ r => F r = gate (at' p a ^^ at' p b) k' ⦄ := gate_step BitVec.getLsbD_xor H
theorem gate_and (H : ∀ y, k y ⦃ r => F r = k' (at' p y) ⦄) :
    Std.bind (lift (a &&& b)) k ⦃ r => F r = gate (at' p a && at' p b) k' ⦄ := gate_step BitVec.getLsbD_and H
theorem gate_not (hp : p < 128) (H : ∀ y, k y ⦃ r => F r = k' (at' p y) ⦄) :
    Std.bind (lift (~~~a)) k ⦃ r => F r = gate (!at' p a) k' ⦄ := gate_step (by simp [at', hp]) H
end
theorem sbox_at (w : Array U128 8#usize) {p : ℕ} (hp : p < 128) : aes.sbox w ⦃ r => r.val.map (at' p) =
    circuit (at' p w.val[0]) (at' p w.val[1]) (at' p w.val[2]) (at' p w.val[3]) (at' p w.val[4]) (at' p w.val[5])
      (at' p w.val[6]) (at' p w.val[7]) ⦄ := by
  unfold aes.sbox
  iterate 8
    refine spec_bind' (Array.index_usize_spec _ _ (by simp)) fun _ h => ?_
    subst h
  unfold circuit
  repeat first | refine gate_xor fun _ => ?_ | refine gate_and fun _ => ?_ | refine gate_not hp fun _ => ?_
  exact (spec_ok _).2 rfl
end VrfRefine.Primitives.AesProof
