import VrfRefine.AsconVrf.Proof.AsconEval
import VrfRefine.AsconVrf.Proof.AsconGen
/-! # The function, the key and the constraints -/
noncomputable section
namespace VrfRefine.AsconVrf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog)
open Vrf.Math (bit Gf)
open Cipher (Blk Dg num mno)
open Vrf.Symmetric.AsconVrf (Wit wire St Block high quad)
open VrfRefine.Primitives (el)
open Gadget Shape Fn
theorem wire_witness (t : St (Slice U8)) (k n) : wire (AsconVrf.witness t k) n =
    if h : n < 192 then Keys.lift k ⟨n, by omega⟩ else if n < 512 then AsconVrf.flat (Vrf.Ascon.fwd 0 6 (t.h + Keys.place k)) (n - 192)
    else if n < 832 then AsconVrf.flat (Vrf.Ascon.fwd 0 6 (t.d.1 + Keys.place k)) (n - 512)
    else if h : n < 840 then Keys.lift k ⟨n - 640, by omega⟩ else 0 := by
  let W (n : ℕ) : F2 := if h : n < 192 then Keys.lift k ⟨n, by omega⟩ else
    if n < 512 then AsconVrf.flat (Vrf.Ascon.fwd 0 6 (t.h + Keys.place k)) (n - 192)
    else if n < 832 then AsconVrf.flat (Vrf.Ascon.fwd 0 6 (t.d.1 + Keys.place k)) (n - 512) else k.2.2 (Fin.ofNat 8 (n - 832))
  have w : wire (AsconVrf.witness t k) n = if n < 840 then W n else 0 := by
    unfold wire
    split
    · rw [if_pos (by omega)]; rfl
    split
    · show W (128 + (n - 128)) = _
      rw [show 128 + (n - 128) = n by omega]
    · rfl
  rw [w]
  by_cases c : n < 832
  · simp only [W, c, show n < 840 by omega, if_true]
  simp only [W, c, show ¬ n < 192 by omega, show ¬ n < 512 by omega, if_false, dif_neg, not_false_eq_true]
  split
  · simp only [Keys.lift]
    rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega)]
    exact congrArg k.2.2 (Fin.ext (show (n - 832) % 8 = n - 640 - 192 by omega))
  · rfl
@[step] theorem join_spec (a b : U64) : ascon.statement.join a b ⦃ r => ∀ j < 128,
    bit r.val j = if j < 64 then bit a.val j else bit b.val (j - 64) ⦄ := by
  unfold ascon.statement.join
  step*
  intro j hj
  have ha : a.val < 2 ^ 64 := a.hBounds
  have hb : b.val < 2 ^ 64 := b.hBounds
  rw [UScalar.val_or, i2_post, i_post, i1_post, UScalar.cast_val_eq, UScalar.cast_val_eq, show U128.size = 2 ^ 128 by simp [U128.size, U128.numBits]]
  simp only [bit, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, UScalarTy.numBits]
  by_cases c : j < 64
  · simp [c, hj, show ¬ 64 ≤ j by omega]
  · simp [c, hj, show 64 ≤ j by omega, show j - 64 < 128 by omega,
      Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by omega) (show 64 ≤ j by omega)))]
open ascon ascon.statement ascon.constraints

@[step] theorem product_constraint_spec (n : Usize) (h : n.val < 904) : product_constraint n ⦃ a b c => a.val < 840 ∧ b.val < 840 ∧
    c.val < 840 ∧ ∀ x : Wit → Gf 128, quad x ⟨n.val, h⟩ = wire x a.val * wire x b.val + wire x c.val ⦄ := by
  have : WitnessBits.LEN.val = 840 := by unfold WitnessBits.LEN; rfl
  unfold product_constraint
  split
  · have c : n.val < 840 := by scalar_tac
    exact (spec_ok _).2 ⟨c, c, c, fun x => if_pos c⟩
  · have c : ¬ n.val < 840 := by scalar_tac
    step*
    refine ⟨by omega, by omega, by omega, fun x => (if_neg c).trans ?_⟩
    rw [show j.val = n.val - 840 by omega, show i.val = n.val - 776 by omega, show i1.val = n.val - 712 by omega]
section
variable [Ext] {s : Size} {H : Tables s} [C : Computes s H] {p : lean.params.Params}
@[step] theorem constraints_new_spec (t : Statement) : RoundConstraints.new t ⦃ r => Evals r (stmtOf H t) ⦄ :=
  constraints_new t
@[step] theorem statement_evaluate_spec (pk : Array U8 56#usize) (x) (k : function.Key) :
    Statement.evaluate pk x k ⦃ t => t.commitment = pk ∧ t.input = x ∧ value t.value = AsconVrf.fn (secret k) (stmtOf H t).h ⦄ := by
  unfold Statement.evaluate
  step*
  rw [stmtOf, stmt_eq, ← s_post, ← s1_post, AsconVrf.value, value_post, blockAt_block]
@[step] theorem witness_spec (t : Statement) (k0 : function.Key) :
    t.witness k0 ⦃ w => WitIs w (AsconVrf.witness (stmtOf H t) (secret k0)) ⦄ := by
  unfold Statement.witness
  step*
  intro n hn
  rw [wire_witness, stmtOf, stmt_eq, ← s_post, ← s2_post, ← s1_post, ← s3_post]
  have l (c) (h : c < 200) : Keys.lift (secret k0) ⟨c, h⟩ = bit k.val[c / 64]!.val (c % 64) := by rw [k_post c (by omega), dif_pos h]
  have z (j) (h : 8 ≤ j) (h' : j < 64) : bit k.val[3]!.val j = 0 := by
    have := k_post (192 + j) (by omega)
    rwa [dif_neg (by omega), show (192 + j) / 64 = 3 by omega, show (192 + j) % 64 = j by omega] at this
  have f (u) (a i : ℕ) (h : a ≤ n) (h' : (n - a) / 64 = i) (h'' : i < 5) (ha : a % 64 = 0) :
      AsconVrf.flat (sv u) (n - a) = bit u.val[i]!.val (n % 64) := by
    rw [flat_sv _ (by omega), h', show (n - a) % 64 = n % 64 by omega]
  have lo (h : n % 128 < 64) : n % 128 = n % 64 := by omega
  have hi (h : ¬ n % 128 < 64) : n % 128 - 64 = n % 64 := by omega
  have m : n % 128 < 128 := by omega
  simp only [bang] at *
  have : n / 128 = 0 ∨ n / 128 = 1 ∨ n / 128 = 2 ∨ n / 128 = 3 ∨ n / 128 = 4 ∨ n / 128 = 5 ∨ n / 128 = 6 := by omega
  rcases this with q | q | q | q | q | q | q <;> rw [q]
  · refine (i2_post _ m).trans ?_
    rw [dif_pos (show n < 192 by omega), l]
    split
    · rw [lo ‹_›, i_post, show n / 64 = 0 by omega]
    · rw [hi ‹_›, i1_post, show n / 64 = 1 by omega]
  · refine (i5_post _ m).trans ?_
    split
    · rw [dif_pos (by omega), l, lo ‹_›, i3_post, show n / 64 = 2 by omega]
    · rw [dif_neg (by omega), if_pos (by omega), f _ _ 0 (by omega) (by omega) (by omega) rfl, hi ‹_›, i4_post]
  · refine (i8_post _ m).trans ?_
    rw [dif_neg (show ¬ n < 192 by omega), if_pos (show n < 512 by omega)]
    split
    · rw [f _ _ 1 (by omega) (by omega) (by omega) rfl, lo ‹_›, i6_post]
    · rw [f _ _ 2 (by omega) (by omega) (by omega) rfl, hi ‹_›, i7_post]
  · refine (i11_post _ m).trans ?_
    rw [dif_neg (show ¬ n < 192 by omega), if_pos (show n < 512 by omega)]
    split
    · rw [f _ _ 3 (by omega) (by omega) (by omega) rfl, lo ‹_›, i9_post]
    · rw [f _ _ 4 (by omega) (by omega) (by omega) rfl, hi ‹_›, i10_post]
  · refine (i14_post _ m).trans ?_
    rw [dif_neg (show ¬ n < 192 by omega), if_neg (show ¬ n < 512 by omega), if_pos (show n < 832 by omega)]
    split
    · rw [f _ _ 0 (by omega) (by omega) (by omega) rfl, lo ‹_›, i12_post]
    · rw [f _ _ 1 (by omega) (by omega) (by omega) rfl, hi ‹_›, i13_post]
  · refine (i17_post _ m).trans ?_
    rw [dif_neg (show ¬ n < 192 by omega), if_neg (show ¬ n < 512 by omega), if_pos (show n < 832 by omega)]
    split
    · rw [f _ _ 2 (by omega) (by omega) (by omega) rfl, lo ‹_›, i15_post]
    · rw [f _ _ 3 (by omega) (by omega) (by omega) rfl, hi ‹_›, i16_post]
  · refine (i20_post _ m).trans ?_
    rw [dif_neg (show ¬ n < 192 by omega), if_neg (show ¬ n < 512 by omega)]
    by_cases c : n % 128 < 64
    · rw [if_pos c, if_pos (by omega), f _ _ 4 (by omega) (by omega) (by omega) rfl, lo c, i18_post]
    · rw [if_neg c, if_neg (by omega), hi c, i19_post]
      split
      · rw [l, show (n - 640) / 64 = 3 by omega, show (n - 640) % 64 = n % 64 by omega]
      · exact z _ (by omega) (by omega)
@[step] theorem output_spec (t : Statement) : vrf.Output.of t ⦃ y =>
    bytes y.val = str (shake H .output (claim text (keyAt (bytes t.commitment.val)) t.input (value t.value))) ⦄ := by
  unfold vrf.Output.of
  step with o_output as ⟨a, ha⟩
  rw [← str_bits (n := 256) a rfl, claim, key_keyAt (by simp), AsconVrf.value, block_blockAt (by simp),
    List.take_of_length_le (by simp)]
  exact congrArg str ha
/-- A generated key opens its public key. -/
theorem opens_of_generated {b k} (h : vrf.SecretKey.from_bytes b = ok k) (x y) :
    AsconVrf.T.Opens (stmt H k.public_key x y).d (stmt H k.public_key x y).pk (secret k.key) := by
  obtain ⟨k', e, hk, -⟩ := spec_imp_exists (secret_from_spec (H := H) b)
  obtain rfl : k' = k := by simpa [h] using e.symm
  simp only [stmt_eq, hk]
  exact opens_commit ..
end
theorem generates : Generates := generates'
theorem evaluates : Evaluates := by
  intro _ p H _ k x
  unfold vrf.SecretKey.evaluate
  step as ⟨t, h1, h2, h3⟩
  step as ⟨y, hy⟩
  rw [eval_eq, hy, h3, stmtOf, stmt_eq, h1, h2]; rfl
end VrfRefine.AsconVrf
