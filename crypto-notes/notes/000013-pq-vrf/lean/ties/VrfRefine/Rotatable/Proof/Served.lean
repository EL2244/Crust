import VrfRefine.Rotatable.Proof.Numbers
/-! # Outside calls for every table -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats)
open Common (Bytes)
open Aeneas.Std.WP

/-- The low bits of x as words, as one long word, and as a digest. -/
def toWords (n x : ℕ) : List U64 := (List.range n).map fun i => ⟨.ofNat _ (x / 2 ^ (64 * i))⟩
def toLong (x : ℕ) : U128 := ⟨.ofNat _ x⟩
def toDigest (x : ℕ) : Array U8 32#usize := .from (Rust.unbytes (le 32 x)) (by simp)
def toLanes (x : ℕ) : Array U64 5#usize := .from (toWords 5 x) (by simp [toWords])
def toVec (n : Usize) (x : ℕ) : alloc.vec.Vec U64 := .from (toWords n.val x) (by simp [toWords]; scalar_tac)
theorem num_toWords (n x : ℕ) : num (toWords n x) = x % 2 ^ (64 * n) := by
  induction n with
  | zero => simp [toWords, Nat.mod_one]
  | succ n ih =>
    rw [toWords, List.range_succ, List.map_append, num_append, ← toWords, ih, Nat.mul_succ, pow_add, Nat.mod_mul]
    simp [toWords, num_cons, UScalar.val]
variable {cap : ℕ} (g : Table cap) (z : Pt) (a : ℕ)
theorem out_mod (n : ℕ) : out g z a n % 2 ^ n = out g z a n := Nat.mod_eq_of_lt (field_lt ..)
theorem long_out : (toLong (out g z a 128)).val = out g z a 128 := out_mod g z a 128
theorem digest_out : dig (toDigest (out g z a 256)) = out g z a 256 := by
  simpa [dig, toDigest, number_le] using out_mod g z a 256
theorem lanes_out : num (toLanes (out g z a 320)).val = out g z a 320 := by
  rw [toLanes, Array.from_val, num_toWords, show 64 * 5 = 320 from rfl, out_mod]
theorem vec_out (n : Usize) : (toVec n (out g z a (64 * n.val))).val.length = n.val ∧
    num (toVec n (out g z a (64 * n.val))).val = out g z a (64 * n.val) := by
  rw [toVec, alloc.vec.Vec.from_val, num_toWords, out_mod]; simp [toWords]
def halves : Array U128 2#usize := .make _ [toLong (out g z 0 128), toLong (out g z 128 128)]
theorem halves_out : nats (halves g z).val = [0, 128].map (out g z · 128) :=
  congrArg₂ ([·, ·]) (long_out g z 0) (long_out g z 128)
/-- The calls that read the table g. -/
@[reducible] def served_by : Ext where
  hash_alpha s y := ok (toLanes (out g (.alpha (s.val, num y.val)) 0 320))
  hash_beta s y := ok (toLanes (out g (.beta (s.val, num y.val)) 0 320))
  hash_input x := ok (toLanes (out g (.input (bytes x.val)) 0 320))
  hash_seed_point s := ok (toLanes (out g (.seed s.val) 0 320))
  hash_tree σ p s := ok (halves g (.tree σ.val p.val s.val))
  hash_leaf σ p s n := ok (toDigest (out g (.leaf σ.val p.val s.val) 0 256), toVec n (out g (.leaf σ.val p.val s.val) 256 (64 * n.val)))
  hash_label σ e l n := ok (toVec n (out g (.label σ.val e.val (num l.val)) 0 (64 * n.val)))
  hash_first_of_key s y f := ok (toDigest (out g (first (.key (s.val, num y.val)) f) 0 256))
  hash_first_of_lookup s y l f := ok (toDigest (out g (first (.lookup (s.val, num y.val) (pairs l.val)) f) 0 256))
  hash_first_of_shard s y c r f := ok (toDigest (out g (first
    (.shard (s.val[0]!.val, num y.val[0]!.val) (s.val[1]!.val, num y.val[1]!.val) (dig c) (bytes r.val)) f) 0 256))
  hash_line h r i := ok (toLong (out g (.line (dig h) r.val i.val) 0 128))
  hash_second h α β := ok (toDigest (out g (.second (dig h) (nats α.val) (nats β.val)) 0 256))
  hash_inner h m := ok (toLong (out g (.inner (dig h) (nats m.val)) 0 128), toDigest (out g (.inner (dig h) (nats m.val)) 128 256))
  hash_weight h i := ok (toLong (out g (.weight (dig h) i.val) 0 128))
  hash_third h a := ok (toDigest (out g (.third (dig h) (nats a.val)) 0 256))
  hash_last h c := ok (halves g (.last (dig h) c.val))
  hash_circuit ns o := ok (toDigest (out g (.circuit (ns.val.map node) (nats o.val)) 0 256))
  hash_rows l := ok (toDigest (out g (.rows (l.val.flatMap fun r => le 80 (num r.val))) 0 256))
theorem served_computes : Computes (served_by g) g where
  alpha _ _ := (spec_ok _).2 (lanes_out ..)
  beta _ _ := (spec_ok _).2 (lanes_out ..)
  input _ := (spec_ok _).2 (lanes_out ..)
  seed _ := (spec_ok _).2 (lanes_out ..)
  tree _ _ _ := (spec_ok _).2 (halves_out ..)
  leaf _ _ _ _ _ _ := (spec_ok _).2 ⟨digest_out .., vec_out ..⟩
  label _ _ _ _ _ _ := (spec_ok _).2 (vec_out ..)
  key _ _ _ _ := (spec_ok _).2 (digest_out ..)
  lookup _ _ _ _ _ := (spec_ok _).2 (digest_out ..)
  shard _ _ _ _ _ _ := (spec_ok _).2 (digest_out ..)
  line _ _ _ := (spec_ok _).2 (long_out ..)
  second _ _ _ := (spec_ok _).2 (digest_out ..)
  inner _ _ := (spec_ok _).2 ⟨long_out .., digest_out ..⟩
  weight _ _ := (spec_ok _).2 (long_out ..)
  third _ _ := (spec_ok _).2 (digest_out ..)
  last _ _ := (spec_ok _).2 (halves_out ..)
  circuit _ _ := (spec_ok _).2 (digest_out ..)
  rows _ := (spec_ok _).2 (digest_out ..)
theorem served_all : Served := fun _ g => ⟨_, served_computes g⟩
end VrfRefine.Rotatable
