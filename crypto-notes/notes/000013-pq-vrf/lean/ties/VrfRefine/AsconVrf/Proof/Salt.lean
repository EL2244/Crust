import VrfRefine.AsconVrf.Proof.Params
import VrfRefine.Vole.Loops
import VrfRefine.Vole.Trees
/-! # The salt and the keys that it fixes -/
noncomputable section
namespace VrfRefine.AsconVrf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog)
open Vrf.Math (bit Gf)
open Cipher (Blk Dg num mno)
open Vrf.Symmetric.AsconVrf (Wit wire St Block high quad)
open VrfRefine.Vole Gadget Shape
open lean lean.salt
variable {s : Size} {H : Tables s} {p : lean.params.Params}

/-! ## The typed tables -/
theorem tab_aes128 (k x) : val (tab H) (Cipher.aes128 (P := PP s) k x) = aes128 H k x := rfl
theorem tab_aes256 (k x) : val (tab H) (Cipher.aes256 (P := PP s) k x) = ctr H k x := rfl
theorem tab_under (d a x) : val (tab H) (Cipher.under (P := PP s) d a x) = aes128 H (ctr H d a) x := rfl

namespace Seeds
theorem cast128 (x : Usize) : (UScalar.cast .U128 x).val = x.val := by have := usize_small; scalar_tac
theorem blk_cast (x : Usize) : blk (UScalar.cast .U128 x) = num x.val := by rw [blk_num, cast128]
theorem store_word (v : alloc.vec.Vec U8) (w : U128) (l : v.val.length ≤ 1000) :
    primitives.bits.store v w 4#usize ⦃ r => bytes r.val = bytes v.val ++ word w.val ∧ r.val.length = v.val.length + 4 ⦄ :=
  spec_mono (store_spec v w 4#usize (by simp) (by have := usize_big; simp; omega)) fun _ h =>
    ⟨h, by simpa using congrArg List.length h⟩
theorem shl_usize (a : Usize) (k : I32) (n : ℕ) (e : k.val = n) (h : n < 32) (l : a.val * 2 ^ n < 2 ^ 32) :
    a <<< k ⦃ r => r.val = a.val * 2 ^ n ⦄ := by
  have := numBits_big
  step as ⟨r, hr⟩
  exact shl_val (by rw [hr, e]; rfl) l
theorem relation : RELATION_ID ⦃ r => r.val = 2 + 8 * 9 + 1024 * 840 ⦄ := by
  unfold RELATION_ID ascon.constraints.DEGREE ascon.statement.WitnessBits.LEN
  refine spec_bind (shl_usize _ _ 1 rfl (by simp) (by simp)) fun a ha => ?_
  refine spec_bind (shl_usize _ _ 3 rfl (by simp) (by simp)) fun b hb => ?_
  step as ⟨c, hc⟩
  refine spec_bind (shl_usize _ _ 10 rfl (by simp) (by simp)) fun d hd => ?_
  simp [hc, ha, hb, hd]
theorem header_spec (h : size p = s) : salt.header p ⦃ v => bytes v.val = Coded.header s ⦄ := by
  obtain ⟨-, b1, -, -, -, -, -, b2⟩ := Size.bounds s (Slice U8)
  have m : params.Params.MAX_TREES.val = 20 := by simp [params.Params.MAX_TREES]
  have := usize_big
  unfold salt.header
  step as ⟨i, hi⟩; step as ⟨i1, hi1⟩; step with relation as ⟨a, ha⟩; step as ⟨a', ha'⟩
  refine spec_bind (store_word _ _ (by simp)) fun h1 ⟨e1, l1⟩ => ?_
  simp only [with_capacity_val, List.length_nil] at l1 e1
  step with tree_count_spec h as ⟨b, hb⟩; step as ⟨b', hb'⟩
  step with store_word as ⟨h2, e2, l2⟩
  step with challenge_bits_spec h as ⟨c, hc⟩; step as ⟨c', hc'⟩
  step with store_word as ⟨h3, e3, l3⟩
  step with commitment_bytes_spec h as ⟨d, hd⟩; step as ⟨d', hd'⟩
  step with store_word as ⟨h4, e4, l4⟩
  step with tree_count_spec h as ⟨n, hn⟩
  refine spec_bind (flat_loop _ (fun k => word (if l : k < s.τ then Crt.depth s.τ s.b ⟨k, l⟩ else 0)) 4 (by simp) n h4 ?_ ?_) fun h5 e5 => ?_
  · intro k it it' x hk e hx
    simp only [header_loop0.body, e, bind_tc_ok]
    step with tree_spec h k (by omega) as ⟨t, ht⟩
    step as ⟨u, hu⟩
    step with store_word as ⟨y, ey, _⟩
    exact ⟨y, by rw [ey, hu, cast128, ht.2.1, dif_pos (by omega), (b2 _).2.2.1], rfl⟩
  · intro it it' x e; simp [header_loop0.body, e]
  have l5 : h5.val.length = 16 + 4 * s.τ := by
    have := congrArg List.length e5
    rw [List.length_append, length_flat (w := 4) _ (by simp)] at this
    simp at this; omega
  step with tree_count_spec h as ⟨n', hn'⟩
  unfold header_loop1
  refine index_loop _ (fun k (x : alloc.vec.Vec U8) => s.τ ≤ k ∧ x.val.length ≤ 16 + 4 * k ∧
    bytes x.val = bytes h5.val ++ (List.replicate (k - s.τ) 0).flatMap word) _ _ _ _ (by omega) (by simp [hn', l5]) ?_ ?_
  · rintro k it it' x hk e ⟨c1, c2, c3⟩
    simp only [header_loop1.body, e, bind_tc_ok]
    step with store_word as ⟨y, ey, _⟩
    refine ⟨_, rfl, by omega, by omega, ?_⟩
    rw [ey, c3, show k.val + 1 - s.τ = k.val - s.τ + 1 by omega, List.replicate_succ']; simp
  · rintro it it' x e ⟨-, -, c3⟩
    simp only [header_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have : (List.range s.τ).map (fun k => if l : k < s.τ then Crt.depth s.τ s.b ⟨k, l⟩ else 0) = List.ofFn (Crt.depth s.τ s.b) :=
      List.ext_getElem (by simp) fun i h1 h2 => by simp [show i < s.τ by simpa using h1]
    rw [c3, e5, e4, e3, e2, e1, ha', hb', hc', hd', m, Coded.header, ← this]
    simp [cast128, ha, hb, hc, hd, hn, List.flatMap_map]
theorem stmt_parts {G Z W K : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) (g pk x y) :
    (val g (F.stmt pk x y)).pk = pk ∧ (val g (F.stmt pk x y)).x = x ∧ (val g (F.stmt pk x y)).y = y := by
  simp only [Frame.stmt, val_bind, val_pure, and_self]
theorem tab_salt (t : St (Slice U8)) : tab H (.inl (.salt t.name)) = shake H .salt (Coded.header s ++ claim text t.pk t.x t.y) := rfl
variable [Ext] [C : Computes s H]
theorem all128 (c) {k} (x) (h : C.Keyed128 c k) : oracle.encrypt128_all c x ⦃ y =>
    y.val.length = x.val.length ∧ ∀ j < x.val.length, blk y.val[j]! = aes128 H k (blk x.val[j]!) ⦄ :=
  spec_mono (C.all128 c k x h) fun _ e => get_map e
end Seeds
open Seeds
variable [Ext] [C : Computes s H]

@[step] theorem salt_new_spec (h : size p = s) (t : ascon.statement.Statement) :
    Salt.new p t ⦃ σ => SaltIs H σ (tab H (.inl (.salt (stmtOf H t).name))) ⦄ := by
  unfold Salt.new
  step with header_spec h as ⟨v, hv⟩
  refine spec_bind (C.salt _ _ _ _) fun a ha => spec_bind (C.key256 a) fun c hc => (spec_ok _).2 ?_
  refine (fun e : bits _ a = _ => ⟨e, e ▸ hc⟩) (ha.trans ?_)
  have e1 : (stmtOf H t).pk = keyAt (bytes t.commitment.val) ∧ (stmtOf H t).x = t.input ∧ (stmtOf H t).y = value t.value := by
    unfold stmtOf stmt; rw [val_via]; exact stmt_parts ..
  rw [tab_salt, e1.1, e1.2.1, e1.2.2, claim, key_keyAt (by simp), value, block_blockAt (by simp), List.take_of_length_le (by simp), ← hv]
  simp [text]
variable (σ : Salt) {d : Dg} (hσ : SaltIs H σ d) (t : params.TreeShape) {i : Fin s.τ} (ht : ShapeIs s t i)
include hσ
@[step] theorem label_keys_spec (n : Usize) (h : n.val = 312) :
    σ.label_keys n ⦃ v => v.val.length = 624 ∧ ∀ e < 312, ∀ b < 2, blk v.val[2 * e + b]! = ctr H d (Cipher.labelAt e b) ⦄ := by
  unfold Salt.label_keys
  step as ⟨a, ha⟩; step as ⟨m, hm⟩
  refine spec_mono (C.stream _ _ _ _ (by omega) hσ.2) fun v hv => ?_
  have l : v.val.length = 624 := by simpa [hm, h] using congrArg List.length hv
  refine ⟨l, fun e he b hb => ?_⟩
  have := congrArg (·[2 * e + b]?) hv
  rw [getElem!_pos _ _ (by omega), ctr, Cipher.labelAt, Nat.add_assoc, show 2 ^ 63 + (2 * e + b) = a.val ^^^ (2 * e + b) from ?_]
  · simpa [show 2 * e + b < v.val.length by omega, show 2 * e + b < m.val by omega] using this
  · rw [ha, show 1 <<< 63 % U128.size = 2 ^ 63 by simp [U128.size, U128.numBits], Nat.xor_comm, xor_top (by omega), Nat.add_comm]
include ht
theorem Seeds.tree_cipher_spec (k : U128) (hk : k.val ≤ 1) (l : Usize) (h : l.val < 2 ^ 32) :
    σ.tree_cipher k t l ⦃ c => C.Keyed128 c (ctr H d (k.val * 2 ^ 64 + i * 2 ^ 32 + l.val)) ⦄ := by
  unfold Salt.tree_cipher
  have := (Size.bounds s (Slice U8)).2.1
  have := i.2
  step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨c, hc⟩; step as ⟨e, he⟩; step as ⟨f, hf⟩; step as ⟨g, hg⟩; step as ⟨g', hg'⟩
  refine spec_bind (C.one256 _ _ _ hσ.2) fun y hy => spec_mono (C.key128 y) fun r hr => ?_
  have z : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
  rw [hb, cast128, ht.1] at hc
  rw [z, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp; omega)] at ha hc
  rw [hy, hg', blk_num g, hg] at hr
  have or : ∀ {a b n : ℕ}, b < 2 ^ n → a * 2 ^ n ||| b = a * 2 ^ n + b := fun h => by
    rw [Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt h]
  rwa [UScalar.val_or, he, UScalar.val_or, ha, hc, hf, cast128, or (by omega), Nat.add_comm, show (2 : ℕ) ^ 64 = 2 ^ 32 * 2 ^ 32 from rfl,
    ← Nat.mul_assoc, ← Nat.add_mul, or h, Nat.add_mul, Nat.add_comm (_ * _) (_ * _), Nat.mul_assoc] at hr
@[step] theorem node_cipher_spec (l : Usize) (h : l.val < 2 ^ 32) :
    σ.node_cipher t l ⦃ c => C.Keyed128 c (ctr H d (Cipher.nodeAt i l.val)) ⦄ := by
  simpa [Cipher.nodeAt, Salt.node_cipher] using tree_cipher_spec σ hσ t ht 0#u128 (by simp) l h
@[step] theorem leaf_cipher_spec (n : Usize) (h : n.val < 2 ^ 32) :
    σ.leaf_cipher t n ⦃ c => C.Keyed128 c (ctr H d (Cipher.leafAt i n.val)) ⦄ := by
  simpa [Cipher.leafAt, Salt.leaf_cipher] using tree_cipher_spec σ hσ t ht 1#u128 (by simp) n h
end VrfRefine.AsconVrf
