import VrfRefine.Rotatable.Statement.Values
import VrfRefine.Rotatable.Proof.Proves
import VrfRefine.Rotatable.Proof.Audits
import VrfRefine.Rotatable.Proof.Evaluates
/-! # A number fixes the proof that spells it -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats)
open Common (Bytes)
set_option maxRecDepth 8000
variable {cap : ℕ} {g : Table cap} {long : Bool}

theorem vec_clone {T : Type} (c : core.clone.Clone T) (h : ∀ x, c.clone x = ok x) (v) : alloc.vec.CloneVec.clone c v = ok v := by
  obtain ⟨_, e, rfl⟩ := spec_imp_exists (Slice.clone_spec (s := v.slice) fun x _ => h x)
  rw [alloc.vec.CloneVec.clone, e, bind_tc_ok]
theorem proof_clone (π) : vole.proof.Proof.Insts.CoreCloneClone.clone π = ok π := by
  have a (x : Array U8 32#usize) : (core.clone.CloneArray 32#usize core.clone.CloneU8).clone x = ok x := by
    obtain ⟨_, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU8 x fun _ _ => rfl)
    exact e
  simp only [vole.proof.Proof.Insts.CoreCloneClone.clone, vole.proof.Shape.Insts.CoreCloneClone.clone, vec_clone _ a,
    vec_clone (core.clone.CloneallocvecVec core.clone.CloneU64) (vec_clone _ fun _ => rfl), vec_clone core.clone.CloneU128 fun _ => rfl,
    vec_clone arch.poly.Gf128.Insts.CoreCloneClone fun _ => rfl, bind_tc_ok, lift]
theorem clones_hold : Clones where
  label _ := rfl
  pub _ := by
    simp only [keys.PublicKey.Insts.CoreCloneClone.clone, ascon.KeySize.Insts.CoreCloneClone.clone, field.gf320.Gf320.Insts.CoreCloneClone.clone,
      keys.Affine.Insts.CoreCloneClone.clone, lift, bind_tc_ok, core.clone.impls.CloneU128.clone]
  key π := by rw [direct.KeyProof.Insts.CoreCloneClone.clone, proof_clone, bind_tc_ok]
  labels π := by
    rw [direct.DirectProof.Insts.CoreCloneClone.clone, vec_clone keys.Label.Insts.CoreCloneClone fun _ => rfl, bind_tc_ok, proof_clone, bind_tc_ok]
  rotation π := by rw [rotation.RotationProof.Insts.CoreCloneClone.clone, proof_clone, bind_tc_ok]

theorem spec_and {α : Type} {m : Result α} {P Q : α → Prop} (a : spec m P) (b : spec m Q) : m ⦃ r => P r ∧ Q r ⦄ := by
  obtain ⟨r, rfl, p⟩ := spec_imp_exists a
  exact (spec_ok _).2 ⟨p, (spec_ok _).1 b⟩
theorem map_inj {α β : Type} {f : α → β} {a b : List α} (e : a.map f = b.map f) (h : ∀ x ∈ a, ∀ y ∈ b, f x = f y → x = y) : a = b := by
  induction a generalizing b with
  | nil => exact (List.map_eq_nil_iff.1 e.symm).symm
  | cons x a ih =>
    obtain _ | ⟨y, b⟩ := b
    · cases e
    · obtain ⟨e₁, e₂⟩ := List.cons.inj e
      rw [h x (.head _) y (.head _) e₁, ih e₂ fun u m v n => h u (.tail _ m) v (.tail _ n)]
theorem Parsed.unique {ℓ n p q x} (a : Parsed ℓ n p x) (b : Parsed ℓ n q x) (e : p.shape = q.shape) : p = q := by
  obtain ⟨⟨a0, s0⟩, ⟨a1, s1⟩, a2, a3, a4, a5, a6, a7, a8, a9⟩ := a
  obtain ⟨⟨b0, t0⟩, ⟨b1, t1⟩, b2, b3, b4, b5, b6, b7, b8, b9⟩ := b
  have w {u v : alloc.vec.Vec U128} (e : nats u.val = nats v.val) : u = v :=
    alloc.vec.Vec.ext _ _ (map_inj e fun _ _ _ _ => UScalar.eq_of_val_eq)
  have s {m} {u v : alloc.vec.Vec (alloc.vec.Vec U64)} (e : u.val.map (num ·.val) = v.val.map (num ·.val)) (c : ∀ s ∈ u.val, Sized m s.val)
      (d : ∀ s ∈ v.val, Sized m s.val) : u = v :=
    alloc.vec.Vec.ext _ _ (map_inj e fun x i y j e => alloc.vec.Vec.ext _ _ (num_inj ((c x i).trans (d y j).symm) e))
  have h : p.hidden_commitments = q.hidden_commitments := alloc.vec.Vec.ext _ _ (map_inj (a6.trans b6.symm) fun x _ y _ e =>
    Std.Array.ext _ _ (Rust.bytes_injective ((le_dig x).symm.trans (e ▸ le_dig y))))
  cases p; cases q
  congr
  exacts [s (a0.trans b0.symm) s0 t0, s (a1.trans b1.symm) s1 t1, w (a2.trans b2.symm), w (a3.trans b3.symm), w (a4.trans b4.symm),
    w (a5.trans b5.symm), UScalar.eq_of_val_eq (a7.trans b7.symm), UScalar.eq_of_val_eq (a8.trans b8.symm),
    UScalar.eq_of_val_eq (a9.trans b9.symm)]
theorem Parsed.mod {ℓ n p x t} (a : Parsed ℓ n p x) (ht : ℓ * 11 + (8 + n + 4) * 312 + 128 * n + 18208 ≤ t) : Parsed ℓ n p (x % 2 ^ t) := by
  have one {a w} (h : a + w ≤ t) : field x a w = field (x % 2 ^ t) a w := eq_of_bit fun i => by
    simp only [bit_field, bit_mod]; split_ifs <;> first | rfl | omega
  have row {a w c} (h : a + c * w ≤ t) : ((List.range c).map fun i => field x (a + i * w) w) =
      (List.range c).map fun i => field (x % 2 ^ t) (a + i * w) w := List.map_congr_left fun i m => one (by
    have := Nat.mul_le_mul_right w (List.mem_range.1 m); rw [Nat.succ_mul] at this; omega)
  obtain ⟨⟨a0, s0⟩, ⟨a1, s1⟩, a2, a3, a4, a5, a6, a7, a8, a9⟩ := a
  refine ⟨⟨a0.trans ?_, s0⟩, ⟨a1.trans (row (by omega)), s1⟩, a2.trans (row (by omega)), a3.trans (row (by omega)), a4.trans (row (by omega)),
    a5.trans (row (by omega)), a6.trans (row (by omega)), a7.trans (one (by omega)), a8.trans (one (by omega)), a9.trans (one (by omega))⟩
  have := row (a := 0) (w := ℓ) (c := 11) (by omega)
  simp only [Nat.zero_add] at this
  exact this
section
variable {T R' J W : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists K (Empty ⊕ T) R' J W z} {F : Form cap L} {N : ℕ}
/-- A proof that spells a number is read back from its bytes. -/
theorem reread (hF : Numbered g F N) {p x} (h : Spells F p x) : vole.proof.Proof.to_bytes p ⦃ v => v.val.length = F.length ∧
    ∀ (s : vole.proof.Shape) (b : Slice U8), s.witness_bits.val = F.ℓ ∧ s.pads.val = pads z → b.val = v.val →
      vole.proof.Proof.from_bytes s b = ok (.Ok p) ⦄ := by
  refine spec_mono (to_bytes_spec hF h) fun v hv => ?_
  have l : v.val.length = F.length := by simpa using congrArg List.length hv
  refine ⟨l, fun s b hs e => ?_⟩
  obtain ⟨r, er, hr⟩ := spec_imp_exists (from_bytes_spec hF s hs b)
  rcases r with q | _
  swap; · exact absurd (e ▸ l) hr
  obtain ⟨⟨a, a'⟩, pq⟩ := spells_iff.1 hr.2
  obtain ⟨⟨c, c'⟩, pp⟩ := spells_iff.1 h
  rw [e, hv, number_le] at pq
  have := hF.bytes
  rw [er, pq.unique (pp.mod (by rw [length_eq hF]; omega)) ?_]
  rcases hq : q.shape; rcases hp : p.shape
  simp only [hq, hp] at a a' c c'
  rw [UScalar.eq_of_val_eq (a.trans c.symm), UScalar.eq_of_val_eq (a'.trans c'.symm)]
theorem rewrite (hF : Numbered g F N) (s : vole.proof.Shape) (hs : s.witness_bits.val = F.ℓ ∧ s.pads.val = pads z) (b : Slice U8) :
    vole.proof.Proof.from_bytes s b ⦃ r => ∀ p, r = .Ok p → vole.proof.Proof.to_bytes p ⦃ v => v.val = b.val ⦄ ⦄ :=
  spec_mono (from_bytes_spec hF s hs b) fun _ hr p e => by
    subst e
    refine spec_mono (to_bytes_spec hF hr.2) fun v hv => Rust.bytes_injective (hv.trans ?_)
    rw [← hr.1, ← Rust.bytes_length, le_number]
end

/-! ## The formats -/
theorem key_rewrites (g : Table cap) : Rewrites (direct.KeyProof.from_bytes (size long)) direct.KeyProof.to_bytes := fun b =>
  key_proof_spec b fun s hs => rewrite (numbered (g := g) true (Nat.zero_le _)) s hs b
theorem take_chunks {α : Type} (l : List α) (n : ℕ) : ((List.range n).flatMap fun i => (l.drop (40 * i)).take 40) = l.take (40 * n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, Nat.mul_succ, List.take_add]
theorem labels_rewrites (g : Table cap) : Rewrites (direct.DirectProof.from_bytes (size long)) direct.DirectProof.to_bytes := fun b => by
  have ⟨_, _, _⟩ := stringBits_le long
  refine spec_mono (direct_proof_spec (P := fun r => ∀ p, r = .Ok p → vole.proof.Proof.to_bytes p ⦃ v =>
    v.val = b.val.drop (40 * count long b.val.length) ∧ v.val.length ≤ 2 ^ 29 ⦄) b fun s c hn hc hs => ?_) ?_
  · refine spec_mono (spec_and (rewrite (numbered (g := g) false hn) s hs c) (from_bytes_shape s (by omega) (by omega) (by omega) c))
      fun r ⟨h, h'⟩ p e => spec_mono (h p e) fun v hv => ⟨hv.trans hc, ?_⟩
    have := (h' p e).2
    rw [hv]; omega
  · rintro _ h p rfl
    obtain ⟨hn, h, hl⟩ := h
    obtain ⟨v, ev, hv, lv⟩ := spec_imp_exists (h _ rfl)
    have ll : p.labels.val.length = count long b.val.length := by simpa using congrArg List.length hl
    refine spec_mono (labels_bytes p ev (by omega)) fun r hr => Rust.bytes_injective (hr.trans ?_)
    rw [← List.flatMap_map (f := fun y : keys.Label => y.val) (g := bytes), hl, hv, List.flatMap_map]
    simp only [Rust.bytes_take, Rust.bytes_drop, take_chunks, List.take_append_drop]
theorem rotation_read {P : core.result.Result vole.proof.Proof error.Error → Prop} (b : Slice U8)
    (h : ∀ e ≤ 5, (∀ e' ≤ 5, b.val.length = span long e' → e' = e) → ∀ s : vole.proof.Shape, s.witness_bits.val = 2 * stringBits long ∧
      s.pads.val = 24 * (2 * (15 + e) + 21) → spec (vole.proof.Proof.from_bytes s b) P) :
    spec (rotation.RotationProof.from_bytes (size long) b) P := by
  simp only [rotation.RotationProof.from_bytes, global_simps]
  refine spec_bind (search_spec b) fun n ⟨e, he, hn, one⟩ => spec_bind (shape_spec n (by omega)) fun s hs =>
    spec_bind (h e he one s (hn ▸ hs)) ?_
  rintro (p | e) hr <;> simp only [try_run, bind_tc_ok] <;> exact (spec_ok _).2 hr
theorem rotation_rewrites (g : Table cap) (h : Builds long) :
    Rewrites (rotation.RotationProof.from_bytes (size long)) rotation.RotationProof.to_bytes := fun b =>
  rotation_read b fun e he _ s hs => rewrite (shard_numbered h g he) s ⟨hs.1, hs.2.trans (pads_sz h e).symm⟩ b
theorem pair_pub (s c) : Pub.pair (val g (pub s c)) = (s % 2 ^ 128, num320 c) := by
  have := Nat.bodd_add_div2 s
  simp only [pub, val_bind, val_pure]
  refine Prod.ext ?_ rfl
  show 2 * (s / 2 % 2 ^ 127) + s.bodd.toNat = s % 2 ^ 128
  rw [Nat.div2_val] at this; have := Bool.toNat_le s.bodd; omega
variable [X : Ext] (hX : Computes X g)
include hX
theorem pub_rewrites (b : Slice U8) :
    keys.PublicKey.from_bytes (size long) b ⦃ r => ∀ pk, r = .Ok pk → pk.to_bytes ⦃ v => v.val = b.val ⦄ ⦄ :=
  spec_mono (read_pub hX b) <| by
    rintro _ h pk rfl
    obtain ⟨p, e, h⟩ := h
    refine spec_mono (write_pub h) fun v hv => Rust.bytes_injective (hv.trans ?_)
    generalize bytes b.val = c at e
    rw [readPub] at e
    split at e
    · next l =>
      cases (val_map ..).symm.trans e
      have a := le_number (c.take 16); have a' := le_number (c.drop 16)
      rw [List.length_take, l] at a; rw [List.length_drop, l] at a'
      rw [writePub, pair_pub, num320_el, le_mod 16, le_mod 40]
      exact (congrArg₂ _ a a').trans (List.take_append_drop ..)
    · cases e
theorem secret_rewrites : Rewrites (keys.SecretKey.from_bytes (size long)) keys.SecretKey.to_bytes := fun b =>
  spec_mono (read_secret hX b) <| by
    rintro _ h sk rfl
    obtain ⟨k, e, h⟩ := h
    refine spec_mono (write_secret h) fun v hv => Rust.bytes_injective (hv.trans ?_)
    generalize bytes b.val = c at e
    rw [readSecret] at e
    split at e
    · next l =>
      cases (val_map ..).symm.trans e
      have := keyBits_eq long
      have a := le_number (c.take (keyBits long / 8)); have a' := le_number (c.drop (keyBits long / 8))
      have lt := number_lt (c.take (keyBits long / 8))
      rw [List.length_take, l, min_eq_left (by omega)] at a lt; rw [List.length_drop, l, Nat.add_sub_cancel_left] at a'
      simp only [secret, val_bind, val_map, pair_pub]
      rw [le_mod 16, ← bits_take, a']
      refine (congrArg (le _ · ++ _) ((numb_bits Fin.val_injective (n := keyBits long) (fun i h => ⟨⟨i, h⟩, rfl⟩) Fin.isLt).trans
        (Nat.mod_eq_of_lt (lt.trans_eq (by congr 1; omega))))).trans ?_
      rw [a, List.take_append_drop]
    · cases e
end VrfRefine.Rotatable
