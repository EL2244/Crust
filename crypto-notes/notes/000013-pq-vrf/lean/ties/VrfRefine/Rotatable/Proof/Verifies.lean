import VrfRefine.Rotatable.Proof.Direct
import VrfRefine.Rotatable.Proof.Vole
/-! # The verifiers of direct proofs -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats index_loop)
open Common (Bytes)
variable {cap : ℕ} {g : Table cap} {long : Bool}

theorem lookup_length (g : Table cap) {n : ℕ} (b : Bool) (hn : n ≤ 65536) :
    (lookup (cap := cap) long n b).length = stringBits long / 8 * 11 + 2744 + 440 * n := by
  have := stringBits_le long
  rw [length_eq (numbered (g := g) b hn)]
  show (1 * stringBits long + n * 320) / 8 * 11 + 55 * 0 + 2744 = _
  omega
theorem verify_length {T R' J W : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists K (Empty ⊕ T) R' J W z} (F : Form cap L) (s)
    {b : Bytes} (h : b.length ≠ F.length) : val g (F.verify s b) = false := by
  rw [Form.verify, Form.decode, if_neg fun c => h c.1]; rfl
theorem checked_spec {α β : Type} {parse : Result (core.result.Result α error.Error)} {check : α → Result (core.result.Result β error.Error)}
    {P : core.result.Result α error.Error → Prop} {Q : Option β → Prop} (h : spec parse P) (err : ∀ e, P (.Err e) → Q none)
    (yes : ∀ π, P (.Ok π) → spec (check π) fun r => Q (opt r)) : spec (checked parse check) Q := by
  refine spec_bind h ?_
  rintro (π | e) hr
  · exact spec_bind (yes π hr) fun r h => (spec_ok _).2 h
  · exact (spec_ok _).2 (err e hr)
theorem key_proof_spec {P : core.result.Result vole.proof.Proof error.Error → Prop} (π : Slice U8)
    (h : ∀ s : vole.proof.Shape, s.witness_bits.val = 1 * stringBits long + 0 * 320 ∧ s.pads.val = 0 →
      spec (vole.proof.Proof.from_bytes s π) P) : spec (direct.KeyProof.from_bytes (size long) π) P := by
  unfold direct.KeyProof.from_bytes
  refine spec_bind (direct_shape_spec 0#usize (by simp)) fun s hs => spec_bind (h s hs) ?_
  rintro (p | e) hr <;> simp only [try_run, bind_tc_ok] <;> exact (spec_ok _).2 hr
/-- The number of labels that a length gives. -/
def count (long : Bool) (len : ℕ) : ℕ := (len - (stringBits long / 8 * 11 + 2744)) / 480
theorem direct_proof_spec {P : core.result.Result vole.proof.Proof error.Error → Prop} (π : Slice U8)
    (h : ∀ (s : vole.proof.Shape) (b : Slice U8), count long π.val.length ≤ 65536 → b.val = π.val.drop (40 * count long π.val.length) →
      s.witness_bits.val = 1 * stringBits long + count long π.val.length * 320 ∧ s.pads.val = 0 →
      spec (vole.proof.Proof.from_bytes s b) P) : direct.DirectProof.from_bytes (size long) π
    ⦃ r => (opt r).elim (65536 < count long π.val.length ∨ ∃ e, P (.Err e)) fun p => count long π.val.length ≤ 65536 ∧ P (.Ok p.proof) ∧
      p.labels.val.map (·.val) = (List.range (count long π.val.length)).map fun i => (π.val.drop (40 * i)).take 40 ⦄ := by
  have ⟨_, _, _⟩ := stringBits_le long
  have := π.property
  unfold direct.DirectProof.from_bytes keys.Label.BYTES direct.DirectProof.MAX_LABELS
  step as ⟨s0, a0, b0⟩
  step as ⟨base, e0⟩
  step as ⟨s1, a1, b1⟩
  step as ⟨i, e1⟩
  step as ⟨i1, e2⟩
  step as ⟨per, e3, _⟩
  replace e3 : per.val = 480 := by simp at a0 a1; omega
  replace e0 : base.val = stringBits long / 8 * 11 + 2744 := by simp at a0; rw [e0, a0, b0]
  simp only [lift, bind_tc_ok]
  have sat : (core.num.Usize.saturating_sub π.len base).val = π.val.length - base.val := by
    refine (Rust.usize_mk_val _ ?_).trans ?_ <;> simp
    omega
  step as ⟨c, hc⟩
  replace hc : c.val = count long π.val.length := by rw [hc, sat, e3, e0, count]
  have fit : 40 * c.val ≤ π.val.length := by rw [hc, count]; omega
  split
  · exact (spec_ok _).2 (.inl (by scalar_tac))
  have le : c.val ≤ 65536 := by scalar_tac
  step as ⟨s2, a2, b2⟩
  step as ⟨i4, e4⟩
  step as ⟨b, hb, _⟩
  rw [← hc] at h ⊢
  refine spec_bind (h s2 b le (by rw [hb, e4, mul_comm]) ⟨a2, b2⟩) ?_
  rintro (p | e) hr
  · simp only [try_run, bind_tc_ok]
    unfold direct.DirectProof.from_bytes_loop
    refine spec_bind (push_loop _ (fun y : keys.Label => y.val) (fun i => (π.val.drop (40 * i)).take 40) (fun _ => True) _ _ rfl ?_ ?_)
      fun l hl => (spec_ok _).2 ⟨le, hr, hl.1⟩
    · intro j it it' x hj e hx
      simp only [direct.DirectProof.from_bytes_loop.body, e, bind_tc_ok, keys.Label.BYTES]
      step as ⟨k, hk⟩
      step as ⟨y, hy⟩
      step as ⟨o, ho⟩
      exact ⟨_, _, rfl, ho, by rw [hy, hk, mul_comm]⟩
    · intro it it' x e
      simp only [direct.DirectProof.from_bytes_loop.body, e, bind_tc_ok]; rfl
  · simp only [try_run, bind_tc_ok]; exact (spec_ok _).2 (.inr ⟨e, hr⟩)
variable [X : Ext]
theorem verify_labels_spec {T : Type} {I : core.convert.AsRef T (Slice U8)} {f} (hX : Computes X g) (hI : Reads I f) {pk p}
    (h : IsPub g long pk p) (xs : Slice T) (π : direct.DirectProof) {Q : Bool → Prop} (no : xs.val.length ≠ π.labels.val.length → Q false)
    (yes : ∀ (e : xs.val.length = π.labels.val.length) x, IsLookup g long x p (fun i : Fin xs.val.length =>
      (val g (input (f xs.val[i])), lab (π.labels.val[i.val]'(e ▸ i.2)))) →
      vole.verify (direct.Lookup.Insts.Rotatable_vrfVoleRelation FieldRing) x π.proof ⦃ r => Q (opt r).isSome ⦄) :
    direct.PublicKey.verify I pk xs π ⦃ r => Q (opt r).isSome ∧ ∀ y, r = .Ok y → y.val = π.labels.val ⦄ := by
  unfold direct.PublicKey.verify
  dsimp only
  split
  · exact (spec_ok _).2 ⟨no (by scalar_tac), nofun⟩
  have e : xs.val.length = π.labels.val.length := by scalar_tac
  refine spec_bind (lookup_new_spec hX hI h xs _ (by rw [deref_val, e])) fun x hx => ?_
  simp only [deref_val] at hx
  refine spec_bind (yes e x hx) ?_
  rintro (u | e) hr <;> simp only [try_run, bind_tc_ok]
  · exact (spec_ok _).2 ⟨hr, fun y e => by cases e; exact deref_val _⟩
  · exact (spec_ok _).2 ⟨hr, nofun⟩

variable (hX : Computes X g) (hc : 2 ^ 25 ≤ cap)
include hX
theorem read_pub (b : Slice U8) :
    keys.PublicKey.from_bytes (size long) b ⦃ r => Matches (IsPub g long) r (val g (readPub (bytes b.val))) ⦄ := by
  unfold keys.PublicKey.from_bytes keys.PublicKey.BYTES keys.SEED_BYTES readPub
  dsimp only
  split
  · rw [if_neg (by simp; scalar_tac)]; exact (spec_ok _).2 rfl
  have e : b.val.length = 56 := by scalar_tac
  rw [if_pos (by simpa)]
  step as ⟨a, ha⟩
  step as ⟨y, hy⟩
  step as ⟨s, hs⟩
  refine spec_bind (new_pub_spec hX s y) fun pk hp => (spec_ok _).2 ⟨_, ?_, hp.1⟩
  rw [val_map, hs, e320, hy, ha, List.take_of_length_le (l := b.val.drop 16) (by simp; omega), Rust.bytes_drop]
  exact congrArg (fun x => some (val g (pub x _))) (number_part _ 0 16)
omit hX X in
theorem write_pub {pk p} (h : IsPub g long pk p) : keys.PublicKey.to_bytes pk ⦃ b => bytes b.val = writePub p ⦄ := by
  unfold keys.PublicKey.to_bytes keys.SEED_BYTES
  step as ⟨s, back, _, ls, hb⟩
  simp only [lift, bind_tc_ok]
  step as ⟨s2, e2⟩
  step as ⟨s3, back', _, ls', hb'⟩
  step as ⟨a, ha⟩
  step as ⟨s5, e5⟩
  rw [writePub, pair_eq h, ← ha, ← u128_to_le, ← Rust.bytes_append, hb', hb, e5, e2]
  simp [List.setSlice!, List.take_of_length_le]
include hc
theorem verifies_all : Verifies g long where
  readPub := read_pub hX
  writePub _ _ := write_pub
  key pk p π h := by
    have hF := numbered (g := g) (long := long) true (Nat.zero_le _)
    refine checked_spec (key_proof_spec π fun s hs => from_bytes_spec hF s hs π) (fun e he => ?_) fun q hq => ?_
    · exact (verify_length _ _ (by rw [Rust.bytes_length]; exact he)).symm
    · exact verify_spec hX hc hF (implements_key hX hc graded_field h) (by simpa using hq.1) hq.2
  labels T I f xs pk p π hI h := by
    have ⟨_, _, _⟩ := stringBits_le long
    have bad (e : xs.val.length ≤ 65536 → π.val.length - 40 * xs.val.length ≠ stringBits long / 8 * 11 + 2744 + 440 * xs.val.length) :
        val g (verifyLabels long p (fun i : Fin xs.val.length => f xs.val[i]) (bytes π.val)) = none := by
      simp only [verifyLabels, val_bind, val_pure]
      refine if_neg fun c => ?_
      cases c.1.symm.trans (verify_length _ _ (by rw [lookup_length g _ c.2]; simpa using e c.2))
    refine checked_spec (direct_proof_spec (P := fun r => ∀ hn : count long π.val.length ≤ 65536, (opt r).elim
      (π.val.length - 40 * count long π.val.length ≠ (lookup (cap := cap) long (count long π.val.length) false).length) fun q =>
        π.val.length - 40 * count long π.val.length = (lookup (cap := cap) long (count long π.val.length) false).length ∧
        Spells (lookup (cap := cap) long (count long π.val.length) false) q (number ((bytes π.val).drop (40 * count long π.val.length))))
      π fun s b hn hb hs => spec_mono (from_bytes_spec (numbered (g := g) false hn) s hs b) fun r hr _ => by
        simpa only [hb, List.length_drop, Rust.bytes_drop] using hr) (fun e he => ?_) fun q ⟨hn, hq, hl⟩ => ?_
    · rw [bad fun hn c => ?_]; rfl
      have : count long π.val.length = xs.val.length := by rw [count]; omega
      rcases he with he | ⟨_, he⟩
      · omega
      · exact he (by omega) (by rw [lookup_length g _ (by omega), this]; exact c)
    · obtain ⟨len, sp⟩ := hq hn
      have ll : q.labels.val.length = count long π.val.length := by simpa using congrArg List.length hl
      refine spec_mono (verify_labels_spec hX hI h xs q (Q := fun b => (if b then some (q.labels.val.map lab) else none) =
        (val g (verifyLabels long p (fun i : Fin xs.val.length => f xs.val[i]) (bytes π.val))).map List.ofFn) (fun e => ?_)
        fun e x hx => ?_) ?_
      · rw [bad fun hn c => e (by rw [ll, count]; omega)]; rfl
      · have en : count long π.val.length = xs.val.length := by omega
        have lab_eq (i : Fin xs.val.length) : lab (q.labels.val[i.val]'(e ▸ i.2)) = el (number (((bytes π.val).drop (40 * i)).take 40)) := by
          have := List.getElem_of_eq hl (i := i.val) (by simpa using e ▸ i.2)
          simp only [List.getElem_map, List.getElem_range] at this
          rw [lab, this, Rust.bytes_take, Rust.bytes_drop]
        rw [en] at len sp hn
        simp only [lab_eq] at hx
        refine spec_mono (verify_spec hX hc (numbered false hn) (implements_lookup hX hc graded_field hx hn) (by simpa using len) sp)
          fun r hr => ?_
        simp only [verifyLabels, val_bind, val_pure, val_each, ← hr, hn, and_true]
        split
        · exact congrArg some (List.ext_getElem (by simpa using e.symm) fun i a b => by
            simpa using lab_eq ⟨i, by simpa using b⟩)
        · rfl
      · rintro (y | e) ⟨hr, hy⟩
        · rw [← hr, ← hy y rfl]; rfl
        · exact hr
omit hc
theorem refuses_all : Refuses g long where
  key pk p π h := by
    have ⟨_, _, _⟩ := stringBits_le !long
    refine checked_spec (key_proof_spec (P := fun r => ∀ q, r = .Ok q → q.shape.witness_bits.val = stringBits !long) π fun s hs =>
      spec_mono (from_bytes_shape s (by omega) (by omega) (by omega) π) fun r hr q e => by rw [(hr q e).1]; omega)
      (fun _ _ => rfl) fun q hq => ?_
    obtain ⟨s, e, hs⟩ := spec_imp_exists (direct_shape_spec (long := long) 0#usize (by simp))
    refine verify_shape _ _ q (h := s) (by simpa only [direct.Knowledge.Insts.Rotatable_vrfVoleRelation.shape, keys.PublicKey.key_size,
      bind_tc_ok, h.size] using e) fun c => ?_
    have := (hq q rfl).symm.trans (c ▸ hs.1)
    revert this; cases long <;> decide
  labels T I f xs pk p π hI h := by
    have ⟨_, _, _⟩ := stringBits_le !long
    refine checked_spec (direct_proof_spec (P := fun r => ∀ q, r = .Ok q →
      q.shape.witness_bits.val = stringBits (!long) + count (!long) π.val.length * 320) π fun s b hn _ hs =>
      spec_mono (from_bytes_shape s (by omega) (by omega) (by omega) b) fun r hr q e => by rw [(hr q e).1]; omega)
      (fun _ _ => rfl) fun q ⟨hn, hq, hl⟩ => ?_
    have ll : q.labels.val.length = count (!long) π.val.length := by simpa using congrArg List.length hl
    refine spec_mono (verify_labels_spec hX hI h xs q (Q := (· = false)) (fun _ => rfl) fun e x hx => ?_) fun r hr => by
      simpa using hr.1
    have lx := hx.length
    obtain ⟨s, e', hs⟩ := spec_imp_exists (direct_shape_spec (long := long) x.pairs.len (by simp; omega))
    refine spec_mono (verify_shape _ _ q.proof (h := s) (by simpa only [direct.Lookup.Insts.Rotatable_vrfVoleRelation.shape,
      keys.PublicKey.key_size, bind_tc_ok, hx.key.size] using e') fun c => ?_) fun r hr => by rw [hr]; rfl
    have := (hq _ rfl).symm.trans (c ▸ hs.1)
    rw [Rust.vec_len_val, lx, e, ll, one_mul, Nat.add_right_cancel_iff] at this
    revert this; cases long <;> decide
end VrfRefine.Rotatable
