import VrfRefine.AsconVrf.Proof.Draft
import VrfRefine.AsconVrf.Proof.Verify
import VrfRefine.AsconVrf.Proof.LinesProve
/-! # The prover -/
noncomputable section
namespace VrfRefine.AsconVrf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog)
open Vrf.Math (bit Gf)
open Cipher (Blk Dg num mno)
open Vrf.Symmetric.AsconVrf (Wit wire St Block high quad)
open VrfRefine.Primitives (el)
open Gadget Shape
open lean lean.prover
variable {s : Size} {H : Tables s} {p : lean.params.Params}
theorem tab_coins (σ δ) : tab H (.inl (.coins σ δ)) = shake H .coins (str σ ++ str δ) := rfl
attribute [local irreducible] val

theorem tops_spec (hp : size p = s) (c : Slice U128) (δ : U128) {a : ℕ → Blk} (hl : 20 ≤ c.val.length) (h : ∀ i < 20, blk c.val[i]! = a i) :
    tops p c δ ⦃ v => TopsIs s v.val (fun i => a i) (blk δ) ⦄ := by
  unfold tops tops_loop
  obtain ⟨-, b, -⟩ := s.bounds Unit
  have := usize_big
  step as ⟨n, hn⟩
  refine spec_mono (push_loop _ (fun j (y : Array U128 2#usize) => blk y.val[0]! = a j ∧ blk y.val[1]! = a j + blk δ) _ _
    (by rw [new_val]; simp; omega) ?_ ?_) ?_
  · intro i it it' x hi e hx
    simp only [tops_loop.body, e, bind_tc_ok]
    step*
    rw [VrfRefine.AsconVrf.Fn.bang] at b_post b1_post
    have := h i.val (by omega)
    refine ⟨_, _, ?_, ?_, rfl, tops1_post⟩
    · exact (congrArg blk b_post).trans this
    · show blk b2 = _
      rw [b2_post, blk_xor, b1_post, this]
  · intro it it' x e
    simp [tops_loop.body, e]
  · rintro r ⟨l, e, a, q⟩
    rw [new_val, List.nil_append] at e
    rw [e]; exact ⟨a.trans hn, fun i => q i (by rw [hn]; exact i.2)⟩
theorem fixAt_injective : Function.Injective (fixAt s) := by
  rintro ⟨⟨i, _⟩, k⟩ ⟨⟨j, _⟩, l⟩ h
  simp only [fixAt] at h
  obtain rfl : i = j := Fin.ext (by omega)
  obtain rfl : k = l := Fin.ext (by omega)
  rfl
theorem corrections_spec (v : alloc.vec.Vec U8) (l : Slice vole.Share) (w) {r x} (h : TotalsIs s l.val r) (hw : WitIs w x)
    (hv : v.val.length ≤ 40) : store_corrections v l w ⦃ y => bytes y.val = bytes v.val ++
      put (89 * s.τ) (fixAt s) (Function.uncurry fun i k => x (.inr k) + (r i).1 (.inr k)) ⦄ := by
  unfold store_corrections store_corrections_loop
  obtain ⟨-, b, -⟩ := s.bounds Unit
  have := usize_big
  refine index_loop _ (fun n (y : alloc.vec.Vec U8) => ∃ z, bytes y.val = bytes v.val ++ z ∧ z.length = 89 * n ∧
    ∀ (i : Fin s.τ) (k : Fin 712), i < n → bitAt z (712 * i + k) = x (.inr k) + (r i).1 (.inr k)) _ _ _ _ (by simp)
    ⟨[], by simp, by simp, by simp⟩ ?_ ?_
  · rintro i it it' y hi e ⟨z, z1, z2, z3⟩
    simp only [store_corrections_loop.body, e, bind_tc_ok]
    have li : i.val < s.τ := by simpa [h.1] using hi
    have : y.val.length = v.val.length + 89 * i.val := by simpa [z2] using congrArg List.length z1
    step as ⟨t, ht⟩
    step as ⟨c, hc⟩
    have := (h.2 ⟨i, li⟩).1
    rw [← VrfRefine.AsconVrf.Fn.bang (by simpa using hi), ← ht] at this
    refine spec_bind (store_tail_spec c y (this.add hw hc) (by omega)) fun y' hy => (spec_ok _).2
      ⟨_, rfl, z ++ _, by rw [hy, z1, List.append_assoc], by simp [z2]; omega, fun j k l => ?_⟩
    rw [bitAt_append, z2]
    split
    · exact z3 j k (by omega)
    · obtain rfl : j = ⟨i, li⟩ := Fin.ext (by simp only; omega)
      rw [show 712 * _ + k.val - _ = 8 * 0 + k.val by simp only; omega]
      exact (congrFun (get_str _) k).trans (add_comm ..)
  · rintro it it' y e ⟨z, z1, z2, z3⟩
    simp only [store_corrections_loop.body, e, bind_tc_ok]
    have : l.len.val = s.τ := by simpa using h.1
    rw [this] at z2 z3
    refine (spec_ok _).2 ⟨y, rfl, z1.trans (congrArg _ (eq_put fixAt_injective z2 (fun j _ => z3 j.1.1 j.2 j.1.1.2) fun k l n => ?_))⟩
    exact absurd (Nat.div_add_mod k 712) (n (⟨⟨k / 712, show k / 712 < s.τ by omega⟩, trivial⟩, ⟨k % 712, by omega⟩))
theorem Found.first {h i c} (f : Found H h 0 (2 ^ 32) (some (i, c))) : ∃ x, ChalIs s c x ∧
    valid (H := H) h ⟨i.val, i.hBounds⟩ = some x ∧ ∀ j < (⟨i.val, i.hBounds⟩ : Fin (2 ^ 32)), valid (H := H) h j = none := by
  obtain ⟨a, b⟩ := f
  cases e : valid (H := H) h ⟨i.val, i.hBounds⟩ with
  | none => rw [e] at a; exact a.elim
  | some x => rw [e] at a; exact ⟨x, a, rfl, fun j l => b j (Nat.zero_le _) l⟩
theorem post_bind {α β : Type} {m : Result α} {Q} {k : α → Result β} {post : Result β → Prop} (h : m ⦃ Q ⦄) (f : ∀ x, Q x → post (k x)) :
    post (m >>= k) := by
  obtain ⟨x, rfl, q⟩ := spec_imp_exists h
  rw [bind_tc_ok]; exact f x q
theorem TREES_val : params.Params.MAX_TREES.val = 20 := by unfold params.Params.MAX_TREES; rfl
section
variable [Ext] [C : Computes s H]
/-- The prover runs up to the search for a counter, and from its result to the proof. -/
theorem lean_prove_spec (hp : size p = s) (t : ascon.statement.Statement) (w) {x} (hw : WitIs w x)
    (hx : ∀ k, (PP s).R.high (stmtOf H t) () [((), ())] k (up x Empty.elim) = 0) (post : Result proof.Proof → Prop)
    (no : Found H (thirdOf H (stmtOf H t) x) 0 (2 ^ 32) none → post (fail .panic))
    (yes : ∀ i c (π : proof.Proof), Found H (thirdOf H (stmtOf H t) x) 0 (2 ^ 32) (some (i, c)) → π.params = p → (∀ y, ChalIs s c y →
      bytes π.bytes.val = encode s _ (value t.value, proofOf H (stmtOf H t) x ⟨i.val, i.hBounds⟩ y)) → post (ok π)) :
    post (prove p t w) := by
  unfold prove
  obtain ⟨-, b1, -, b2, -, b3, -⟩ := s.bounds Unit
  have big := usize_big
  have := TREES_val
  set u := stmtOf H t
  simp only [Std.lift, bind_tc_ok]
  refine post_bind (salt_new_spec hp t) fun σ hσ => post_bind (encoded_len_spec hp) fun n _ => ?_
  refine post_bind (extend_spec _ _ (by simp; omega)) fun v1 e1 => post_bind (wit_head_spec w hw) fun δ hδ => ?_
  refine post_bind (block_to_bytes_spec δ) fun a ha => post_bind (o_coins ..) fun k hk => post_bind (o_key256 k) fun c hc => ?_
  have ek : bits 256 k = coinKey H u x := by rw [ha, hδ, ← str_dg, hσ.1] at hk; exact hk.trans (tab_coins ..).symm
  rw [ek] at hc
  refine post_bind MASKS_spec fun m hm => post_bind (Usize.add_spec (by scalar_tac)) fun n2 hn2 => ?_
  refine post_bind (o_stream c _ _ n2 (by omega) hc) fun co hco => ?_
  obtain ⟨c1, c2⟩ := of_map_eq hco
  have c3 : ∀ i < 32, blk co.val[i]! = ctr H (coinKey H u x) i := fun i l => by rw [c2 i (by omega)]; simp [ctr]
  refine post_bind (tops_spec hp _ δ (a := ctr H (coinKey H u x)) (by simp; omega) fun i l => by rw [deref_val]; exact c3 i (by omega)) fun tp htp => ?_
  have htp : TopsIs s tp.deref.val (topsOf H u x) (x ∘ .inl) := by rw [deref_val, ← hδ]; exact htp
  refine post_bind (commit_spec σ hσ hp _ htp) fun ⟨vo, tot⟩ ⟨r1, r2, r3⟩ => ?_
  have r3 : TotalsIs s tot.deref.val fun i => ∑ j, share (seedsOf H u x) (tapesOf H u x) i j := by rw [deref_val]; exact r3
  have l1 : v1.val.length = 40 := by simp [e1]
  refine post_bind (corrections_spec v1 _ w r3 hw l1.le) fun v2 e2 => post_bind (witness_tags_spec hp vo r1) fun ic hic => ?_
  refine post_bind (alloc.vec.Vec.index_RangeFrom_spec co _ (by scalar_tac)) fun mc ⟨m1, m2⟩ => ?_
  refine post_bind (values_spec hp _ mc r3 (u := fun m => ctr H (coinKey H u x) (20 + mno _ m)) (by scalar_tac) fun m => by
    rw [m1, get_drop, this]; exact c3 _ (by have : mno (PP s) m < 12 := mno_lt s _ m; omega)) fun ms hms => ?_
  have hms : MasksIs s ms (masksOf H u x) := hms
  refine post_bind (garble_spec σ hσ hp _ (r := rowsOf H u x) (by rw [deref_val]; exact r1) δ ms hms) fun ⟨mi, gb⟩ ⟨g1, g2⟩ => ?_
  have g2 : MaskBitsIs s gb (garbledOf H u x) := by rw [hδ] at g2; exact g2
  have l2 : v2.val.length = 40 + 89 * s.τ := by simpa [l1] using congrArg List.length e2
  refine post_bind (store_garbled_spec v2 gb g2 (by omega)) fun v3 e3 => ?_
  have e4 : bytes v3.val = sent s _ (value t.value) (fixOf H u x) (garbledOf H u x) := by
    rw [e3, e2, e1, with_capacity_val, List.nil_append, to_slice_val, sent, value, block_blockAt (by simp), List.take_of_length_le (by simp)]
    rfl
  have l3 : v3.val.length = 40 + 89 * s.τ + 468 := by simpa [l2] using congrArg List.length e3
  refine post_bind (first_message_hash σ hσ _ _ r2 (by rw [text, deref_val]; exact e4)) fun h1 f1 => ?_
  have f1 : bits 256 h1 = firstOf H u x := f1 u.name (y_stmt ..)
  have hv : TagsIs s ic.deref.val mi (crossOf H u x) := by rw [deref_val]; exact tagsIs hic g1
  have hu : ∀ k, (slopesOf H u x).1 (.inl k) = algebraMap F2 _ (x k) := fun _ => rfl
  have hy : ∀ m, el ms.val[mno (PP s) (.inl m)]! = (slopesOf H u x).2 m := fun m => hms (.inl m)
  refine post_bind (lines_prove_spec (H := H) h1 w _ ms mi hw hu hy hv u) fun li ⟨a1, a2⟩ => ?_
  rw [f1] at a1 a2
  refine post_bind (second_message_hash (H := H) h1 li a1 a2) fun h2 f2 => post_bind (constraints_new_spec t) fun rc hrc => ?_
  have f2 : bits 256 h2 = secondOf H u x := by rw [f1] at f2; exact f2
  refine post_bind (degree_prove_spec (H := H) h2 rc w _ ms mi hrc hw hu hy hv [((), ())] hx) fun po ⟨p1, p2⟩ => ?_
  rw [f2] at p1 p2
  refine post_bind (third_message_hash (H := H) hp h2 po p1) fun z hz => ?_
  rw [f2, p2] at hz
  rw [transcript.Puzzle.solve, bind_assoc]
  refine post_bind (solve_loop_spec z hz) fun r hr => ?_
  rcases r with _ | ⟨i, c⟩
  · simp only [core.option.Option.expect, Result.ofOption, bind_tc_fail]; exact no hr
  obtain ⟨y, hy, -⟩ := hr.first
  simp only [core.option.Option.expect, Result.ofOption, bind_tc_ok]
  refine post_bind (store_elements_spec v3 _ (by rw [to_slice_val]; exact a1) (by omega)) fun v4 e5 => ?_
  have l4 : v4.val.length = v3.val.length + 64 := by simpa using congrArg List.length e5
  refine post_bind (store_elements_spec v4 _ (by rw [to_slice_val]; exact p1) (by omega)) fun v5 e6 => ?_
  have l5 : v5.val.length = v4.val.length + 128 := by simpa using congrArg List.length e6
  refine post_bind (vole_open_spec σ hσ hp _ c v5 htp hy (by omega)) fun v6 e7 => ?_
  have l6 : v6.val.length = v5.val.length + 16 * s.b + s.c * s.τ := by simpa [add_assoc] using congrArg List.length e7
  have : s.c * s.τ ≤ 19 * 14 := Nat.mul_le_mul b3 b1
  refine post_bind (challenge_bits_spec' c) fun c' ec => post_bind (challenge_bytes_spec hp) fun nb hnb => ?_
  refine post_bind (store_spec v6 c' nb (by omega) (by omega)) fun v7 e8 => ?_
  have l7 : v7.val.length = v6.val.length + nb.val := by simpa using congrArg List.length e8
  refine post_bind (store_spec v7 _ _ (by simp) (by simp; omega)) fun v8 e9 => yes i c _ hr rfl fun y' hy' => ?_
  obtain rfl : y = y' := (hy.eq_iff hy').1 rfl
  rw [e9, e8, e7, e6, e5, e4, hnb, ec, pack_chal hy, show (UScalar.cast .U128 i).val = i.val by simp]
  rfl
end
theorem prove_cases (p) [Ext] (H : Tables (size p)) [Computes (size p) H] {b k} (x) (e : vrf.SecretKey.from_bytes b = ok k) :
    let r := (val H ((model (size p)).prove (pub k.public_key _) (secret k.key) x ())).1.1
    (r = none ∧ k.prove p x = fail .panic) ∨ ∃ π y q, r = some (encode _ _ π) ∧ k.prove p x = ok (y, q) ∧ k.evaluate x = ok y ∧
      q.params = p ∧ bytes q.bytes.val = encode (size p) (Slice U8) π ∧ π.2.later.c ≠ 0 := by
  obtain ⟨t, et, e1, e2, hv⟩ := spec_imp_exists (statement_evaluate_spec (H := H) k.public_key x k.key)
  obtain ⟨w, ew, hw⟩ := spec_imp_exists (witness_spec (H := H) t k.key)
  obtain ⟨o, eo, -⟩ := spec_imp_exists (output_spec (H := H) t)
  have es : stmt H k.public_key x (value t.value) = stmtOf H t := by rw [stmtOf, e1, e2]
  have good : AsconVrf.Valid (stmtOf H t) (secret k.key) := ⟨es ▸ opens_of_generated e .., (y_stmt ..).trans hv⟩
  have holds := ((AsconVrf.constraints (Slice U8) (Gf 128)).2.2.2 (stmtOf H t) ((), fun _ _ => ())
    (AsconVrf.witness (stmtOf H t) (secret k.key))).2
    ⟨(AsconVrf.keyOf_witness (stmtOf H t) (secret k.key)).symm ▸ good,
      congrArg _ (AsconVrf.keyOf_witness (stmtOf H t) (secret k.key)).symm⟩
  have ev : k.evaluate x = ok o := by simp only [vrf.SecretKey.evaluate, et, eo, bind_tc_ok]
  rw [val_model_prove _ x _ (value t.value) (es ▸ hv), es]
  simp only [vrf.SecretKey.prove, et, ew, eo, bind_tc_ok]
  have m := val_prove H (stmtOf H t) (AsconVrf.witness (stmtOf H t) (secret k.key))
  generalize val _ ((OO (size p)).prove _ _) = r at m ⊢
  have := lean_prove_spec (H := H) rfl t w hw ((holds Empty.elim).2 [()] rfl) (fun z => (r = none ∧ z = fail .panic) ∨
    ∃ π q, r = some π ∧ z = ok q ∧ q.params = p ∧ bytes q.bytes.val = encode (size p) (Slice U8) (value t.value, π) ∧ π.later.c ≠ 0)
    (fun f => .inl ⟨m.1 fun j => f j (Nat.zero_le _) j.2, rfl⟩) fun i c π f h1 h2 =>
      let ⟨y, a1, a2, a3⟩ := f.first; .inr ⟨_, π, m.2 _ y a2 a3, rfl, h1, h2 y a1, (valid_iff.1 a2).2⟩
  rcases this with ⟨rfl, e⟩ | ⟨π, q, rfl, e, h1, h2, h3⟩
  · exact .inl ⟨rfl, by rw [e, bind_tc_fail]⟩
  · exact .inr ⟨(_, π), o, q, rfl, by rw [e, bind_tc_ok], ev, h1, h2, h3⟩
theorem proves : Proves := fun p H _ b k x e => by
  rcases prove_cases p H x e with ⟨a, c⟩ | ⟨π, y, q, a, c, h1, h2, h3, -⟩ <;> rw [a]
  · exact c
  · simp only [c]; exact (spec_ok _).2 ⟨h1, h2, h3⟩
theorem reparses : Reparses := fun p H _ b k x y q e c => by
  have z : k.prove p x ⦃ r => r = (y, q) ⦄ := c ▸ (spec_ok _).2 rfl
  rcases prove_cases p H x e with ⟨-, c'⟩ | ⟨π, y', q', -, c', -, h2, h3, h4⟩ <;> rw [c'] at z
  · simp at z
  cases (spec_ok _).1 z
  have d : decode (size p) _ (text q.bytes.deref) = some π := by rw [text, deref_val, h3, decode_encode]
  obtain ⟨r, e, h⟩ := spec_imp_exists (parses p q.bytes.deref)
  rcases r with π' | _ | _ | _
  · rw [e]; congr 2
    cases π'; cases q
    simp only [proof.Proof.mk.injEq] at h h2 ⊢
    exact ⟨h.1.trans h2.symm, alloc.vec.Vec.ext _ _ (by simpa using h.2.1)⟩
  · refine absurd (UScalar.eq_of_val_eq ?_) h.2.2
    rw [h.1, h.2.1, ← length_encode _ _ π, ← h3]; simp
  · exact absurd (h.2 π d) h4
  · exact h.elim
end VrfRefine.AsconVrf
