import VrfRefine.AsconRingHash.Proof.Strings
import VrfRefine.AsconRingHash.Proof.Orders
/-! # Distinct uses give distinct strings -/
noncomputable section
namespace VrfRefine.AsconRingHash
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math VrfRefine.AsconRing
open Common (Bytes)
open Refine.Mldsa (read)

theorem flat_eq {α : Type} {g g' : α → Bytes} (hl : ∀ a, (g a).length = (g' a).length) {l : List α} (h : l.flatMap g = l.flatMap g') :
    ∀ a ∈ l, g a = g' a := by
  induction l with
  | nil => nofun
  | cons a l ih =>
    have := List.append_inj h (hl a)
    exact List.forall_mem_cons.2 ⟨this.1, ih this.2⟩
theorem flat_ofFn {α : Type} {g : α → Bytes} {n k} (hl : ∀ a, (g a).length = n) {a b : Fin k → α}
    (h : (List.ofFn a).flatMap g = (List.ofFn b).flatMap g) (i) : g (a i) = g (b i) := by
  rw [List.ofFn_eq_map, List.ofFn_eq_map, List.flatMap_map, List.flatMap_map] at h
  exact flat_eq (fun _ => (hl _).trans (hl _).symm) h i (List.mem_finRange i)
theorem flat_length {α : Type} {g : α → Bytes} {n} (hl : ∀ a, (g a).length = n) (l : List α) : (l.flatMap g).length = l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, hl, List.length_cons]; ring
theorem enc_length {n} (x : BitVec n) : (enc x).length = n / 8 := Rust.le_length ..
theorem enc_inj {n} {x y : BitVec (8 * n)} (h : enc x = enc y) : x = y := by
  rw [enc, enc, Nat.mul_div_cancel_left n (by decide)] at h
  exact BitVec.eq_of_toNat_eq (le_inj x.isLt y.isLt h)
theorem pack_length {ι : Type} (n) (p : ι → ℕ) (x) : (pack n p x).length = n := Rust.le_length ..
theorem block_inj : Function.Injective fun p : Fin 5 × ZMod 64 => 64 * p.1.val + p.2.val := fun a b h =>
  have := radix a.2.val_lt b.2.val_lt h
  Prod.ext (Fin.ext this.1) (ZMod.val_injective 64 this.2)
theorem block_lt (p : Fin 5 × ZMod 64) : 64 * p.1.val + p.2.val < 8 * 40 := by have := p.1.2; have := p.2.val_lt; omega
theorem ofBlock_inj {v w : Block} (h : ofBlock v = ofBlock w) : v = w :=
  funext₂ fun i j => congrFun (pack_inj block_inj block_lt h) (i, j)
theorem field_inj {a b : Gf 128} (h : le 16 a.word = le 16 b.word) : a = b := Gf.word_injective (le_inj a.word_lt b.word_lt h)
theorem ofField_inj {n} {a b : Fin n → Gf 128} (h : ofField a = ofField b) : a = b :=
  funext fun i => field_inj (flat_ofFn (fun _ => Rust.le_length ..) h i)
theorem ofField_length {n} (a : Fin n → Gf 128) : (ofField a).length = n * 16 := by
  rw [ofField, flat_length fun _ => Rust.le_length .., List.length_ofFn]
theorem head_inj {d d' i i' h h'} {r r' : Bytes} (hi : i < 2 ^ 56) (hi' : i' < 2 ^ 56) (e : head d i h ++ r = head d' i' h' ++ r') :
    i = i' ∧ h = h' ∧ r = r' := by
  obtain ⟨e, hr⟩ := List.append_inj e (by simp [head, enc_length])
  obtain ⟨a, b⟩ := List.append_inj e (by simp)
  exact ⟨le_inj (n := 7) hi hi' (List.cons.inj a).2, enc_inj (n := 32) b, hr⟩
theorem digests_inj {d d' : Fin 8 → Dig} (h : (List.range 4).flatMap (fun k => (List.ofFn d).flatMap fun x => le 8 (x.toNat >>> (64 * k))) =
    (List.range 4).flatMap fun k => (List.ofFn d').flatMap fun x => le 8 (x.toNat >>> (64 * k))) : d = d' :=
  funext fun j => BitVec.eq_of_getLsbD_eq fun t ht => by
    have := flat_eq (fun _ => by simp only [flat_length fun _ => Rust.le_length .., List.length_ofFn]) h (t / 64) (List.mem_range.2 (by omega))
    have := le_bits (flat_ofFn (fun _ => Rust.le_length ..) this j) (t % 64) (by omega)
    rwa [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.div_add_mod] at this
def Use.tag : Use → ℕ
  | .statement .. => 0 | .first .. => 1 | .second .. => 2 | .third .. => 3 | .grind .. => 4 | .point none => 5 | .point _ => 6
  | .output .. => 7 | .ring _ => 8 | .seed .. => 9 | .lane .. => 10 | .label .. => 11 | .challenge false .. => 12 | .challenge .. => 13
theorem tag_eq (x : Use) : x.string.head?.map Fin.val = some x.tag := by
  rcases x with _ | _ | _ | _ | _ | ⟨_ | _⟩ | _ | _ | _ | _ | _ | ⟨_ | _⟩ <;> rfl
theorem suite_inj {u u' : ascon_ring_vrf.params.Suite} (h : [1024, 0, if u = .Aes then 0 else 1, 9, 11, 121, 9, 106].flatMap (le 4) =
    [1024, 0, if u' = .Aes then 0 else 1, 9, 11, 121, 9, 106].flatMap (le 4)) : u = u' := by
  cases u <;> cases u' <;> first | rfl | (simp only [reduceCtorEq, if_true, if_false] at h; exact absurd h (by decide +kernel))
theorem string_inj : Function.Injective Use.string := fun x y h => by
  have t : x.tag = y.tag := Option.some.inj ((tag_eq x).symm.trans (h ▸ tag_eq y))
  rcases x with ⟨u, d, x, m, v, r⟩ | ⟨σ, d, c, γ⟩ | ⟨σ, α, β⟩ | ⟨σ, a, c⟩ | ⟨σ, c⟩ | ⟨_ | x⟩ | ⟨x, v⟩ | R | ⟨σ, p, s⟩ | ⟨j, σ, l⟩ | ⟨σ, e, l⟩ |
    ⟨_ | _, j, σ⟩ <;>
  rcases y with ⟨u', d', x', m', v', r'⟩ | ⟨σ', d', c', γ'⟩ | ⟨σ', α', β'⟩ | ⟨σ', a', c'⟩ | ⟨σ', c'⟩ | ⟨_ | x'⟩ | ⟨x', v'⟩ | R' | ⟨σ', p', s'⟩ |
    ⟨j', σ', l'⟩ | ⟨σ', e', l'⟩ | ⟨_ | _, j', σ'⟩ <;> simp only [Use.tag, Nat.reduceEqDiff] at t
  all_goals simp only [Use.string, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
  · obtain ⟨h0, h⟩ := List.append_inj h (by simp)
    obtain ⟨h1, h⟩ := List.append_inj h (by simp only [enc_length])
    obtain ⟨h2, h⟩ := List.append_inj h (by simp only [ofBlock, pack_length])
    obtain ⟨h3, h⟩ := List.append_inj h (by simp only [enc_length])
    obtain ⟨h4, h⟩ := List.append_inj h (by simp only [Rust.le_length])
    obtain ⟨h5, h⟩ := List.append_inj h (le_inj (n := 8) x.2 x'.2 h4)
    rw [suite_inj h0, enc_inj (n := 32) h1, ofBlock_inj h2, enc_inj (n := 16) h3, Subtype.ext h5, h]
  · obtain ⟨h0, h⟩ := List.append_inj h (by simp only [enc_length])
    obtain ⟨h, h3⟩ := List.append_inj' (by simpa only [← List.append_assoc] using h) (by simp only [pack_length])
    obtain ⟨h1, h2⟩ := List.append_inj' h (by simp only [pack_length])
    have h2 := pack_inj (fun a b e => have := radix (wire_lt _) (wire_lt _) e
      Prod.ext (Subtype.ext (Fin.ext this.1)) (wire_inj this.2))
      (fun p => by have := wire_lt p.2; have : p.1.1.val < 11 := p.1.1.2; omega) h2
    have h3 := pack_inj (fun a b e => have := radix (mask_lt _) (mask_lt _) e; Prod.ext (index_inj this.1) (mask_inj this.2))
      (fun p => by have := mask_lt p.2; have := index_lt p.1; omega) h3
    rw [enc_inj (n := 32) h0, digests_inj h1, show γ = γ' from funext₂ fun e m => congrFun h3 (e, m),
      show c = c' from Prod.ext (funext₂ fun i w => congrFun h2 (i, w)) (funext₂ fun _ p => (p.2 trivial).elim)]
  · obtain ⟨h0, h⟩ := List.append_inj h (by simp only [enc_length])
    obtain ⟨h1, h⟩ := List.append_inj h (by simp only [ofField_length])
    rw [enc_inj (n := 32) h0, ofField_inj h1, ofField_inj h]
  · obtain ⟨h0, h⟩ := List.append_inj h (by simp only [enc_length])
    obtain ⟨h1, h⟩ := List.append_inj h (by simp only [ofField_length])
    rw [enc_inj (n := 32) h0, field_inj h, show a = a' from funext fun k => by simpa using congrFun (ofField_inj h1) k.rev]
  · obtain ⟨h0, rfl, -⟩ := head_inj (c.2.trans (by decide)) (c'.2.trans (by decide)) (congrArg (· ++ []) h)
    rw [Fin.ext h0]
  · rfl
  · rw [Subtype.ext h]
  · obtain ⟨h0, h⟩ := List.append_inj h (by simp only [ofBlock, pack_length])
    rw [ofBlock_inj h0, Subtype.ext h]
  · rw [show R = R' from funext fun i => ofBlock_inj (flat_ofFn (fun _ => pack_length ..) h i)]
  · obtain ⟨h0, rfl, h1⟩ := head_inj (p.2.trans (by decide)) (p'.2.trans (by decide)) h
    rw [Fin.ext h0, enc_inj (n := 16) h1]
  · obtain ⟨h0, rfl, h1⟩ := head_inj (j.2.trans (by decide)) (j'.2.trans (by decide)) h
    rw [Fin.ext h0, show l = l' from funext fun i => enc_inj (n := 8) (flat_ofFn enc_length h1 i)]
  · obtain ⟨h0, rfl, h1⟩ := head_inj ((index_lt e).trans (by decide)) ((index_lt e').trans (by decide)) h
    rw [index_inj h0, pack_inj wire_inj (fun w => (wire_lt w).trans (by decide)) h1]
  all_goals
    obtain ⟨h0, rfl, -⟩ := head_inj (j.2.trans (by decide)) (j'.2.trans (by decide)) (congrArg (· ++ []) h)
    rw [Fin.ext h0]
end VrfRefine.AsconRingHash
