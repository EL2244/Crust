import VrfRefine.Rotatable.Proof.Field
/-! # Loops that append, and loops that add up -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats)
open Common (Bytes)
open Rust ControlFlow Aeneas.Std.WP

theorem append_loop {T α : Type} (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (abs : T → α) (f : ℕ → α) (Q : T → Prop) (n : Usize) (s : alloc.vec.Vec T)
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec T), i.val < n.val → nextOf it = ok (some i, it') →
      x.val.length = s.val.length + i.val →
      body (it, x) ⦃ r => ∃ x' v, r = cont (it', x') ∧ x'.val = x.val ++ [v] ∧ abs v = f i.val ∧ Q v ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => ∃ l, r.val = s.val ++ l ∧ l.map abs = (List.range n.val).map f ∧ ∀ a ∈ l, Q a ⦄ := by
  refine index_loop body (fun k x => ∃ l, x.val = s.val ++ l ∧ l.map abs = (List.range k).map f ∧ ∀ a ∈ l, Q a) _ _ n s
    (by simp) ⟨[], by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨l, h1, h2, h3⟩
    refine spec_mono (hs i it it' x hi e (by simpa [h1] using congrArg List.length h2)) ?_
    rintro _ ⟨x', v, rfl, e1, e2, e3⟩
    refine ⟨_, rfl, l ++ [v], by simp [e1, h1], by simp [h2, e2, List.range_succ], fun a m => ?_⟩
    rcases List.mem_append.1 m with m | m
    exacts [h3 a m, List.mem_singleton.1 m ▸ e3]
  · exact fun it it' x e h => spec_mono (hd it it' x e) fun _ e => ⟨x, e, h⟩
theorem sum_loop {σ M : Type} [AddCommMonoid M] (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (abs : σ → M) (f : ℕ → M)
    (J : σ → Prop) (n : Usize) (s : σ) (h0 : J s)
    (hs : ∀ (i : Usize) it it' x, i.val < n.val → nextOf it = ok (some i, it') → J x →
      body (it, x) ⦃ r => ∃ x', r = cont (it', x') ∧ abs x' = abs x + f i.val ∧ J x' ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => abs r = abs s + ∑ i ∈ Finset.range n.val, f i ∧ J r ⦄ := by
  refine index_loop body (fun k x => abs x = abs s + ∑ i ∈ Finset.range k, f i ∧ J x) _ _ n s (by simp) ⟨by simp, h0⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    refine spec_mono (hs i it it' x hi e h2) ?_
    rintro _ ⟨x', rfl, e1, e2⟩
    exact ⟨_, rfl, by rw [e1, h1, Finset.sum_range_succ, add_assoc], e2⟩
  · exact fun it it' x e h => spec_mono (hd it it' x e) fun _ e => ⟨x, e, h⟩
theorem map_range_get {T α : Type} [Inhabited T] {l : List T} {abs : T → α} {f : ℕ → α} {n : ℕ}
    (h : l.map abs = (List.range n).map f) : l.length = n ∧ ∀ i < n, abs l[i]! = f i := by
  have len : l.length = n := by simpa using congrArg List.length h
  refine ⟨len, fun i hi => ?_⟩
  have := congrArg (·[i]?) h
  simpa [hi, len, getElem!_pos l i (by omega)] using this
theorem map_range_of_get {T α : Type} [Inhabited T] {l : List T} {abs : T → α} {f : ℕ → α} {n : ℕ}
    (len : l.length = n) (h : ∀ i < n, abs l[i]! = f i) : l.map abs = (List.range n).map f :=
  List.ext_getElem (by simpa) fun i a _ => by
    have : i < l.length := by simpa using a
    simpa [getElem!_pos l i this] using h i (by omega)
theorem replicate_get {T : Type} [Inhabited T] (n : ℕ) (a : T) (i : ℕ) (h : i < n) : (List.replicate n a)[i]! = a := by simp [h]
theorem replicate_none {T : Type} (n i : ℕ) : (List.replicate n (none : Option T))[i]! = none := by
  by_cases i < n <;> simp [*]; rfl
@[simp] theorem slice_val {T : Type} (v : alloc.vec.Vec T) : v.slice.val = v.val := rfl
theorem clone_words (v : alloc.vec.Vec U64) : alloc.vec.CloneVec.clone core.clone.CloneU64 v = ok v := by
  obtain ⟨s, e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU64.clone) (s := v.slice) fun _ _ => rfl)
  simp only [alloc.vec.CloneVec.clone, e, bind_tc_ok]
theorem val_H {cap : ℕ} (g : Table cap) (n : ℕ) (z : Pt) : val g (H n z) = out g z 0 n := by simp [H, out, Bytes.field]
theorem field_out {cap : ℕ} (g : Table cap) (z : Pt) (n b m : ℕ) (h : b + m ≤ n) : Bytes.field (out g z 0 n) b m = out g z b m := by
  rw [out, field_field _ _ _ _ _ h, zero_add, out]
theorem word_field (n x a : ℕ) : word n (x / 2 ^ a) = word n (Bytes.field x a n) := Fin.ext (Nat.mod_mod ..).symm
end VrfRefine.Rotatable
