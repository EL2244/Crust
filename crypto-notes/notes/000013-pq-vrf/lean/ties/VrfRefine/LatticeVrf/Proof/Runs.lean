import VrfRefine.LatticeVrf.Proof.Flat
/-! # Loops that run through coefficients with a state -/
noncomputable section
namespace VrfRefine.LatticeVrf.Runs
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
open Aeneas.Std.WP ControlFlow
section
variable {σ α : Type}
/-- The state after the first k steps of F. -/
def after (F : ℕ → StateM σ α) (s : σ) : ℕ → σ
  | 0 => s
  | k + 1 => (F k (after F s k)).2
theorem inOrder_trace {n : ℕ} (f : Fin n → StateM σ α) (st : ℕ → σ) (v : ℕ → α) (h : ∀ i : Fin n, f i (st i) = (v i, st (i + 1))) :
    inOrder n f (st 0) = (fun i : Fin n => v i, st n) := by
  induction n generalizing st v with
  | zero => exact Prod.ext (funext fun i => i.elim0) rfl
  | succ n ih =>
    have := ih (fun i => f i.succ) (fun k => st (k + 1)) (fun k => v (k + 1)) fun i => h i.succ
    have e : f 0 (st 0) = (v 0, st (0 + 1)) := h 0
    simp only [inOrder, Bind.bind, StateT.bind, e, this, pure, StateT.pure]
    exact Prod.ext (funext fun i => Fin.cases rfl (fun _ => rfl) i) rfl
theorem inOrder_after {n : ℕ} (F : ℕ → StateM σ α) (s : σ) :
    inOrder n (fun i => F i) s = (fun i : Fin n => (F i (after F s i)).1, after F s n) :=
  inOrder_trace (fun i => F i) (after F s) (fun k => (F k (after F s k)).1) fun _ => rfl
theorem eachCoef_after {n : ℕ} (F : ℕ → StateM σ ℤ) (s : σ) :
    eachCoef n (fun i k => F (256 * i + k)) s = (Vec.of n fun j => (F j (after F s j)).1, after F s (256 * n)) := by
  refine (inOrder_trace _ (fun i => after F s (256 * i)) (fun i => fun k : Fin 256 => (F (256 * i + k) (after F s (256 * i + k))).1)
    fun i => inOrder_trace (fun k : Fin 256 => F (256 * i + k)) (fun k => after F s (256 * i + k)) (fun k => (F (256 * i + k) (after F s (256 * i + k))).1)
      fun _ => rfl).trans (Prod.ext ?_ rfl)
  funext i; ext u; simp only [Vec.of, Digest.Poly.of_apply, zero_add]
end

theorem degree_val : ring.DEGREE.val = 256 := by simp [ring.DEGREE]
theorem poly_clone (a : Poly) : (core.clone.CloneArray 256#usize core.clone.CloneI32).clone a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI32 a fun _ _ => rfl)
  exact e
theorem zeros_spec (n : Usize) : alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32)
    (Array.repeat 256#usize 0#i32) n ⦃ v => v.val.length = n.val ⦄ :=
  spec_mono (alloc.vec.from_elem_spec _ _ n (poly_clone _)) fun v h => by simp [h.1]
theorem co_get {l : List Poly} {k : ℕ} {i n : Usize} (hi : i.val * 256 + n.val = k) {a : Poly} {x : I32} {h h'} (ha : a = l[i.val]'h)
    (hx : x = a.val[n.val]'h') : x.val = co l k := by
  have : n.val < 256 := by have : a.val.length = 256 := a.property; omega
  rw [co, show k / 256 = i.val by omega, show k % 256 = n.val by omega, getElem!_pos l _ h, ← ha, getElem!_pos a.val _ h', hx]
/-- v' is v with x at coefficient k. -/
def Put (v : List Poly) (k : ℕ) (x : ℤ) (v' : List Poly) : Prop := v'.length = v.length ∧ ∀ j, co v' j = if j = k then x else co v j
theorem put_of {l : List Poly} {k : ℕ} {i n : Usize} (hi : i.val = k / 256) (hn : n.val = k % 256) {a a' : Poly} {x : I32} {h}
    (ha : a = l[i.val]'h) (hx : a' = a.set n x) : Put l k x.val (l.set i.val a') := by
  refine ⟨by simp, fun j => ?_⟩
  rw [← co_set l k (by omega) i n hi hn, getElem!_pos l _ h, ← ha, hx]
/-- A loop that writes coefficient k at turn k. -/
theorem coef_loop {S β : Type} (body : Span × S × alloc.vec.Vec Poly → Result (ControlFlow (Span × S × alloc.vec.Vec Poly) β))
    (n : ℕ) (I : ℕ → S → Prop) (P : ℕ → ℤ → Prop) (post : β → Prop) (b : Usize) (hb : b.val = 256 * n) (s v) (hv : v.val.length = n)
    (h0 : I 0 s)
    (hs : ∀ (k : Usize) it it' s v, k.val < 256 * n → nextOf it = ok (some k, it') → I k.val s → v.val.length = n →
      body (it, s, v) ⦃ r => ∃ s' v' x, r = cont (it', s', v') ∧ Put v.val k.val x v'.val ∧ I (k.val + 1) s' ∧ P k.val x ⦄)
    (hd : ∀ it it' s v, nextOf it = ok (none, it') → I (256 * n) s → v.val.length = n → (∀ j < 256 * n, P j (co v.val j)) →
      body (it, s, v) ⦃ r => ∃ y, r = done y ∧ post y ⦄) : loop body (⟨0#usize, b⟩, s, v) ⦃ post ⦄ := by
  refine index_loop body (fun k x => I k x.1 ∧ x.2.val.length = n ∧ ∀ j < k, P j (co x.2.val j)) _ _ _ _ (by simp)
    ⟨h0, hv, by simp⟩ ?_ ?_
  · rintro k it it' ⟨s, v⟩ hk en ⟨h1, h2, h3⟩
    refine spec_mono (hs k it it' s v (hb ▸ hk) en h1 h2) ?_
    rintro _ ⟨s', v', x, rfl, p, h4, h5⟩
    refine ⟨_, rfl, h4, p.1.trans h2, fun j hj => ?_⟩
    rw [p.2]; split_ifs with e
    exacts [e ▸ h5, h3 j (by omega)]
  · rintro it it' ⟨s, v⟩ en ⟨h1, h2, h3⟩
    exact hd it it' s v en (hb ▸ h1) h2 (hb ▸ h3)
theorem zero_get {j : ℕ} (hj : j < 256) : (Array.repeat 256#usize 0#i32).val[j]! = 0#i32 := by
  rw [Array.repeat_val, getElem!_pos _ _ (by rw [List.length_replicate]; exact hj), List.getElem_replicate]
/-- A loop that writes the 128 low coefficients of a zero element. -/
theorem low_loop {S : Type} (body : Span × S × Poly → Result (ControlFlow (Span × S × Poly) (S × Poly)))
    (I : ℕ → S → Prop) (f : ℕ → ℤ) (B : ℤ) (hB : 0 ≤ B) (s) (h0 : I 0 s)
    (hs : ∀ (k : Usize) it it' s c, k.val < 128 → nextOf it = ok (some k, it') → I k.val s →
      body (it, s, c) ⦃ r => ∃ s' x, r = cont (it', s', c.set k x) ∧ I (k.val + 1) s' ∧ x.val = f k.val ∧ |x.val| ≤ B ⦄)
    (hd : ∀ it it' s c, nextOf it = ok (none, it') → body (it, s, c) ⦃ r => r = done (s, c) ⦄) :
    loop body (⟨0#usize, params.TESTS⟩, s, Array.repeat 256#usize 0#i32)
      ⦃ s' c => I 128 s' ∧ poly c = low (T := cat1.T) (fun j => f j) ∧ In (-B) B c ⦄ := by
  have T : params.TESTS.val = 128 := by simp [params.TESTS]
  refine index_loop body (fun k x => I k x.1 ∧ ∀ j < 256, (x.2.val[j]!).val = (if j < k then f j else 0) ∧ |(x.2.val[j]!).val| ≤ B)
    _ _ _ _ (by simp) ⟨h0, fun j hj => by rw [zero_get hj]; exact ⟨by simp, by simpa⟩⟩ ?_ ?_
  · rintro k it it' ⟨s, c⟩ hk en ⟨h1, h2⟩
    refine spec_mono (hs k it it' s c (T ▸ hk) en h1) ?_
    rintro _ ⟨s', x, rfl, h3, h4, h5⟩
    have : c.val.length = 256 := c.property
    refine ⟨_, rfl, h3, fun j hj => ?_⟩
    by_cases e : j = k.val
    · subst e; rw [Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by omega)]; exact ⟨by simp [h4], h5⟩
    · rw [Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e), ← List.getElem!_eq_getElem?_getD]
      exact ⟨(h2 j hj).1.trans (if_congr (by omega) rfl rfl), (h2 j hj).2⟩
  · rintro it it' ⟨s, c⟩ en ⟨h1, h2⟩
    refine spec_mono (hd it it' s c en) fun r e => ⟨_, e, T ▸ h1, ?_, fun j hj => abs_le.1 (h2 j hj).2⟩
    ext u
    simp only [poly, low, Digest.Poly.of_apply, (h2 u u.isLt).1, T]
    exact (dite_eq_ite ..).symm
theorem shl_one (w : U32) (hw : w.val ≤ 30) : 1#i32 <<< w ⦃ (r : I32) => r.val = 2 ^ w.val ∧ 0 < r.val ∧ r.val ≤ 2 ^ 30 ⦄ := by
  have h : (2 : ℤ) ^ w.val ≤ 2 ^ 30 := pow_le_pow_right₀ (by norm_num) hw
  have h0 : (0 : ℤ) < 2 ^ w.val := by positivity
  step as ⟨r, hr⟩
  have : r.val = 2 ^ w.val := by
    rw [hr, Int.shiftLeft_eq, one_mul]
    exact Int.bmod_eq_of_le (by simp [I32.size, I32.numBits]; omega) (by simp [I32.size, I32.numBits]; omega)
  omega
theorem to_usize {x : I32} (h : 0 ≤ x.val) : (IScalar.hcast .Usize x).val = x.val.toNat := by
  rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt h]
  have : x.val < 2 ^ 31 := by scalar_tac
  cases System.Platform.numBits_eq <;> (simp only [UScalarTy.numBits, *]; omega)
theorem to_i32 {x : Usize} (h : x.val < 2 ^ 31) : (UScalar.hcast .I32 x).val = x.val := by
  rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
theorem table_slice {N} {a : Array U32 N} {s : Slice U32} {f} (e : s = a.to_slice) (h : IsTable a.val f) : IsTable s.val f := by
  rwa [e, to_slice_val]
theorem run_three {σ α β γ : Type} (a : StateM σ α) (b : StateM σ β) (c : α → β → StateM σ γ) {s x s1 y s2} (ha : a s = (x, s1))
    (hb : b s1 = (y, s2)) : StateT.run (s := s) (do let x ← a; let y ← b; pure (x, y, ← c x y)) =
      ((x, y, ((c x y).run s2).1), ((c x y).run s2).2) := by
  simp only [StateT.run, Bind.bind, StateT.bind, ha, hb]; rfl
theorem blocks_co (r n) (l : List Poly) (a : Fin r) (i : Fin n) (u : Fin 256) : blocks r n l a i u = co l (256 * n * a + (256 * i + u)) := by
  have := u.isLt
  simp only [blocks, poly, co, Digest.Poly.of_apply, mul_assoc]
  generalize n * a.val = t
  rw [show (256 * t + (256 * i.val + u.val)) / 256 = t + i.val by omega, show (256 * t + (256 * i.val + u.val)) % 256 = u.val by omega]
theorem within_co {l : List Poly} {lo hi k} (h : Within lo hi l) (hk : k < 256 * l.length) : lo ≤ co l k ∧ co l k ≤ hi :=
  within_iff.1 h k hk
theorem blocks_eq_of {r n} {l : List Poly} {f : ℕ → ℤ} (h : ∀ j < 256 * n * r, co l j = f j) : blocks r n l = Blocks.of r n f := by
  funext a i; ext u
  have := u.isLt; have := i.isLt; have := Nat.mul_le_mul_left (256 * n) a.isLt
  rw [blocks_co, h _ (by simp only [Nat.mul_succ] at this; omega)]; simp only [Blocks.of, Vec.of, Digest.Poly.of_apply, add_assoc, zero_add]
end VrfRefine.LatticeVrf.Runs
