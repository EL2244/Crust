import VrfRefine.Rotatable.Proof.Field
/-! # Sizes of proofs, and the parser -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats)
open Common (Bytes)
open Rust (nextOf Span index_loop)
open Aeneas.Std.WP ControlFlow
variable {cap : ℕ} {g : Table cap} {T R' J W : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists K (Empty ⊕ T) R' J W z}
variable {F : Form cap L} {N : ℕ}
open vole.params vole.gadget

theorem params : CHECKS.val = 4 ∧ BLINDERS.val = 8 ∧ GROUPS.val = 11 ∧ MAX_OPENED_SEEDS.val = 106 ∧ DEGREE.val = 9 ∧
    GROUP_BITS.val = 11 ∧ PRODUCTS.val = 312 := by simp [global_simps]
@[step] theorem masks_spec (h : vole.proof.Shape) (b : h.pads.val ≤ 2 ^ 11) :
    vole.proof.Shape.masks h ⦃ r => r.val = 8 + h.pads.val + 4 ⦄ := by
  have := params
  unfold vole.proof.Shape.masks; step*
@[step] theorem first_pad_spec (h : vole.proof.Shape) (b : h.witness_bits.val ≤ 2 ^ 25) :
    vole.proof.Shape.first_pad h ⦃ r => r.val = h.witness_bits.val + 8 ⦄ := by
  have := params
  unfold vole.proof.Shape.first_pad; step*
@[step] theorem tape_offset_spec (h : vole.proof.Shape) (m : Usize) (b : h.witness_bits.val ≤ 2 ^ 25) (hm : m.val ≤ 2 ^ 12) :
    vole.proof.Shape.tape_offset h m ⦃ r => r.val = h.witness_bits.val + 11 * m.val ⦄ := by
  unfold vole.proof.Shape.tape_offset GROUP_BITS; step*
@[step] theorem tape_bits_spec (h : vole.proof.Shape) (b : h.witness_bits.val ≤ 2 ^ 25) (hp : h.pads.val ≤ 2 ^ 11) :
    vole.proof.Shape.tape_bits h ⦃ r => r.val = h.witness_bits.val + 11 * (8 + h.pads.val + 4) ⦄ := by
  unfold vole.proof.Shape.tape_bits; step*
@[step] theorem string_bytes_spec (h : vole.proof.Shape) (b : h.witness_bits.val ≤ 2 ^ 25) (hp : h.pads.val ≤ 2 ^ 11) :
    vole.proof.Shape.string_bytes h ⦃ r => r.val = h.witness_bits.val / 8 * 11 + 39 * (8 + h.pads.val + 4) ⦄ := by
  unfold vole.proof.Shape.string_bytes GROUPS PRODUCTS
  step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨c, hc⟩; step as ⟨d, hd⟩
  obtain rfl : d = 39#usize := by scalar_tac
  step*
@[step] theorem proof_bytes_spec (h : vole.proof.Shape) (b : h.witness_bits.val ≤ 2 ^ 25) (hp : h.pads.val ≤ 2 ^ 11) :
    vole.proof.Shape.proof_bytes h ⦃ r => r.val = h.witness_bits.val / 8 * 11 + 55 * h.pads.val + 2744 ⦄ := by
  have := params
  unfold vole.proof.Shape.proof_bytes; step*
@[step] theorem coin_count_spec (h : vole.proof.Shape) (hp : h.pads.val ≤ 2 ^ 11) :
    vole.coin_count h ⦃ r => r.val = 14 + h.pads.val ⦄ := by
  unfold vole.coin_count; step*
theorem length_eq (hF : Numbered g F N) : F.length = F.ℓ / 8 * 11 + 55 * pads z + 2744 := by
  have := hF.bytes
  simp only [Form.length, Form.layout, masks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
theorem layout_spec (hF : Numbered g F N) (h : vole.proof.Shape) (e : h.witness_bits.val = F.ℓ ∧ h.pads.val = pads z) :
    vole.proof.Shape.layout h ⦃ r => (r.val.map fun x => (x.val[0]!.val, x.val[1]!.val)) = F.layout ⦄ := by
  have := hF.few
  unfold vole.proof.Shape.layout DEGREE
  step as ⟨m, hm⟩
  step as ⟨d, hd⟩
  simp [Form.layout, masks, global_simps, e, hm, hd]

/-! ## Reading -/
/-- A loop that pushes one item in each turn. -/
theorem push_loop {α β : Type} (body : Span × alloc.vec.Vec α → Result (ControlFlow (Span × alloc.vec.Vec α) (alloc.vec.Vec α)))
    (abs : α → β) (f : ℕ → β) (Q : α → Prop) (n : Usize) (s : alloc.vec.Vec α) (h0 : s.val = [])
    (hs : ∀ (i : Usize) it it' v, i.val < n.val → nextOf it = ok (some i, it') → v.val.length = i.val →
      body (it, v) ⦃ r => ∃ v' x, r = cont (it', v') ∧ v'.val = v.val ++ [x] ∧ abs x = f i.val ∧ Q x ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (done s)) :
    loop body (⟨0#usize, n⟩, s) ⦃ v => v.val.map abs = (List.range n.val).map f ∧ ∀ x ∈ v.val, Q x ⦄ := by
  refine each_loop body (fun k v => v.val.map abs = (List.range k).map f ∧ ∀ x ∈ v.val, Q x) _ _ _ (by simp) (by simp [h0]) ?_ hd
  rintro i it it' v hi e ⟨h1, h2⟩
  refine spec_mono (hs i it it' v hi e (by simpa using congrArg List.length h1)) ?_
  rintro _ ⟨v', x, rfl, e1, e2, e3⟩
  refine ⟨_, rfl, by rw [e1, List.map_append, h1, List.range_succ, List.map_append, List.map_singleton, e2]; rfl, fun y m => ?_⟩
  rcases List.mem_append.1 (e1 ▸ m) with m | m
  exacts [h2 y m, List.mem_singleton.1 m ▸ e3]
theorem of_range {α β : Type} {abs : α → β} {f : ℕ → β} {l : List α} {n : ℕ} (h : l.map abs = (List.range n).map f) :
    l.length = n ∧ ∀ i (hi : i < l.length), abs l[i] = f i := by
  have e : l.length = n := by simpa using congrArg List.length h
  refine ⟨e, fun i hi => ?_⟩
  have := List.getElem_of_eq h (i := i) (by simpa using hi)
  simpa using this
section
variable (b : Slice U8) (a n : Usize)
@[step] theorem read_strings_spec (w : Usize) (h : a.val + n.val * w.val ≤ 8 * b.val.length) (hm : a.val + n.val * w.val ≤ Usize.max) :
    vole.proof.read_strings b a w n ⦃ v => v.val.map (num ·.val) = (List.range n.val).map
      (fun i => field (number (bytes b.val)) (a.val + i * w.val) w.val) ∧ ∀ s ∈ v.val, Sized w.val s.val ⦄ := by
  refine push_loop _ _ _ _ _ _ rfl ?_ fun _ _ _ e => by simp [vole.proof.read_strings_loop.body, e]
  intro i it it' v hi e l
  simp only [vole.proof.read_strings_loop.body, e, bind_tc_ok]
  have : i.val * w.val + w.val ≤ n.val * w.val := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  step as ⟨x, hx, hx'⟩
  step as ⟨y, hy⟩
  exact ⟨_, _, rfl, hy, by rw [hx', hk, hj], hx⟩
@[step] theorem read_elements_spec (h : a.val + 16 * n.val ≤ b.val.length) : vole.proof.read_elements b a n
    ⦃ v => nats v.val = (List.range n.val).map fun i => field (number (bytes b.val)) (8 * a.val + i * 128) 128 ⦄ := by
  refine spec_mono (push_loop _ _ _ (fun _ => True) _ _ rfl ?_ fun _ _ _ e => by simp [vole.proof.read_elements_loop.body, e])
    fun _ h => h.1
  intro i it it' v hi e l
  simp only [vole.proof.read_elements_loop.body, e, bind_tc_ok, arch.poly.Gf128.new]
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  exact ⟨_, _, rfl, hy, by rw [hx]; congr 1; omega⟩
@[step] theorem read_numbers_spec (h : a.val + 16 * n.val ≤ b.val.length) : vole.proof.read_numbers b a n
    ⦃ v => nats v.val = (List.range n.val).map fun i => field (number (bytes b.val)) (8 * a.val + i * 128) 128 ⦄ := by
  refine spec_mono (push_loop _ _ _ (fun _ => True) _ _ rfl ?_ fun _ _ _ e => by simp [vole.proof.read_numbers_loop.body, e])
    fun _ h => h.1
  intro i it it' v hi e l
  simp only [vole.proof.read_numbers_loop.body, e, bind_tc_ok]
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  exact ⟨_, _, rfl, hy, by rw [hx]; congr 1; omega⟩
@[step] theorem read_digests_spec (h : a.val + 32 * n.val ≤ b.val.length) : vole.proof.read_digests b a n
    ⦃ v => v.val.map dig = (List.range n.val).map fun i => field (number (bytes b.val)) (8 * a.val + i * 256) 256 ⦄ := by
  refine spec_mono (push_loop _ _ _ (fun _ => True) _ _ rfl ?_ fun _ _ _ e => by simp [vole.proof.read_digests_loop.body, e])
    fun _ h => h.1
  intro i it it' v hi e l
  simp only [vole.proof.read_digests_loop.body, e, bind_tc_ok]
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  refine ⟨_, _, rfl, hy, ?_⟩
  rw [dig, hx, Rust.bytes_take, Rust.bytes_drop, number_part]; congr 1; omega
end
/-- The places of the fields, for ℓ witness bits and p pads. -/
def Parsed (ℓ p : ℕ) (π : vole.proof.Proof) (x : ℕ) : Prop :=
  let s := ℓ * 11 + (8 + p + 4) * 312
  (π.corrections.val.map (num ·.val) = (List.range 11).map (fun i => field x (i * ℓ) ℓ) ∧ ∀ s ∈ π.corrections.val, Sized ℓ s.val) ∧
  (π.garbled.val.map (num ·.val) = (List.range 312).map (fun i => field x (ℓ * 11 + i * (8 + p + 4)) (8 + p + 4)) ∧
    ∀ s ∈ π.garbled.val, Sized (8 + p + 4) s.val) ∧
  nats π.line_slopes.val = (List.range 4).map (fun i => field x (s + i * 128) 128) ∧
  nats π.messages.val = (List.range p).map (fun i => field x (s + 512 + i * 128) 128) ∧
  nats π.coefficients.val = (List.range 8).map (fun i => field x (s + 512 + 128 * p + i * 128) 128) ∧
  nats π.seeds.val = (List.range 106).map (fun i => field x (s + 128 * p + 1536 + i * 128) 128) ∧
  π.hidden_commitments.val.map dig = (List.range 11).map (fun i => field x (s + 128 * p + 15104 + i * 256) 256) ∧
  π.challenge.val = field x (s + 128 * p + 17920) 128 ∧ π.salt.val = field x (s + 128 * p + 18048) 128 ∧
  π.counter.val = field x (s + 128 * p + 18176) 32
omit [Fintype W] in
theorem spells_iff {π x} : Spells F π x ↔ (π.shape.witness_bits.val = F.ℓ ∧ π.shape.pads.val = pads z) ∧ Parsed F.ℓ (pads z) π x := by
  have e : ∀ n a w, ((F.layout.take n).map fun y => y.1 * y.2).sum = a → (F.layout.getD n 0).1 = w →
      F.item x n = fun i => field x (a + i * w) w := by rintro n _ _ rfl rfl; rfl
  have s : ∀ n, ((F.layout.take n).map fun y => y.1 * y.2).sum = (([F.ℓ * 11, (8 + pads z + 4) * 312, 512, 128 * pads z, 1024, 13568,
    2816, 256, 32] : List ℕ).take n).sum := fun n => by rw [List.map_take]; rfl
  have e0 := e 0 0 F.ℓ rfl rfl
  have e1 := e 1 (F.ℓ * 11) (8 + pads z + 4) rfl rfl
  have e2 := e 2 (F.ℓ * 11 + (8 + pads z + 4) * 312) 128 (by rw [s]; simp) rfl
  have e3 := e 3 (F.ℓ * 11 + (8 + pads z + 4) * 312 + 512) 128 (by rw [s]; simp +arith) rfl
  have e4 := e 4 (F.ℓ * 11 + (8 + pads z + 4) * 312 + 512 + 128 * pads z) 128 (by rw [s]; simp +arith) rfl
  have e5 := e 5 (F.ℓ * 11 + (8 + pads z + 4) * 312 + 128 * pads z + 1536) 128 (by rw [s]; simp +arith) rfl
  have e6 := e 6 (F.ℓ * 11 + (8 + pads z + 4) * 312 + 128 * pads z + 15104) 256 (by rw [s]; simp +arith) rfl
  have e7 := e 7 (F.ℓ * 11 + (8 + pads z + 4) * 312 + 128 * pads z + 17920) 128 (by rw [s]; simp +arith) rfl
  have e8 := e 8 (F.ℓ * 11 + (8 + pads z + 4) * 312 + 128 * pads z + 18176) 32 (by rw [s]; simp +arith) rfl
  simp only [Nat.zero_add] at e0
  constructor
  · rintro ⟨h, h0, h1, h2, h3, h4, h5, h6, h7⟩
    rw [e0] at h0; rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; rw [e4] at h4; rw [e5] at h5; rw [e6] at h6; rw [e7, e8] at h7
    exact ⟨h, h0, h1, h2, h3, h4, h5, h6, h7⟩
  · rintro ⟨h, h0, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h, e0 ▸ h0, e1 ▸ h1, e2 ▸ h2, e3 ▸ h3, e4 ▸ h4, e5 ▸ h5, e6 ▸ h6, by rw [e7, e8]; exact h7⟩
theorem from_bytes_run (h : vole.proof.Shape) (b : h.witness_bits.val ≤ 2 ^ 25) (e : h.witness_bits.val % 8 = 0)
    (hp : h.pads.val ≤ 2 ^ 11) (x : Slice U8) : vole.proof.Proof.from_bytes h x ⦃ r =>
      (opt r).elim (x.val.length ≠ h.witness_bits.val / 8 * 11 + 55 * h.pads.val + 2744) fun p => p.shape = h ∧
      x.val.length = h.witness_bits.val / 8 * 11 + 55 * h.pads.val + 2744 ∧
      Parsed h.witness_bits.val h.pads.val p (number (bytes x.val)) ⦄ := by
  unfold vole.proof.Proof.from_bytes CHECKS DEGREE MAX_OPENED_SEEDS GROUPS PRODUCTS
  dsimp only
  step as ⟨n, hn⟩
  split
  · exact (spec_ok _).2 (by simp only [opt, Option.elim]; scalar_tac)
  have l : x.val.length = h.witness_bits.val / 8 * 11 + 55 * h.pads.val + 2744 := by scalar_tac
  have := Rust.usize_big
  step as ⟨m, hm⟩; step as ⟨s, hs⟩; step as ⟨_, _⟩; step as ⟨s1, hs1⟩; step as ⟨_, _⟩; step as ⟨s2, hs2⟩
  step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨s3, hs3⟩; step as ⟨_, _⟩; step as ⟨s4, hs4⟩; step as ⟨_, _⟩; step as ⟨s5, hs5⟩
  step as ⟨v0, h0, h0'⟩
  step as ⟨t, ht⟩
  step as ⟨v1, h1, h1'⟩
  step as ⟨v2, h2⟩
  step as ⟨v3, h3⟩
  step as ⟨d, hd⟩
  step as ⟨v4, h4⟩
  step as ⟨v5, h5⟩
  step as ⟨v6, h6⟩
  step as ⟨c, hc⟩
  step as ⟨s6, hs6⟩
  step as ⟨σ, hσ⟩
  step as ⟨s7, hs7⟩
  step as ⟨a, ha⟩
  simp only [Std.lift, bind_tc_ok, spec_ok, opt, Option.elim]
  refine ⟨trivial, l, ⟨by simpa only [Nat.zero_add] using h0, h0'⟩, ⟨by rw [h1, ht, hm], hm ▸ h1'⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h2]; congr! 3; omega
  · rw [h3]; congr! 3; omega
  · rw [h4, hd]; congr! 3; omega
  · rw [h5]; congr! 3; omega
  · rw [h6]; congr! 3; omega
  · rw [hc]; congr 1; omega
  · rw [hσ]; congr 1; omega
  · rw [Rust.u32_from_le, ha, Rust.bytes_take, Rust.bytes_drop, ← number_eq, number_part]; congr 1; omega
theorem from_bytes_spec (hF : Numbered g F N) (h : vole.proof.Shape) (e : h.witness_bits.val = F.ℓ ∧ h.pads.val = pads z)
    (b : Slice U8) : vole.proof.Proof.from_bytes h b ⦃ r => (opt r).elim (b.val.length ≠ F.length) fun p =>
      b.val.length = F.length ∧ Spells F p (number (bytes b.val)) ⦄ := by
  have := hF.bytes; have := hF.short; have := hF.few
  refine spec_mono (from_bytes_run h (by omega) (by omega) (by omega) b) fun r hr => ?_
  rw [e.1, e.2, ← length_eq hF] at hr
  cases r
  · exact ⟨hr.2.1, spells_iff.2 ⟨hr.1 ▸ e, hr.2.2⟩⟩
  · exact hr
/-- Whatever its shape, a parsed proof keeps it. -/
theorem from_bytes_shape (h : vole.proof.Shape) (b : h.witness_bits.val ≤ 2 ^ 25) (e : h.witness_bits.val % 8 = 0)
    (hp : h.pads.val ≤ 2 ^ 11) (x : Slice U8) : vole.proof.Proof.from_bytes h x ⦃ r => ∀ p, r = .Ok p →
      p.shape = h ∧ x.val.length = h.witness_bits.val / 8 * 11 + 55 * h.pads.val + 2744 ⦄ :=
  spec_mono (from_bytes_run h b e hp x) fun r hr p e => by subst e; exact ⟨hr.1, hr.2.1⟩
end VrfRefine.Rotatable
