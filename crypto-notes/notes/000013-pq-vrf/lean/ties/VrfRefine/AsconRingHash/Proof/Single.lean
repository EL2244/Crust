import VrfRefine.AsconRingHash.Proof.Strings
/-! # The hashes that are taken one at a time -/
noncomputable section
namespace VrfRefine.AsconRingHash
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math VrfRefine.AsconRing
open Common (Bytes)
open Refine.Mldsa (read)
open ascon_ring_hash vrf_primitives Fips204.Keccak
open VrfRefine.Primitives (Took Gives Took8 Gives8 Permutes)

attribute [simp] oracle.STATEMENT oracle.FIRST_MESSAGE oracle.SECOND_MESSAGE oracle.THIRD_MESSAGE oracle.GRINDING oracle.KEY
  oracle.INPUT oracle.OUTPUT oracle.RING oracle.NODE oracle.COMMITMENTS oracle.LABEL oracle.LINE_MATRIX oracle.CONSTRAINT_WEIGHTS
  backend.BATCH params.GROUPS params.INDEX_BITS params.DEGREE params.RING_SIZE params.MAX_OPENED_SEEDS params.GRINDING_BITS
  params.PRODUCTS params.LINE_CHECKS params.WITNESS_WORDS params.SELECTOR_BITS circuit.CONSTRAINTS
@[simp] theorem byte_domains : byte 0#u8 = 0 ∧ byte 1#u8 = 1 ∧ byte 2#u8 = 2 ∧ byte 3#u8 = 3 ∧ byte 4#u8 = 4 ∧ byte 5#u8 = 5 ∧
    byte 6#u8 = 6 ∧ byte 7#u8 = 7 ∧ byte 8#u8 = 8 ∧ byte 9#u8 = 9 ∧ byte 10#u8 = 10 ∧ byte 11#u8 = 11 ∧ byte 12#u8 = 12 ∧
    byte 13#u8 = 13 := by decide
theorem bang {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) : l[i]! = l[i] := getElem!_pos l i h
/-- The words of a hold the start of the stream. -/
def Starts {N : Usize} (f : Stream) (a : Array U64 N) : Prop := ∀ i < N.val, At f (64 * i) a.val[i]!

@[step] theorem start_spec (d : U8) : oracle.start d ⦃ x => Took x 168 [byte d] ⦄ := by
  unfold oracle.start; step as ⟨x, hx⟩; simp only [lift, bind_tc_ok]; step as ⟨y, hy⟩; simpa using hy
@[step] theorem finish_spec {M} (N : Usize) (x) (h : Took x 168 M) : oracle.finish N x ⦃ a => Starts (shake128 M) a ⦄ := by
  unfold oracle.finish oracle.finish_loop
  step as ⟨s, hs⟩
  refine index_loop _ (fun k (y : keccak.Stream × Array U64 N) => Gives y.1 (shake128 M) (8 * k) ∧
    ∀ i < k, At (shake128 M) (64 * i) y.2.val[i]!) _ _ _ _ (by simp) ⟨hs, by simp⟩ ?_ ?_
  · rintro i it it' ⟨s, a⟩ hi e ⟨h1, h2⟩
    simp only [oracle.finish_loop.body, e, bind_tc_ok]
    step as ⟨b, t, hb, ht⟩
    simp only [lift, bind_tc_ok]
    step as ⟨c, hc⟩
    refine ⟨_, rfl, ht, fun j hj => ?_⟩
    by_cases c : j = i.val
    · have : At (shake128 M) (64 * i.val) (core.num.U64.from_le_bytes b) := At.of_le (by
        rw [u64_from_le, ← hb]; simpa using le_number (bytes b.val))
      simpa [hc, c, hi] using this
    · simpa [hc, Ne.symm c] using h2 j (by omega)
  · rintro it it' ⟨s, a⟩ e ⟨-, h⟩
    simp only [oracle.finish_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
/-- A loop that absorbs the bytes g of each item of a list. -/
theorem absorb_loop {α : Type} [Inhabited α] {M} (g : α → Bytes) (l : List α) (n : Usize) (hn : n.val = l.length) (x) (h : Took x 168 M)
    (body : Span × keccak.Xof → Result (ControlFlow (Span × keccak.Xof) keccak.Xof))
    (hs : ∀ (i : Usize) it it' y M, i.val < l.length → nextOf it = ok (some i, it') → Took y 168 M →
      body (it, y) ⦃ r => ∃ z, r = .cont (it', z) ∧ Took z 168 (M ++ g l[i.val]!) ⦄)
    (hd : ∀ it it' y, nextOf it = ok (none, it') → body (it, y) = ok (.done y)) :
    loop body (⟨0#usize, n⟩, x) ⦃ y => Took y 168 (M ++ l.flatMap g) ⦄ := by
  refine index_loop _ (fun k y => Took y 168 (M ++ (l.take k).flatMap g)) _ _ _ _ (by simp) (by simpa) ?_ ?_
  · intro i it it' y hi e h
    rw [take_step g (hn ▸ hi), ← List.append_assoc]
    exact hs i it it' y _ (hn ▸ hi) e h
  · intro it it' y e h
    rw [hd it it' y e]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hn, List.take_length] at h⟩
@[step] theorem absorb_words_spec {M} (x w) (h : Took x 168 M) : oracle.absorb_words x w ⦃ y => Took y 168 (M ++ ws w.val) ⦄ := by
  refine absorb_loop _ _ _ (by simp) _ h _ (fun i it it' y M hi e h => ?_) fun it it' y e => ?_
  all_goals simp only [oracle.absorb_words_loop.body, e, bind_tc_ok]
  · simp only [lift, bind_tc_ok]
    step as ⟨v, hv⟩
    step as ⟨z, hz⟩
    exact ⟨_, rfl, by rw [bang hi, ← hv]; rwa [to_slice_val, u64_to_le] at hz⟩
  · rfl
theorem key_point_spec : oracle.key_point ⦃ a => Starts (shake128 [5]) a ⦄ := by
  unfold oracle.key_point; step*; simpa using a_post
theorem input_point_spec (x) : oracle.input_point x ⦃ a => Starts (shake128 (6 :: bytes x.val)) a ⦄ := by
  unfold oracle.input_point; step*; simpa using a_post
theorem output_spec (x v) : oracle.output x v ⦃ y => bytes y.val = read (shake128 (7 :: ws v.val ++ bytes x.val)) 0 32 ⦄ := by
  unfold oracle.output; step*; rw [a_post]; simp [*]
theorem ring_spec (l) (h : l.val.length = 1024) :
    oracle.ring l ⦃ a => Starts (shake128 (8 :: l.val.flatMap fun k => ws k.val)) a ⦄ := by
  unfold oracle.ring oracle.ring_loop0
  have big := @usize_big
  refine spec_bind (index_loop _ (fun k (b : alloc.vec.Vec U8) => b.val.length = 40 * k ∧
    bytes b.val = (l.val.take k).flatMap fun k => ws k.val) (fun b => bytes b.val = l.val.flatMap fun k => ws k.val)
    _ _ _ (by simp) (by simp) ?_ ?_) fun b hb => ?_
  · rintro i it it' b hi e ⟨h1, h2⟩
    have hi : i.val < l.val.length := by simpa using hi
    simp only [oracle.ring_loop0.body, e, bind_tc_ok, oracle.ring_loop0_loop0]
    refine spec_bind (index_loop _ (fun k (c : alloc.vec.Vec U8) => c.val.length = 40 * i.val + 8 * k ∧
      bytes c.val = bytes b.val ++ ws (l.val[i.val]!.val.take k)) (fun c => c.val.length = 40 * (i.val + 1) ∧
      bytes c.val = bytes b.val ++ ws l.val[i.val]!.val) _ _ _ (by simp) (by simp [ws, h1]) ?_ ?_) fun c hc => ?_
    · rintro j it it' c hj e ⟨h3, h4⟩
      have hj : j.val < 5 := hj
      simp only [oracle.ring_loop0_loop0.body, e, bind_tc_ok, lift]
      step as ⟨k, hk⟩
      step as ⟨v, hv⟩
      step as ⟨z, hz⟩
      refine ⟨_, rfl, by simp [*]; omega, ?_⟩
      rw [ws, take_step _ (by simpa using hj), ← ws, ← List.append_assoc, ← h4, hz, bytes_append, to_slice_val, u64_to_le]
      simp [hv, hk, hj, List.getElem?_eq_getElem hi]
    · rintro it it' c e ⟨h3, h4⟩
      simp only [oracle.ring_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h3, by rwa [List.take_of_length_le (by simp)] at h4⟩
    · exact (spec_ok _).2 ⟨_, rfl, hc.1, by rw [take_step _ hi, hc.2, h2]⟩
  · rintro it it' c e ⟨-, h4⟩
    simp only [oracle.ring_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h4⟩
  · step*; simpa [hb] using a_post
theorem parameters_spec {M} (a : Array U32 8#usize) (x) (h : Took x 168 M) : oracle.start_statement_loop ⟨0#usize, a.to_slice.len⟩ a x
    ⦃ y => Took y 168 (M ++ (a.val.map (·.val)).flatMap (le 4)) ⦄ := by
  rw [List.flatMap_map]
  refine absorb_loop _ _ _ (by simp) _ h _ (fun i it it' y M hi e h => ?_) fun it it' y e => ?_
  all_goals simp only [oracle.start_statement_loop.body, e, bind_tc_ok]
  · simp only [lift, bind_tc_ok]
    step as ⟨v, hv⟩
    step as ⟨z, hz⟩
    exact ⟨_, rfl, by rw [bang hi, ← hv]; rwa [to_slice_val, u32_to_le] at hz⟩
  · rfl
theorem start_statement_spec (u) : oracle.start_statement (suite u) ⦃ x =>
    Took x 168 (0 :: [1024, 0, if u = .Aes then 0 else 1, 9, 11, 121, 9, 106].flatMap (le 4)) ⦄ := by
  unfold oracle.start_statement params.CHALLENGE_BITS
  simp only [lift, bind_tc_ok]
  refine spec_bind (show _ ⦃ c => c.val = 121 ⦄ by simp only [params.GROUPS, params.INDEX_BITS]; step*) fun c hc => ?_
  step as ⟨x, hx⟩
  refine spec_mono (parameters_spec _ x hx) fun y hy => ?_
  have : (IScalar.hcast .U32 (read_discriminant (suite u) : Isize)).val = if u = .Aes then 0 else 1 := by
    cases u <;> simp [suite, read_discriminant, params.Suite.read_discriminant]
  simpa [this, hc, UScalar.cast_val_eq] using hy
theorem statement_spec (u r x m v s) : oracle.statement ⟨suite u, r, x, m⟩ v s ⦃ a => Starts (shake128
    (0 :: [1024, 0, if u = .Aes then 0 else 1, 9, 11, 121, 9, 106].flatMap (le 4) ++ ws r.hash.val ++ ws v.val ++ le 16 s.val ++
      le 8 x.val.length ++ bytes x.val ++ bytes m.val)) a ⦄ := by
  unfold oracle.statement
  step with start_statement_spec u as ⟨y, hy⟩
  simp only [lift, bind_tc_ok]
  step*
  simpa only [to_slice_val, u64_to_le, u128_to_le, usize_cast_u64, Slice.len_val] using a_post
@[step] theorem hash_message_spec (d h a b) : oracle.hash_message d h a b ⦃ o => Starts (shake128
    (byte d :: ws h.val ++ a.val.flatMap (fun x => le 16 x.val) ++ b.val.flatMap fun x => le 16 x.val)) o ⦄ := by
  unfold oracle.hash_message oracle.hash_message_loop0 oracle.hash_message_loop1
  step as ⟨x, hx⟩
  simp only [lift, bind_tc_ok]
  step as ⟨y, hy⟩
  refine spec_bind (absorb_loop (fun w : U128 => le 16 w.val) a.val _ rfl _ hy _ (fun i it it' y M hi e h => ?_)
    fun it it' y e => ?_) fun z hz => spec_bind (absorb_loop (fun w : U128 => le 16 w.val) b.val _ rfl _ hz _
    (fun i it it' y M hi e h => ?_) fun it it' y e => ?_) fun t ht => finish_spec _ _ (by rwa [to_slice_val] at ht)
  all_goals simp only [oracle.hash_message_loop0.body, oracle.hash_message_loop1.body, e, bind_tc_ok]
  case refine_2 | refine_4 => rfl
  all_goals
    simp only [lift, bind_tc_ok]
    step as ⟨v, hv⟩
    step as ⟨z, hz⟩
    exact ⟨_, rfl, by rw [bang hi, ← hv]; rwa [to_slice_val, u128_to_le] at hz⟩
end VrfRefine.AsconRingHash
