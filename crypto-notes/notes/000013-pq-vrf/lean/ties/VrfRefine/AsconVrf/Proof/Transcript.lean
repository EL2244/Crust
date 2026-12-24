import VrfRefine.AsconVrf.Proof.Tree
/-! # The transcript and the proof of work -/
noncomputable section
namespace VrfRefine.AsconVrf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog)
open Vrf.Math (bit Gf)
open Cipher (Blk Dg num mno)
open Vrf.Symmetric.AsconVrf (Wit wire St Block high quad)
open VrfRefine.Primitives (el)
open Gadget Shape
open lean lean.transcript

/-- A loop that appends one entry at each turn. -/
theorem push_loop {α : Type} [Inhabited α] (body : Span × alloc.vec.Vec α → Result (ControlFlow (Span × alloc.vec.Vec α) (alloc.vec.Vec α)))
    (Q : ℕ → α → Prop) (b : Usize) (v : alloc.vec.Vec α) (hv : v.val.length + b.val < Usize.max)
    (hs : ∀ (i : Usize) it it' x, i.val < b.val → nextOf it = ok (some i, it') → x.val.length < Usize.max →
      body (it, x) ⦃ r => ∃ y w, Q i.val y ∧ r = .cont (it', w) ∧ w.val = x.val ++ [y] ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, b⟩, v) ⦃ r => ∃ l, r.val = v.val ++ l ∧ l.length = b.val ∧ ∀ j < b.val, Q j l[j]! ⦄ := by
  refine index_loop body (fun k x => ∃ l, x.val = v.val ++ l ∧ l.length = k ∧ ∀ j < k, Q j l[j]!) _ _ b v (by simp)
    ⟨[], by simp, by simp, by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨l, h1, h2, h3⟩
    refine spec_mono (hs i it it' x hi e (by rw [h1, List.length_append]; omega)) ?_
    rintro _ ⟨y, w, hy, rfl, hw⟩
    refine ⟨_, rfl, l ++ [y], by rw [hw, h1, List.append_assoc], by simp [h2], fun j hj => ?_⟩
    by_cases c : j = i.val
    · subst c; simpa [← h2] using hy
    · have := h3 j (by omega)
      rwa [getElem!_pos l j (by omega), ← List.getElem_append_left (bs := [y]) (h' := by simp; omega), ← getElem!_pos] at this
  · rintro it it' x e h
    exact spec_mono (hd it it' x e) fun _ r => ⟨x, r, h⟩
theorem of_map_eq {α β : Type} [Inhabited α] {f : α → β} {g : ℕ → β} {l : List α} {n : ℕ} (h : l.map f = (List.range n).map g) :
    l.length = n ∧ ∀ i < n, f l[i]! = g i := by
  have a : l.length = n := by simpa using congrArg List.length h
  refine ⟨a, fun i hi => ?_⟩
  have := congrArg (·[i]?) h
  simpa [getElem!_pos l i (by omega), hi, a] using this

theorem DEGREE_val : ascon.constraints.DEGREE.val = 9 := by unfold ascon.constraints.DEGREE; rfl
theorem LINES_val : lean.LINES.val = 4 := by unfold lean.LINES; rfl
@[step] theorem DEGREE_MASKS_spec : lean.DEGREE_MASKS ⦃ r => r.val = 8 ⦄ := by
  unfold lean.DEGREE_MASKS; have := DEGREE_val; step*
@[step] theorem MASKS_spec : lean.MASKS ⦃ r => r.val = 12 ⦄ := by
  unfold lean.MASKS; have := LINES_val; step*
theorem LEN_eq : ascon.statement.WitnessBits.LEN = 840#usize := by unfold ascon.statement.WitnessBits.LEN; rfl

theorem low_blk (x : U128) : Cipher.low (blk x) = x.val % 2 ^ 64 := by
  have : ∀ n, ∑ b ∈ Finset.range n, (bit x.val b).val * 2 ^ b = x.val % 2 ^ n := fun n => by
    induction n with
    | zero => simp [Nat.mod_one]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ, bit, Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (x.val / 2 ^ n) with e | e <;> simp [e, ZMod.val_one]
  rw [← this, Finset.sum_range]; rfl
@[step] theorem passes_spec {s} (z : Puzzle) (hz : size z.params = s) (b : U128) :
    z.passes b ⦃ r => r = decide (Cipher.low (blk b) < (PP s).thr) ⦄ := by
  unfold Puzzle.passes
  obtain ⟨-, -, h1, h2, -⟩ := s.bounds Unit
  have : ascon.constraints.DEGREE.val = 9 := by unfold ascon.constraints.DEGREE; rfl
  step*
  rw [low_blk]
  have : i2.val = 2 ^ (s.b - 64) := by
    rw [i2_post, i1_post, i_post, Nat.one_shiftLeft, Nat.mod_eq_of_lt]
    simp only [U64.size, U64.numBits]
    exact Nat.pow_lt_pow_right (by omega) (by simp; omega)
  simp only [decide_eq_decide, nums.2.2.1, threshold_post, this, i5_post, i4_post, i3_post, UScalar.cast_val_eq]
  simp_all
section
variable {s : Size} {H : Tables s}
theorem tab_second (h α β) : tab H (.inl (.second h α β)) = shake H .two (str h ++ elements α ++ elements β) := rfl
theorem tab_third (h a a0) : tab H (.inl (.third h a a0)) = shake H .three (str h ++ elements (a ∘ Fin.rev) ++ elements ![a0]) := rfl
theorem tab_delta (h i q) (l : chalAt s q < s.b) :
    (tab H (.inl (.delta h i)) : s.G.Chal) q = shake H .delta (str h ++ word i.val) ⟨_, l⟩ := dif_pos l
theorem val_first (u : St (Slice U8)) (d) (t : (PP s).S.Tapes) (fix z) :
    val (tab H) ((Cipher.chain (PP s)).first u d (fun i j => (t i j).1, fix, z) ()) =
      shake H .one (str d ++ digestOf H t ++ sent s _ u.y fix z) := by
  refine (val_bind _ _ _).trans ?_
  rw [val_all]
  show shake H .one (_ ++ weave (fun r => H (.inl (.inr (List.ofFn ((setting s).lane _ r))))) ++ _) = _
  exact congrArg (fun x => shake H .one (_ ++ weave x ++ _)) (funext fun r => by rw [ofFn_lane])
theorem new_val {α : Type} : (alloc.vec.Vec.new α).val = [] := rfl
theorem str_dg (a : Array U8 32#usize) : str (bits 256 a) = bytes a.val := str_bits a rfl
theorem val_hash (z) : val (tab H) (Cipher.hash (P := PP s) z) = tab H (.inl z) := rfl
end
variable [Ext] {s : Size} {H : Tables s} [C : Computes s H] {p : lean.params.Params}
@[step] theorem weights_spec (h : Array U8 32#usize) (n : Usize) (l : n.val ≤ 10000) :
    Transcript.weights h n ⦃ v => v.val.length = n.val ∧ ∀ i < n.val, el v.val[i]! = toK (ctr H (bits 256 h) i) ⦄ := by
  unfold Transcript.weights Transcript.weights_loop
  step with o_key256 as ⟨c, hc⟩
  step with o_stream c _ _ n (by omega) hc as ⟨b, hb⟩
  obtain ⟨h1, h2⟩ := of_map_eq hb
  have := usize_big
  refine spec_mono (push_loop _ (fun j y => y = b.val[j]!) n _ (by simp; omega) ?_ ?_) ?_
  · intro i it it' x hi e hx
    simp only [Transcript.weights_loop.body, e, bind_tc_ok]
    step*
    exact ⟨b, _, b_post.trans (getElem!_pos ..).symm, rfl, by assumption⟩
  · intro it it' x e
    simp [Transcript.weights_loop.body, e]
  · rintro r ⟨l, e, a, q⟩
    simp only [with_capacity_val, List.nil_append] at e
    refine ⟨e ▸ a, fun i hi => ?_⟩
    rw [e, q i hi, ← toK_blk, h2 i hi]; simp [ctr]

/-- The digests of the three messages. -/
@[step] theorem first_message_hash (σ : salt.Salt) {d} (hσ : SaltIs H σ d) (g : Array U8 256#usize) (m : Slice U8) {t y fix z}
    (hg : bytes g.val = digestOf H t) (hm : text m = sent s _ y fix z) :
    Transcript.first_message σ g m ⦃ r => ∀ u : St (Slice U8), u.y = y →
      bits 256 r = val (tab H) ((Cipher.chain (PP s)).first u d (fun i j => (t i j).1, fix, z) ()) ⦄ := by
  unfold Transcript.first_message
  step with o_one as ⟨r, hr⟩
  rintro u rfl
  rw [val_first, ← hg, ← hm, ← hσ.1, str_dg]; exact hr
@[step] theorem second_message_hash (h : Array U8 32#usize) (l : line_check.Lines) {α β} (ha : Els l.slopes.val α) (hb : Els l.intercepts.val β) :
    Transcript.second_message h l ⦃ r => bits 256 r = tab H (.inl (.second (bits 256 h) α β)) ⦄ := by
  unfold Transcript.second_message
  have := usize_big
  step as ⟨a, e⟩
  step with store_elements_spec (f := α) as ⟨m, hm⟩
  step as ⟨b, e'⟩
  have : m.val.length = 64 := by simpa using congrArg List.length hm
  step with store_elements_spec (f := β) as ⟨m', hm'⟩
  step with o_two as ⟨r, hr⟩
  rw [tab_second, str_dg, List.append_assoc]
  rwa [text, deref_val, hm', hm, new_val] at hr
variable (H) in
def PuzzleIs (z : Puzzle) (h : Dg) : Prop := size z.params = s ∧ bits 256 z.hash = h ∧ C.Keyed256 z.cipher h
@[step] theorem third_message_hash (hp : size p = s) (h : Array U8 32#usize) (l : degree_check.Polynomial) {a : Fin 8 → Gf 128}
    (ha : Els l.coefficients.val (a ∘ Fin.rev)) :
    Transcript.third_message h p l ⦃ r => PuzzleIs H r (tab H (.inl (.third (bits 256 h) a (el l.constant)))) ⦄ := by
  unfold Transcript.third_message
  have := usize_big
  step as ⟨a', e⟩
  step with store_elements_spec (f := a ∘ Fin.rev) as ⟨m, hm⟩
  step as ⟨b, e'⟩
  have : m.val.length = 128 := by simpa using congrArg List.length hm
  have : Els b.val ![el l.constant] := ⟨by simp [e'], fun i => by fin_cases i; simp [e']⟩
  step with store_elements_spec (f := ![el l.constant]) as ⟨m', hm'⟩
  step with o_three as ⟨r, hr⟩
  step with o_key256 as ⟨c, hc⟩
  have : bits 256 r = tab H (.inl (.third (bits 256 h) a (el l.constant))) := by
    rw [text, deref_val, hm', hm, new_val, bytes_nil, List.nil_append, ← List.append_assoc, ← str_dg] at hr
    exact hr
  exact ⟨hp, this, this ▸ hc⟩

/-- The challenge that a counter gives, if it is valid. -/
def valid (h : Dg) (i : Fin (2 ^ 32)) : Option s.G.Chal := (val (tab H) ((Cipher.chain (PP s)).last h i)).filter (· ≠ 0)
def Gives (r : Option U128) (x : Option s.G.Chal) : Prop :=
  match r, x with | some c, some x => ChalIs s c x | none, none => True | _, _ => False
@[step] theorem puzzle_challenge_spec (z : Puzzle) {h} (hz : PuzzleIs H z h) (i : U32) :
    z.challenge i ⦃ r => Gives r (valid (H := H) h ⟨i.val, i.hBounds⟩) ⦄ := by
  unfold Puzzle.challenge
  obtain ⟨hp, hh, hk⟩ := hz
  obtain ⟨-, -, h1, h2, -⟩ := s.bounds Unit
  step as ⟨j, hj⟩
  step as ⟨b, hb⟩
  step with o_one256 _ _ _ hk as ⟨y, hy⟩
  step as ⟨t, ht⟩
  have e : blk y = ctr H h i.val := by rw [hy, hb, blk_num, hj, ctr]; simp
  simp only [valid, Cipher.chain, val_bind, tab_aes256, ← e]
  split
  · rename_i c
    rw [if_pos (by simpa [ht] using c)]
    step as ⟨a, ha⟩
    step with o_delta as ⟨o, ho⟩
    step as ⟨o', ho'⟩
    step as ⟨u, hu⟩
    step as ⟨n, hn⟩
    step as ⟨v, hv⟩
    step as ⟨r, hr⟩
    have w : bytes a.val = word i.val := by
      refine ext_bitAt (by simp) fun k hk => ?_
      have : k < 32 := by simpa using hk
      have l : k / 8 < i.bv.toLEBytes.length := by simp; omega
      have := BitVec.toLEBytes_getElem_testBit i.bv (k / 8) (k % 8) l (by omega)
      rw [word, bitAt_pack, if_pos (by omega), bitAt, ha, bit, bit, List.getD_eq_getElem _ _ (by simpa using l)]
      simp only [bytes, List.getElem_map, byte_val, show 8 * (k / 8) + k % 8 = k by omega] at this ⊢
      exact if_congr (Bool.eq_iff_iff.1 this) rfl rfl
    have lt : v.val < 2 ^ s.b := by rw [hv, hn]; exact Nat.mod_lt _ (by positivity)
    have k : ChalIs s v (tab H (.inl (.delta h ⟨i.val, i.hBounds⟩))) := ⟨lt, fun q => by
      have l : chalAt s q < s.b := pos_lt s _
      rw [tab_delta _ _ _ l, ← hh, str_dg, ← w, ← ho, hv, hn, bit, Nat.testBit_mod_two_pow, decide_eq_true l, Bool.true_and,
        ← bit, hu, if_pos (by simp; omega), ho', to_slice_val]
      rfl⟩
    rw [val_map, val_hash, hr]
    by_cases c : v.val = 0
    · rw [if_neg (by simp [c]), Option.filter_eq_none_iff.2 fun _ e => by cases e; simpa using k.zero_iff.1 c]; trivial
    · rw [if_pos ⟨c, lt⟩, Option.filter_some, if_pos (by simpa using k.zero_iff.not.1 c)]; exact k
  · rename_i c
    rw [if_neg (by simpa [ht] using c)]
    simp [Gives]
end VrfRefine.AsconVrf
