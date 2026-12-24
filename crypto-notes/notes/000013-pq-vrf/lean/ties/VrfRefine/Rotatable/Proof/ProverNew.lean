import VrfRefine.Rotatable.Proof.ProverFirst
/-! # The prover up to the inner protocol -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats)
open Common (Bytes)
open Rust Finset Vrf.Vole.Gadget Vrf.Vole.Shape Classical
variable {cap : ℕ} {g : Table cap} {T R' J W : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists K (Empty ⊕ T) R' J W z}
variable {F : Form cap L} {N : ℕ} {Q : Type}

/-- The prover holds the tree with the tops `top`, the first message f, the values u and the tags t of the model's run. -/
structure Committed (g : Table cap) (F : Form cap L) (s : L.St) (v : Bits T) (co : ℕ → Word 128) (P : vole.Prover)
    (top : Word 128 × Word 128) (f : (shape T z).First) (u t : ℕ → K) : Prop where
  salt : wd P.salt = co 0
  tree : P.tree.val.length = 45056 ∧ Closed g (co 0) (seedsOf P.tree.val) ∧
    seedsOf P.tree.val 2 = some top.1 ∧ seedsOf P.tree.val 3 = some top.2
  values : P.values.val.map fe = (List.range (F.ℓ + 8 + pads z + 4)).map u
  tags : P.tags.val.map fe = (List.range (F.ℓ + 8 + pads z + 4)).map t
  coms : P.first.commitments.val.length = 22528 ∧
    ∀ i : Fin 11, ∀ j < 2048, dig P.first.commitments.val[2048 * i.val + j]! = (f.1 i (bits Fin.val j)).val
  fix : P.first.corrections.val.map (num ·.val) = (List.ofFn fun i : Fin 11 => numb F.at' (f.2.1.1 ⟨i, trivial⟩)) ∧
    ∀ s ∈ P.first.corrections.val, Sized F.ℓ s.val
  garbled : P.first.garbled.val.map (num ·.val) = (byProduct fun e => numb maskNo (f.2.2 e)) ∧
    ∀ s ∈ P.first.garbled.val, Sized (masks z) s.val
  slopes : P.line_slopes.val.map fe = (List.range 4).map (lineOf g (firstOf F g s (co 0) f) (F.ℓ + 8 + pads z) u)
  second : dig P.second = out g (.second (firstOf F g s (co 0) f)
    (words fun r : Fin 4 => lineOf g (firstOf F g s (co 0) f) (F.ℓ + 8 + pads z) u r)
    (words fun r : Fin 4 => lineOf g (firstOf F g s (co 0) f) (F.ℓ + 8 + pads z) t r)) 0 256
  model : ∀ tell, val g ((F.ops co).prove (s, (), tell) (Sum.elim 0 v)) = val g (after (F.ops co) s ()
    (tell fun a => u (F.ℓ + 8 + padNo a)) (Sum.elim 0 v ∘ .inl) (co 0) (co 0) top f (tagsOf F u) (tagsOf F t))
/-- After the first two messages: the second digest, and the pads by their places. -/
def Started (g : Table cap) (F : Form cap L) (s : L.St) (w : Bits T) (c : ℕ → Word 128) (P : vole.Prover) : Prop :=
  ∃ top f u t, Committed g F s w c P top f u t
theorem Fills.bit_at {ι : Type} [Fintype ι] {pos : ι → ℕ} {n} (h : Fills pos n) (f : ℕ → F2) :
    bit (Bytes.numb pos fun k => f (pos k)) = lowBits n f := funext fun i => by
  simp only [lowBits]
  split_ifs with l
  · obtain ⟨k, rfl⟩ := h.onto i l; exact Rotatable.bit_numb h.inj _ k
  · exact bit_numb_of_not h.inj _ fun k e => l (e ▸ h.lt k)
theorem Strings.nums {l k n f} (h : Strings l k n f) (x : ℕ → ℕ) (e : ∀ i < k, f i = bit (x i)) :
    l.map (num ·.val) = (List.range k).map x := map_range_of_get h.length fun i hi => by
  obtain ⟨a, b, -⟩ := h.get hi
  rw [getElem!_pos l i a]; exact eq_of_bit (congrFun (b.trans (e i hi)))
theorem values_spec {x n com tot row} (hx : Expanded x n com tot row) (w : Slice U64) (hw : Sized x.shape.witness_bits.val w.val)
    (c : Slice U128) (co : ℕ → Word 128) (hco : nats c.val = (List.range (14 + x.shape.pads.val)).map fun i => (co i).val)
    (m : Usize) (hm : m.val = 8 + x.shape.pads.val + 4) :
    (do let a ← vole.Prover.new_loop0 ⟨0#usize, x.shape.witness_bits⟩ w (alloc.vec.Vec.new _)
        vole.Prover.new_loop1 ⟨0#usize, m⟩ c x a) ⦃ r => r.val.map fe = (List.range (x.shape.witness_bits.val + m.val)).map
      (stack x.shape.witness_bits.val (fun i => algebraMap F2 K (bit (num w.val) i)) (maskAt tot co x.shape.witness_bits.val)) ⦄ := by
  have := hx.small.bits; have := hx.small.pads; have := usize_big
  obtain ⟨lc, gc⟩ := map_range_get (abs := UScalar.val) hco
  unfold Sized at hw
  refine WP.spec_bind (append_loop _ fe (fun i => algebraMap F2 K (bit (num w.val) i)) (fun _ => True) _ (alloc.vec.Vec.new U128) ?_ ?_)
    fun a ⟨l, a1, a2, _⟩ => ?_
  · intro i it it' v hi e hl
    simp only [vole.Prover.new_loop0.body, e, bind_tc_ok]
    step as ⟨b, hb⟩; step as ⟨y, hy⟩; step as ⟨o, ho⟩
    exact ⟨_, _, rfl, ho, hy⟩
  · intro it it' v e; simp [vole.Prover.new_loop0.body, e]
  have la : a.val.length = x.shape.witness_bits.val := by rw [a1]; simpa using congrArg List.length a2
  refine WP.spec_mono (append_loop _ fe (maskAt tot co x.shape.witness_bits.val) (fun _ => True) m a ?_ ?_) fun r ⟨l', b1, b2, _⟩ => by
    rw [b1, a1, List.map_append, b2, ← map_col, ← a2]; rfl
  · intro i it it' v hi e hl
    simp only [vole.Prover.new_loop1.body, e, bind_tc_ok]
    step as ⟨j, hj⟩; step as ⟨y, hy⟩
    step with mask_value_spec hx i (by omega) y as ⟨t, ht⟩
    step as ⟨o, ho⟩
    refine ⟨_, _, rfl, ho, ?_⟩
    rw [ht, maskAt, ← gc _ (by omega), hy, getElem!_pos c.val _ (by omega)]; simp only [hj]
  · intro it it' v e; simp [vole.Prover.new_loop1.body, e]
theorem prover_new_spec [X : Ext] (hX : Computes X g) (hc : 2 ^ 25 ≤ cap) (hF : Numbered g F N) {I : vole.Relation Q vole.ring.Polynomial}
    {x : Q} {s} (hI : ∀ t, Implements g I (polyVal t) polyDeg x F N s) (w : Slice U64) (v : Bits T)
    (hw : Sized F.ℓ w.val ∧ num w.val = numb F.at' v) (c : Slice U128) (co : ℕ → Word 128)
    (hco : nats c.val = (List.range (14 + pads z)).map fun i => (co i).val) :
    vole.Prover.new I x w c ⦃ P => Started g F s v co P ⦄ := by
  have := hF.nq; have := hF.short; have := hF.few; have := usize_big
  obtain ⟨lc, gc⟩ := map_range_get (abs := UScalar.val) hco
  unfold vole.Prover.new
  have sp := (hI 0).shape
  step with sp as ⟨h, h1, h2⟩
  step as ⟨σ, hσ⟩
  have hσ : wd σ = co 0 := Fin.ext (by rw [← gc 0 (by omega), getElem!_pos c.val 0 (by omega), hσ]; rfl)
  have hσ' : σ.val = (co 0).val := congrArg Fin.val hσ
  step as ⟨a, ha⟩; step as ⟨r, hr⟩; step as ⟨b, hb⟩
  have hr : wd r = co 1 := Fin.ext (by rw [← gc 1 (by omega), getElem!_pos c.val 1 (by omega), hr]; rfl)
  have na : nats a.val = [1] := by simp [ha, nats]
  step with grow_spec hX σ a b (by simp [ha, hb]) (by simp [na]) (by simp [na]) (fun _ => False) (fun _ => id) (fun _ => False.elim)
    as ⟨t, t1, t2, _, t4⟩
  have t4 : seedsOf t.val 1 = some (co 1) := by simpa [na, hb, hr] using t4 1
  rw [hσ] at t2
  step with expansion_new_spec hX hc h (hF.small ⟨h1, h2⟩) σ t.deref (by simpa) 0#u128 as ⟨y, y1, y2⟩
  simp only [deref_val, hσ'] at y2
  generalize htot : (fun i => ∑ j ∈ range 2048, _ : ℕ → ℕ → F2) = tot at y2
  generalize hrow : (fun i => ∑ j ∈ range 2048, _ : ℕ → ℕ → F2) = row at y2
  obtain ⟨top, f, e0, e1, e2, e3, e4⟩ := prove_val (F := F) (n := (F.tape + 63) / 64) t2 t4 (by omega) s v htot hrow
  simp only [← hw.2] at e2 e3 e4
  clear htot hrow
  subst y1
  obtain ⟨m, em, hm⟩ := WP.spec_imp_exists (masks_spec y.shape (by omega))
  have vs := values_spec y2 w (h1 ▸ hw.1) c co (h2 ▸ hco) m hm
  simp only [em, bind_tc_ok]
  rw [← bind_assoc]
  refine WP.spec_bind vs fun u hu => ?_
  rw [hm, h1, h2] at hu
  obtain ⟨lu, gu⟩ := map_range_get hu
  step as ⟨k, hk, _⟩
  have lw : bit (num w.val) = lowBits F.ℓ (bit (num w.val)) := by rw [hw.2]; exact (fills_at F).bit_numb v
  simp only [global_simps]
  step with garble_spec hX hc hF y2 ⟨h1, h2⟩ σ w hw.1 lw k (y := maskAt tot co F.ℓ) (by
    rw [hk, h1, List.map_drop, hu, ← map_col, List.drop_left' (by simp)]; rfl) as ⟨sh, ga, s1, s2⟩
  step with tags_spec y2 sh.deref (by rw [h2, deref_val]; exact s1) as ⟨tg, htg⟩
  step with layout_spec hF _ ⟨h1, h2⟩ as ⟨lay, hlay⟩
  step with corrections_spec y2 w (h1 ▸ hw.1) as ⟨fx, hfx⟩
  rw [h1, h2] at htg; rw [h1] at hfx; rw [hσ'] at s1 s2 htg
  step with (hI 0).first ⟨σ, lay, y.commitments, fx, ga⟩ (fun a m => by
    have := hw.1
    rcases List.mem_append.1 m with m | m
    · have := hfx.2 a m; unfold Short Sized at *; omega
    · have := s2.2 a m; unfold Short masks at *; omega) as ⟨d, hd⟩
  have c1 : ∀ i : Fin 11, ∀ j < 2048, dig y.commitments.val[2048 * i.val + j]! = (f.1 i (bits Fin.val j)).val := fun i j hj => by
    rw [y2.coms i i.2 j hj, e1, index_bits, Nat.mod_eq_of_lt hj]
  have c2 : fx.val.map (num ·.val) = List.ofFn fun i : Fin 11 => numb F.at' (f.2.1.1 ⟨i, trivial⟩) := by
    rw [hfx.nums (fun i => numb F.at' fun k => (tot i + bit (num w.val)) (F.at' k)) fun i _ => by
      rw [(fills_at F).bit_at, lowBits_add, ← lw], ← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
    exact List.map_congr_left fun i _ => by rw [e2]; rfl
  have c3 : ga.val.map (num ·.val) = byProduct fun e => numb maskNo (f.2.2 e) := by
    simp only [e3]
    exact (s2.nums _ fun i _ => by rw [fills_mask.bit_at, lowBits_add, lowBits_add, hashed, hashed, ← low_out, ← low_out]).trans
      (byProduct_eq fun e => numb maskNo fun m => (hashed g F (co 0) e (labelAt row e + bit (num w.val)) +
        hashed g F (co 0) e (labelAt row e) + fun i => formAt e (maskAt tot co F.ℓ i)) (maskNo m)).symm
  rw [← firstOf_eq F s _ f hlay y2.length c1 c2 c3, hσ] at hd
  rw [show F.ℓ + (8 + pads z + 4) = F.ℓ + 8 + pads z + 4 by omega] at hu htg
  step with line_check_spec hX d u.deref (deref_val u ▸ hu) as ⟨α, hα⟩
  step with line_check_spec hX d tg.deref (deref_val tg ▸ htg) as ⟨β, hβ⟩
  step with second_hash_spec hX d α.deref β.deref as ⟨d2, hd2⟩
  rw [deref_val, deref_val, hα, hβ, hd, ← words_range _ _ fun _ => rfl, ← words_range _ _ fun _ => rfl] at hd2
  refine ⟨top, f, _, _, hσ, ⟨t1, t2, e0⟩, hu, htg, ⟨y2.length, c1⟩, ⟨c2, fun a m => (hfx.2 a m).trans hw.1⟩, ⟨c3, s2.2⟩, hd ▸ hα, hd2,
    fun tell => (e4 tell).trans ?_⟩
  simp only [stack, add_assoc, Nat.not_lt.2 (Nat.le_add_right ..), if_false, Nat.add_sub_cancel_left]
theorem sender_spec (hF : Numbered g F N) {s v co P} (hP : Started g F s v co P) (h : vole.proof.Shape)
    (e : h.witness_bits.val = F.ℓ ∧ h.pads.val = pads z) : vole.Prover.sender P h
    ⦃ S => S.transcript = P.second ∧ S.sent.val = [] ∧ S.pads.val.length = pads z ∧
      ∀ i < pads z, S.pads.val[i]! = P.values.val[F.ℓ + 8 + i]! ⦄ := by
  obtain ⟨_, _, _, _, hP⟩ := hP
  have := (map_range_get hP.values).1; have := hF.short; have := hF.few; have := usize_big
  unfold vole.Prover.sender
  step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨p, p1, p2⟩
  step with alloc.slice.Slice.to_vec_spec arch.poly.Gf128.Insts.CoreCloneClone p (fun x _ => rfl) as ⟨p', hp'⟩
  have pv : p'.val = (P.values.val.drop (F.ℓ + 8)).take (pads z) := by
    rw [← slice_val, ← hp', p1, List.slice, hb, ha, e.1, e.2]; simp
  simp only [vole.channel.Sender.new]
  refine (WP.spec_ok _).2 ⟨rfl, rfl, by simp [pv]; omega, fun i hi => ?_⟩
  simp only [pv]; rw [List.getElem!_take_of_lt _ _ _ hi, List.getElem!_drop]
end VrfRefine.Rotatable
