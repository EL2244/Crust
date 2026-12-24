import VrfRefine.Rotatable.Proof.Expansion
/-! # Masks and tags, by numbers -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats)
open Common (Bytes)
open Rust Finset
variable {x : vole.expansion.Expansion} {n com tot row}

theorem mask_value_spec (hx : Expanded x n com tot row) (m : Usize) (hm : m.val < 8 + x.shape.pads.val + 4) (c : U128) :
    vole.expansion.Expansion.mask x m c ⦃ r => fe r = G.free (bits (121 + ·.val) c.val) +
      ∑ p ∈ range 121, tot (p / 11) (x.shape.witness_bits.val + 11 * m.val + p % 11) • liftAt p ⦄ := by
  unfold vole.expansion.Expansion.mask
  simp only [global_simps]
  have := hx.small.words; have := hx.small.bits; have := hx.small.pads; have := usize_big
  step as ⟨o, ho⟩; step as ⟨s, hs⟩
  refine WP.spec_mono (sum_loop _ fe (fun p => tot (p / 11) (x.shape.witness_bits.val + 11 * m.val + p % 11) • liftAt p)
    (fun _ => True) 121#usize s trivial ?_ ?_) fun r h => by rw [h.1, hs]; rfl
  · intro i it it' v hi e _
    have hi : i.val < 121 := hi
    obtain ⟨l0, a0, b0⟩ := hx.totals.get (i := i.val / 11) (by omega)
    simp only [vole.expansion.Expansion.mask_loop.body, e, bind_tc_ok, global_simps]
    step*
    · simp [*]; omega
    simp [*, ← a0, fn]
  · intro it it' v e; simp [vole.expansion.Expansion.mask_loop.body, e]
def witnessTag (row : ℕ → ℕ → F2) (k : ℕ) : K := ∑ p ∈ range 121, row p k • liftAt p
def maskTag (row z : ℕ → ℕ → F2) (ℓ m : ℕ) : K := ∑ p ∈ range 121, ∑ j ∈ range 11, row p (ℓ + 11 * m + j) • residueAt (p / 11) (p % 11 + j) +
  ∑ e ∈ range 312, z e m • weightAt e
theorem witness_tag_spec (hx : Expanded x n com tot row) (k : Usize) (hk : k.val < x.shape.witness_bits.val) :
    vole.expansion.Expansion.witness_tag x k ⦃ r => fe r = witnessTag row k.val ⦄ := by
  unfold vole.expansion.Expansion.witness_tag
  simp only [global_simps]
  have := hx.small.words
  step as ⟨s, hs⟩
  refine WP.spec_mono (sum_loop _ fe (fun p => row p k.val • liftAt p) (fun _ => True) 121#usize s trivial ?_ ?_)
    fun r h => by rw [h.1, hs, zero_add]; rfl
  · intro i it it' v hi e _
    have hi : i.val < 121 := hi
    obtain ⟨l0, a0, b0⟩ := hx.rows.get hi
    simp only [vole.expansion.Expansion.witness_tag_loop.body, e, bind_tc_ok]
    step*
    · simp [*]; omega
    simp [*, ← a0, fn]
  · intro it it' v e; simp [vole.expansion.Expansion.witness_tag_loop.body, e]
theorem mask_tag_spec (hx : Expanded x n com tot row) (s : Slice (alloc.vec.Vec U64)) {z}
    (hs : Strings s.val 312 ((8 + x.shape.pads.val + 4 + 63) / 64) z) (m : Usize) (hm : m.val < 8 + x.shape.pads.val + 4) :
    vole.expansion.Expansion.mask_tag x s m ⦃ r => fe r = maskTag row z x.shape.witness_bits.val m.val ⦄ := by
  unfold vole.expansion.Expansion.mask_tag
  simp only [global_simps]
  have := hx.small.words; have := hx.small.bits; have := hx.small.pads; have := usize_big
  step as ⟨o, ho⟩; step as ⟨t, ht⟩
  refine WP.spec_bind (sum_loop _ fe (fun p => ∑ j ∈ range 11, row p (o.val + j) • residueAt (p / 11) (p % 11 + j)) (fun _ => True)
    121#usize t trivial ?_ ?_) fun u ⟨hu, _⟩ => ?_
  · intro i it it' v hi e _
    have hi : i.val < 121 := hi
    obtain ⟨l0, a0, b0⟩ := hx.rows.get hi
    simp only [vole.expansion.Expansion.mask_tag_loop0.body, e, bind_tc_ok, global_simps]
    refine WP.spec_bind (sum_loop _ fe (fun j => row i.val (o.val + j) • residueAt (i.val / 11) (i.val % 11 + j)) (fun _ => True)
      11#usize v trivial ?_ ?_) fun w ⟨hw, _⟩ => ?_
    · intro j it it' v hj e _
      have hj : j.val < 11 := hj
      simp only [vole.expansion.Expansion.mask_tag_loop0_loop0.body, e, bind_tc_ok]
      step*
      · simp [*]; omega
      simp [*, ← a0, fn]
    · intro it it' v e; simp [vole.expansion.Expansion.mask_tag_loop0_loop0.body, e]
    exact ⟨_, rfl, hw, trivial⟩
  · intro it it' v e; simp [vole.expansion.Expansion.mask_tag_loop0.body, e]
  refine WP.spec_mono (sum_loop _ fe (fun e => z e m.val • weightAt e) (fun _ => True) 312#usize u trivial ?_ ?_)
    fun r h => by rw [h.1, hu, ht, zero_add, ho]; rfl
  · intro i it it' v hi e _
    have hi : i.val < 312 := hi
    obtain ⟨l0, a0, b0⟩ := hs.get hi
    simp only [vole.expansion.Expansion.mask_tag_loop1.body, e, bind_tc_ok]
    step*
    · simp [*]; omega
    simp [*, ← a0, fn]
  · intro it it' v e; simp [vole.expansion.Expansion.mask_tag_loop1.body, e]
/-- Entry i of a column: ℓ entries of the witness, then those of the masks. -/
def stack (ℓ : ℕ) (a b : ℕ → K) (i : ℕ) : K := if i < ℓ then a i else b (i - ℓ)
theorem map_col (ℓ m : ℕ) (a b : ℕ → K) : (List.range ℓ).map a ++ (List.range m).map b = (List.range (ℓ + m)).map (stack ℓ a b) := by
  rw [List.range_add, List.map_append, List.map_map]
  congr 1 <;> refine List.map_congr_left fun i h => ?_
  · exact (if_pos (List.mem_range.1 h)).symm
  · simp [stack]
theorem tags_spec (hx : Expanded x n com tot row) (s : Slice (alloc.vec.Vec U64)) {z}
    (hs : Strings s.val 312 ((8 + x.shape.pads.val + 4 + 63) / 64) z) : vole.expansion.Expansion.tags x s ⦃ r =>
      r.val.map fe = (List.range (x.shape.witness_bits.val + (8 + x.shape.pads.val + 4))).map
        (stack x.shape.witness_bits.val (witnessTag row) (maskTag row z x.shape.witness_bits.val)) ⦄ := by
  unfold vole.expansion.Expansion.tags
  have := hx.small.bits; have := hx.small.pads; have := usize_big
  refine WP.spec_bind (append_loop _ fe (witnessTag row) (fun _ => True) x.shape.witness_bits (alloc.vec.Vec.new U128) ?_ ?_) fun a ⟨l, a1, a2, _⟩ => ?_
  · intro i it it' v hi e hl
    simp only [vole.expansion.Expansion.tags_loop0.body, e, bind_tc_ok]
    step with witness_tag_spec hx i hi as ⟨t, ht⟩
    step as ⟨w, hw⟩
    exact ⟨_, _, rfl, hw, ht⟩
  · intro it it' v e; simp [vole.expansion.Expansion.tags_loop0.body, e]
  step as ⟨m, hm⟩
  have la : a.val.length = x.shape.witness_bits.val := by rw [a1]; simpa using congrArg List.length a2
  refine WP.spec_mono (append_loop _ fe (maskTag row z x.shape.witness_bits.val) (fun _ => True) m a ?_ ?_) fun r ⟨l', b1, b2, _⟩ => by
    rw [b1, a1, List.map_append, b2, hm, ← map_col, ← a2]; rfl
  · intro i it it' v hi e hl
    simp only [vole.expansion.Expansion.tags_loop1.body, e, bind_tc_ok]
    step with mask_tag_spec hx s hs i (by omega) as ⟨t, ht⟩
    step as ⟨w, hw⟩
    exact ⟨_, _, rfl, hw, ht⟩
  · intro it it' v e; simp [vole.expansion.Expansion.tags_loop1.body, e]
end VrfRefine.Rotatable
