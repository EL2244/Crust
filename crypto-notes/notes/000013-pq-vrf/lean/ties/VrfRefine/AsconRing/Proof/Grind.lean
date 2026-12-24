import VrfRefine.AsconRing.Proof.Lines
/-! # The proof of work -/
set_option linter.unusedSectionVars false
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar Classical Finset ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math
open VrfRefine.Primitives (el)
open Common (Bytes)
open voleith.challenge voleith.gadget.tables
variable [X : Ext] {u : params.Suite} {T : Tables}

omit X in
theorem delta_spec (c : U128) : Challenge.delta c ⦃ d => el d = G.lift (chal c.val 0) ⦄ := by
  unfold Challenge.delta
  simp only [lift, bind_tc_ok]
  refine spec_mono (subset_sum_spec _ _ (by simp)) fun y hy => ?_
  rw [hy, lift_eq, to_slice_val, show LIFT.val.length = 121 from LIFT.property, ← sum_row']
  exact sum_congr rfl fun p _ => by rw [chal, zero_add]; rfl
/-- The two answers for a counter. -/
noncomputable abbrev work (T : Tables) (h : BitVec 256) (i : Fin (2 ^ 32)) : ℕ := (T.g (.grind h i)).val
noncomputable abbrev drawn (T : Tables) (h : BitVec 256) (i : Fin (2 ^ 32)) : G.Chal := T.g (.delta h i)
theorem follows_spec (hX : Computes X u T) (c : U128) (h) (n : U32) (i : Fin (2 ^ 32)) (hi : i.val = n.val) : Challenge.follows c h n ⦃ r =>
    r = true ↔ (work T (digest h) i < 128 ∧ drawn T (digest h) i = chal c.val 0) ∧ work T (digest h) i = c.val / 2 ^ 121 ⦄ := by
  unfold Challenge.follows
  simp only [lift, bind_tc_ok, params.GRINDING_BITS]
  have e : (UScalar.cast .U64 n).val = n.val := by simp
  have : oracle.grinding h (UScalar.cast .U64 n) ⦃ _ ⦄ := hX.grind h _ (by scalar_tac)
  step with this as ⟨b, w, hb⟩
  obtain ⟨h1, h2⟩ := hb 0 (by omega) i (by omega)
  step as ⟨x, hx⟩
  step as ⟨m, hm, _⟩
  have hm : m.val = 512 := by rw [hm]; simp [U64.size, U64.numBits]
  step as ⟨y, hy⟩
  rw [hm, bang hx] at hy
  have := c.hBounds
  have := (b.val[0]!).hBounds
  simp only [UScalarTy.numBits] at *
  rw [work, drawn, ← h1, ← h2, chal_eq]
  split
  · step as ⟨z, hz⟩
    have : y.val = 0 := by scalar_tac
    rw [decide_eq_true_iff, bang hz, UScalar.eq_equiv]; omega
  · have : y.val ≠ 0 := by scalar_tac
    exact (spec_ok _).2 (iff_of_false (by simp) (by omega))
/-- The counter passes, and its challenge is allowed. -/
def Serves (T : Tables) (h : BitVec 256) (i : Fin (2 ^ 32)) : Prop := work T h i < 128 ∧ Allowed (drawn T h i)
/-- What a search returns: the first counter that serves, with its challenge and work, or none if no counter below b serves. -/
def Found (T : Tables) (h : BitVec 256) (b : ℕ) : Option (U32 × U128) → Prop
  | none => ∀ i, i.val < b → ¬ Serves T h i
  | some (n, c) => ∃ i, i.val = n.val ∧ Serves T h i ∧ (∀ j < i, ¬ Serves T h j) ∧ drawn T h i = chal c.val 0 ∧ work T h i = c.val / 2 ^ 121
theorem search_spec (hX : Computes X u T) (h) (f : U64) (hf : f.val + 8 ≤ 2 ^ 32) (h0 : Found T (digest h) f.val none) :
    Challenge.search h f ⦃ Found T (digest h) (f.val + 8) ⦄ := by
  unfold Challenge.search
  have : oracle.grinding h f ⦃ _ ⦄ := hX.grind h _ (by omega)
  step with this as ⟨b, w, hb⟩
  unfold Challenge.search_loop
  refine loop.spec_decr_nat (fun x => 8 - x.start.val) (fun x => x.end.val = 8 ∧ x.start.val ≤ 8 ∧ Found T (digest h) (f.val + x.start.val) none)
    _ _ _ ?_ ⟨by simp, by simp, h0⟩
  rintro it ⟨h1, h2, h3⟩
  unfold Challenge.search_loop.body
  by_cases hi : it.start.val < 8
  · obtain ⟨⟨o, it'⟩, e, rfl, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec it (by omega))
    simp only [e, bind_tc_ok, lift]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    obtain ⟨g1, g2⟩ := hb _ hi ⟨f.val + it.start.val, by omega⟩ rfl
    rw [← bang hx] at g1 g2
    rw [← bang hy] at g2
    have := x.hBounds
    simp only [UScalarTy.numBits] at this
    have : Challenge.with_work x y ⦃ r => r = if Serves T (digest h) ⟨f.val + it.start.val, by omega⟩ then some x else none ⦄ := by
      unfold Challenge.with_work
      simp only [params.GRINDING_BITS]
      step as ⟨m, hm, _⟩
      have hm : m.val = 512 := by rw [hm]; simp [U64.size, U64.numBits]
      step as ⟨z, hz⟩
      rw [hm] at hz
      simp only [Serves, work, drawn, ← g1, ← g2]
      split
      · have : z.val ≠ 0 := by scalar_tac
        exact (spec_ok _).2 (if_neg fun h => by omega).symm
      · have : z.val = 0 := by scalar_tac
        exact spec_mono (new_spec x) fun r hr => hr.trans (if_congr (and_iff_right (by omega)).symm rfl rfl)
    step with this as ⟨r, hr⟩
    split at hr <;> subst hr
    · rename_i s
      step as ⟨n, hn⟩
      have hn : n.val = f.val + it.start.val := by rw [hn, usize_cast_u64]
      exact ⟨_, by rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp; omega), hn], s, fun j hj => h3 j hj, g1.symm,
        by have := s.1; rw [work, ← g2] at this ⊢; omega⟩
    · rename_i s
      refine (spec_ok _).2 ⟨by rw [← h1, ← e2], by omega, fun j hj => ?_, by omega⟩
      by_cases c : j.val < f.val + it.start.val
      · exact h3 j c
      · rwa [show j = ⟨f.val + it.start.val, by omega⟩ from Fin.ext (by dsimp only at hj ⊢; omega)]
  · obtain ⟨⟨o, it'⟩, e, rfl, rfl⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ((show it'.start.val = 8 by omega) ▸ h3)
theorem grind_spec (hX : Computes X u T) (h) : Challenge.grind h ⦃ Found T (digest h) (2 ^ 32) ⦄ := by
  unfold Challenge.grind Challenge.grind_loop
  refine loop.spec_decr_nat (fun x => 2 ^ 32 - x.val) (fun x => x.val % 8 = 0 ∧ x.val ≤ 2 ^ 32 ∧ Found T (digest h) x.val none)
    _ _ _ ?_ ⟨by simp, by simp, fun i hi => by simp at hi⟩
  rintro f ⟨h1, h2, h3⟩
  simp only [Challenge.grind_loop.body, lift, bind_tc_ok, backend.BATCH]
  step as ⟨m, hm, _⟩
  have hm : m.val = 2 ^ 32 := by rw [hm]; simp [U64.size, U64.numBits]
  split
  · have : f.val < 2 ^ 32 := by scalar_tac
    step with search_spec hX h f (by omega) h3 as ⟨o, ho⟩
    rcases o with _ | o
    · have : (UScalar.cast .U64 8#usize).val = 8 := usize_cast_u64 _
      step as ⟨f', hf⟩
      exact ⟨by omega, by omega, by rwa [hf, this], by omega⟩
    · exact (spec_ok _).2 ho
  · exact (spec_ok _).2 ((show f.val = 2 ^ 32 by scalar_tac) ▸ h3)

omit X
/-- The model's search takes the first counter that serves. -/
theorem val_search {O : Ops (S := W.S) W.R Point Pt.Ans} (g) (h : O.C.D) (reveal : G.Chal → Common.Prog Point Pt.Ans (Option O.T.Open))
    (p : Fin O.C.counters → Prop) [DecidablePred p] (δ : Fin O.C.counters → G.Chal) (o : G.Chal → O.T.Open) (P : Fin O.C.counters → Prop)
    (last : ∀ i, Vrf.Vole.val g (O.C.last h i) = if p i then some (δ i) else none)
    (rev : ∀ c, Vrf.Vole.val g (reveal c) = if (opened c).length ≤ 106 then some (o c) else none) (hP : ∀ i, P i ↔ p i ∧ Allowed (δ i))
    (l : List (Fin O.C.counters)) : Vrf.Vole.val g (O.search h reveal l) = (l.find? P).map fun i => (i, δ i, o (δ i)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [Ops.search, val_bind, last, List.find?_cons]
    by_cases a : p i
    · rw [if_pos a]; dsimp only
      by_cases b : δ i = 0
      · rw [if_pos b, ih, decide_eq_false fun x => ((hP i).1 x).2.1 b]
      · rw [if_neg b, val_bind, rev]
        by_cases c : (opened (δ i)).length ≤ 106
        · rw [if_pos c, decide_eq_true ((hP i).2 ⟨a, b, c⟩)]; rfl
        · rw [if_neg c, decide_eq_false fun x => c ((hP i).1 x).2.2]; exact ih
    · rw [if_neg a, decide_eq_false fun x => a ((hP i).1 x).1]; exact ih
theorem find_first {n : ℕ} {P : Fin n → Prop} {i : Fin n} (h : P i) (h' : ∀ j < i, ¬ P j) : (List.finRange n).find? P = some i :=
  List.find?_eq_some_iff_getElem.2 ⟨by simpa, i, by simp, by simp, fun j hj => by simpa using h' ⟨j, by omega⟩ hj⟩
end VrfRefine.AsconRing
