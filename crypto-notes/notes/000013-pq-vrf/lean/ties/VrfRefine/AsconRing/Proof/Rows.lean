import VrfRefine.AsconRing.Proof.Vole
import VrfRefine.AsconRing.Proof.Sums
/-! # Corrections, tags of witness bits, and labels -/
set_option linter.unusedSectionVars false
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar Classical Finset ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math
open VrfRefine.Primitives (el)
open Common (Bytes)
open voleith.vole voleith.gadget.tables

/-- A string with no residues. -/
def bare (w : Vrf.Vole.Bits (Wire c10)) : Str := (Sum.elim 0 w, 0)
theorem strOf_short {n : ℕ} (h : n < 2 ^ 1195) : strOf n = bare fun w => bit n (wire w) :=
  Prod.ext rfl (funext₂ fun _ _ => bit_of_lt h (by omega))
theorem bit_mod {n i k : ℕ} (h : i < k) : bit (n % 2 ^ k) i = bit n i := by simp [bit, Nat.testBit_mod_two_pow, h]
theorem bit_toNat (n i : ℕ) : bit (n.testBit i).toNat 0 = bit n i := by unfold bit; cases n.testBit i <;> rfl
theorem and_one {ty} {x o : UScalar ty} {n i : ℕ} (h : x.val = n >>> i) (ho : o.val = 1) :
    (x &&& o).val = (n.testBit i).toNat ∧ ((x &&& o) = o ↔ bit n i = 1) := by
  have : (x &&& o).val = (n.testBit i).toNat := by
    rw [UScalar.val_and, ho, h, Nat.and_one_is_mod, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
  refine ⟨this, ?_⟩
  rw [UScalar.eq_equiv, this, ho, bit]; cases n.testBit i <;> simp
theorem bit_ne {n i : ℕ} (h : ¬ bit n i = 1) : bit n i = 0 := by unfold bit at *; split <;> simp_all
theorem sum_lead {M : Type} [AddCommMonoid M] {F : Fintype {p : G.Pos // G.lead p.1}} (f : ℕ → M) :
    @Finset.sum _ _ _ (@univ _ F) (fun p => f (row p.1)) = ∑ n ∈ range 121, f n := by convert sum_row' f
theorem corrections_spec {s τ} (h : Totalled s τ) (w : Array U64 19#usize) (hw : words w.val < 2 ^ 1195) : TapeSums.corrections s w
    ⦃ c => (∀ a ∈ c.val, words a.val < 2 ^ 1195) ∧ ∀ (i : Fin 11) k, label c.val[i.val]! k = label w k + (∑ j, strAt τ i j).1 (.inr k) ⦄ := by
  unfold TapeSums.corrections TapeSums.corrections_loop
  have hl := h.1
  refine spec_mono (fill_loop _ (fun i x => words x.val = words w.val ^^^ words s.totals.val[i]!.val % 2 ^ 1195) _ _ _
    (by simp) (by simp) ?_ ?_) fun r hr => ⟨fun a ha => ?_, fun i k => ?_⟩
  · intro i it it' x _ hi e _ h2
    have hi : i.val < 11 := by simpa using hi
    simp only [TapeSums.corrections_loop.body, e, bind_tc_ok]
    step as ⟨b, back, hb, hb'⟩
    subst hb'
    step as ⟨b1, hb1⟩
    step as ⟨b2, hb2⟩
    step as ⟨b3, hb3⟩
    have := h2 i.val (.inr le_rfl)
    rw [← bang hb, getElem!_pos _ _ (by simpa), List.getElem_of_eq (Array.repeat_val ..), List.getElem_replicate] at this
    exact ⟨b3, by rw [hb3, hb2, bang hb1, this], rfl⟩
  · intro it it' x e
    simp [TapeSums.corrections_loop.body, e]
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    rw [← getElem!_pos r.val i hi, hr.1 i (by simp) (by simpa using hi)]
    exact Nat.xor_lt_two_pow hw (Nat.mod_lt _ (Nat.two_pow_pos _))
  · rw [label, hr.1 i (by simp) (by simp), bit_xor, bit_mod (wire_lt k), ← h.2 i]; rfl
theorem correct_spec {s r τ} (hr : Rowed s r) (ht : Totalled s τ) (f : Array (Array U64 19#usize) 11#usize)
    (hf : ∀ a ∈ f.val, words a.val < 2 ^ 1195) (c : U128) : TapeSums.correct s f c ⦃ s' => Rowed s' fun p =>
      (r p : Str) + bit c.val (row p) • (∑ j, strAt τ p.1 j + bare (label f.val[p.1.val]!)) ⦄ := by
  unfold TapeSums.correct
  simp only [CHALLENGE_BITS_eq, bind_tc_ok]
  unfold TapeSums.correct_loop
  have hl := ht.1
  refine index_loop _ (fun k x => x.totals = s.totals ∧ x.rows.val.length = 121 ∧ ∀ q < 121, str x.rows.val[q]! = str s.rows.val[q]! +
    if q < k then bit c.val q • (str s.totals.val[q / 11]! + strOf (words f.val[q / 11]!.val)) else 0) _ _ _ _ (by simp)
    ⟨rfl, hr.1, by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2, h3⟩
    have hi : i.val < 121 := by simpa using hi
    simp only [TapeSums.correct_loop.body, e, bind_tc_ok, voleith.challenge.Challenge.bits, lift, params.INDEX_BITS, h1]
    step as ⟨y, hy, _⟩
    have b := (and_one hy (o := 1#u128) rfl).2
    split
    · step as ⟨g, hg⟩
      have hg : g.val = i.val / 11 := hg
      step as ⟨a, back, ha, hb⟩
      subst hb
      step as ⟨a1, ha1⟩
      step as ⟨a2, ha2⟩
      have : i.val < (x.rows.set i a2).val.length := by simp [h2, hi]
      step as ⟨a3, back, ha3, hb⟩
      subst hb
      step as ⟨a4, ha4⟩
      step as ⟨a5, ha5⟩
      step as ⟨a6, ha6⟩
      refine ⟨_, rfl, rfl, by simp [h2], fun q hq => ?_⟩
      simp only [alloc.vec.Vec.set_val_eq] at ha3 ⊢
      by_cases d : q = i.val
      · have := h3 q hq
        rw [if_neg (by omega), add_zero, d, getElem!_pos _ _ (by omega), ← ha] at this
        rw [set_self (by simp; omega) d, d, if_pos (by omega), b.1 ‹_›, one_smul, ← this, ← hg, getElem!_pos s.totals.val _ (by omega), ← ha1,
          getElem!_pos f.val _ (by simp; omega), ← ha4, str, ha6, strOf_xor, ha5, ha3, List.getElem_set_self, ha2, strOf_xor, add_assoc]
      · rw [set_ne (Ne.symm d), set_ne (Ne.symm d), h3 q hq]; congr 1; exact if_congr (by omega) rfl rfl
    · refine (spec_ok _).2 ⟨_, rfl, h1, h2, fun q hq => ?_⟩
      rw [h3 q hq]; congr 1
      by_cases d : q = i.val
      · rw [if_neg (by omega), if_pos (by omega), d, bit_ne fun x => ‹¬ _› (b.2 x), zero_smul]
      · exact if_congr (by omega) rfl rfl
  · rintro it it' x e ⟨h1, h2, h3⟩
    simp only [TapeSums.correct_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h2, fun p => ?_⟩
    have h4 : p.1.val < 11 := p.1.2
    have h5 : p.2.val < 11 := p.2.2
    have h6 : row p / 11 = p.1.val := by unfold row; omega
    have h7 : row p < 121 := by unfold row; omega
    rw [h3 _ h7, if_pos (by simpa using h7), hr.2, h6, ht.2, strOf_short (hf _ (by rw [getElem!_pos _ _ (by simpa)]; exact List.getElem_mem _))]
    unfold label; with_reducible rfl
theorem witness_tag_spec {s r} (h : Rowed s r) (c : Usize) (hc : c.val < 1195) : TapeSums.witness_tag s c
    ⦃ x => ∀ w, wire w = c.val → el x = G.lift fun p => (r p.1).1 (.inr w) ⦄ := by
  unfold TapeSums.witness_tag
  simp only [CHALLENGE_BITS_eq, bind_tc_ok]
  unfold TapeSums.witness_tag_loop
  have hl := h.1
  refine index_loop _ (fun k x => el x = ∑ n ∈ range k, bit (words s.rows.val[n]!.val) c.val • el LIFT.val[n]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e I
    have hi : i.val < 121 := by simpa using hi
    simp only [TapeSums.witness_tag_loop.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    step as ⟨b, hb⟩
    step as ⟨z, hz⟩
    have : z.val ≤ 1 := hz ▸ Bool.toNat_le _
    step as ⟨g, hg⟩
    step as ⟨x', hx⟩
    exact ⟨_, rfl, by rw [sum_range_succ, hx, I, hg, hz, bit_toNat, bang hy, bang hb]⟩
  · rintro it it' x e I
    simp only [TapeSums.witness_tag_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun w hw => ?_⟩
    rw [I, lift_eq]
    exact (sum_row' _).symm.trans (sum_congr rfl fun p _ => by rw [← h.2, ← hw]; rfl)
theorem label_spec {s r} (h : Rowed s r) (f : U128) : voleith.masks.label s f ⦃ l => words l.val < 2 ^ 1195 ∧
    ∀ e : G.E, f = CHALLENGE_FORMS.val[Crt.index e]! → label l = Shape.label (S := W.S) r e ⦄ := by
  unfold voleith.masks.label
  simp only [CHALLENGE_BITS_eq, bind_tc_ok]
  have hl := h.1
  step as ⟨z, hz⟩
  have : voleith.masks.label_loop ⟨0#usize, 121#usize⟩ s f z ⦃ x => str x = ∑ n ∈ range 121, bit f.val n • str s.rows.val[n]! ⦄ := by
    unfold voleith.masks.label_loop
    refine index_loop _ (fun k x => str x = ∑ n ∈ range k, bit f.val n • str s.rows.val[n]!) _ _ _ _ (by simp) (by simp [str, hz, strOf_zero]) ?_ ?_
    · rintro i it it' x hi e I
      have hi : i.val < 121 := by simpa using hi
      simp only [voleith.masks.label_loop.body, e, bind_tc_ok, lift]
      step as ⟨y, hy, _⟩
      have b := (and_one hy (o := 1#u128) rfl).2
      split
      · step as ⟨a, ha⟩
        step as ⟨x', hx⟩
        exact ⟨_, rfl, by rw [sum_range_succ, ← I, b.1 ‹_›, one_smul, str, hx, strOf_xor, bang ha]⟩
      · exact (spec_ok _).2 ⟨_, rfl, by rw [sum_range_succ, ← I, bit_ne fun x => ‹¬ _› (b.2 x), zero_smul, add_zero]⟩
    · rintro it it' x e I
      simp only [voleith.masks.label_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, I⟩
  step with this as ⟨x, hx⟩
  step as ⟨l, hl⟩
  refine ⟨hl ▸ Nat.mod_lt _ (Nat.two_pow_pos _), fun e he => funext fun w => ?_⟩
  have := congrArg (·.1 (.inr w)) hx
  simp only [Prod.fst_sum, Finset.sum_apply] at this
  have cut : ∀ x, W.S.cut x w = x (.inr w) := fun _ => rfl
  rw [label, hl, bit_mod (wire_lt w), Shape.label, cut, Finset.sum_apply]
  refine this.trans ((sum_lead _).symm.trans (sum_congr rfl fun p _ => ?_))
  rw [h.2, he, ← g_eq]; rfl
theorem labels_spec {s r} (h : Rowed s r) : voleith.masks.labels s ⦃ l => l.val.length = 312 ∧ (∀ a ∈ l.val, words a.val < 2 ^ 1195) ∧
    ∀ e : G.E, label l.val[Crt.index e]! = Shape.label (S := W.S) r e ⦄ := by
  unfold voleith.masks.labels
  step as ⟨z, hz⟩
  step as ⟨v, hv⟩
  · rfl
  unfold voleith.masks.labels_loop
  refine index_loop _ (fun k x => x.val.length = 312 ∧ ∀ n < k, words x.val[n]!.val < 2 ^ 1195 ∧
    ∀ e : G.E, Crt.index e = n → label x.val[n]! = Shape.label (S := W.S) r e) _ _ _ _ (by simp)
    ⟨by rw [hv, List.length_replicate]; simp, by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    have hi : i.val < 312 := by simpa using hi
    simp only [voleith.masks.labels_loop.body, e, bind_tc_ok]
    step as ⟨f, hf⟩
    step with label_spec h as ⟨l, l1, l2⟩
    step as ⟨_, back, _, hb⟩
    subst hb
    refine ⟨_, rfl, by simp [h1], fun n hn => ?_⟩
    rw [alloc.vec.Vec.set_val_eq]
    by_cases d : n = i.val
    · rw [set_self (by omega) d]; exact ⟨l1, fun e he => l2 e (by rw [bang hf, he, d])⟩
    · rw [set_ne (Ne.symm d)]; exact h2 n (by omega)
  · rintro it it' x e ⟨h1, h2⟩
    simp only [voleith.masks.labels_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, fun a ha => ?_, fun e => (h2 _ ((index_lt e).trans_eq (by simp))).2 e rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    exact getElem!_pos x.val i hi ▸ (h2 i (by simpa [h1] using hi)).1
end VrfRefine.AsconRing
