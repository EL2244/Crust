import Vrf.Vole.Sound.Numbers
import Vrf.Vole.Sound.Proof.Calls
import Vrf.Vole.Gadget.Main
/-! # The premises of the soundness claims hold together at the page's sizes

The relation asks for bits with w₀^9 = s. It has true statements and false ones. -/
noncomputable section
namespace Vrf.Vole.Real
open Classical Common Gadget Fintype Polynomial Vrf.Math

section Relation
variable {K W : Type} [Field K] [Fintype W] (w₀ : W)
@[reducible] def rel : Rel K W Empty := plain (St := K) (NQ := W) (NH := Unit) (fun _ k x => x k ^ 2 - x k) fun s _ x => x w₀ ^ 9 - s
def say : (rel (K := K) w₀).Say := ((), fun _ _ => ())
theorem graded : (rel (K := K) w₀).Graded 9 :=
  ⟨fun _ _ k w v => ⟨(C (w (.inl k)) + C (v (.inl k)) * X) ^ 2 - (C (w (.inl k)) + C (v (.inl k)) * X), by compute_degree!,
    fun t => by show (_ + t * _) ^ 2 - (_ + t * _) = _; simp [mul_comm t]⟩,
  fun (s : K) _ _ _ w v => ⟨(C (w (.inl w₀)) + C (v (.inl w₀)) * X) ^ 9 - C s, by compute_degree!,
    fun t => by show (_ + t * _) ^ 9 - s = _; simp [mul_comm t]⟩⟩
theorem flat : (rel (K := K) w₀).Flat := plain_flat _ _
theorem boolean : (rel (K := K) w₀).Boolean := fun _ _ _ _ h _ i => sub_eq_zero.1 (h i)
variable [Algebra F2 K]
theorem holds_one : (rel (K := K) w₀).Holds ((1 : K), say w₀) 1 := fun _ =>
  ⟨fun _ => show algebraMap F2 K 1 ^ 2 - algebraMap F2 K 1 = 0 by simp, fun _ _ _ => show algebraMap F2 K 1 ^ 9 - 1 = 0 by simp⟩
theorem holds_bit {s : K} {w} (h : (rel (K := K) w₀).Holds (s, say w₀) w) : s = 0 ∨ s = 1 := by
  have e : algebraMap F2 K (w w₀) ^ 9 = s := sub_eq_zero.1 ((h nofun).2 [()] rfl ())
  have : ∀ b : F2, b = 0 ∨ b = 1 := by decide
  rcases this (w w₀) with b | b <;> simp [← e, b]
end Relation
theorem card_gf : card (Gf 128) = 2 ^ 128 := Gf.card
theorem exists_false {W : Type} [Fintype W] (w₀ : W) : ∃ s : Gf 128, ¬ ∃ w, (rel (K := Gf 128) w₀).Holds (s, say w₀) w := by
  obtain ⟨s, -, h⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := ({0, 1} : Finset (Gf 128))) (t := Finset.univ)
    (Finset.card_le_two.trans_lt (by rw [Finset.card_univ, card_gf]; norm_num))
  exact ⟨s, fun ⟨_, k⟩ => h (by simpa using holds_bit w₀ k)⟩

abbrev Long := Bits (Fin 256)
theorem card_bits (n : ℕ) : card (Bits (Fin n)) = 2 ^ n := by simp [ZMod.card]
@[reducible] def sizes (num k : ℕ) : Sizes := ⟨Long, Unit, Long, Unit, 2 ^ 32, num, 2 ^ k, false, false⟩
theorem page {τ b} (h : (τ, b) ∈ Crt.sets) (F : Form) (e : F.G = Crt.even τ b) (l : F.ln = 4) (d : 2 ^ 256 ≤ card F.z.D) : F.Page b := by
  obtain ⟨x, -, c, -⟩ := Crt.exact_sets _ h
  exact ⟨by rw [e]; exact card_gf, l, by rw [← Nat.card_eq_fintype_card, e]; exact c, d, by rw [e]; exact x.inj⟩

/-- The slim proof at 9 trees and 112 bits, for 840 bits at degree 9, with commitments of c bits. -/
@[reducible] def lean (c : ℕ) : LeanForm :=
  { G := Crt.even 9 112, Tail := Fin 712, Pad := Empty, Com := Bits (Fin c), dm := 8, ln := 4, z := sizes (2 ^ 48 / 9) 64,
    co := .derived (), t := 1, Head := Fin 128, R := rel (.inl 0), sa := .hashed }
theorem lean_page (c) : (lean c).toForm.Page 112 := page (by decide) _ rfl rfl (card_bits 256).ge
theorem room : (2 ^ 256 : ℝ) ≤ card Long := room_cast (card_bits 256).ge
theorem lean_nv (c) : nv (lean c).S (lean c).R = 213632 := by
  have e : card (lean c).S.E = 312 := Nat.card_eq_fintype_card.symm.trans Crt.card_products
  have w : ∑ i, 2 ^ ((lean c).S.n i + 1) = 53248 :=
    (by decide : ∑ i : Fin 9, 2 ^ (Crt.depth 9 112 i - 1 + 1) = 53248)
  have m : (lean c).R.more = 0 := rfl
  rw [nv, w, e, m]
/-- All premises of Theorem 2 hold, and 2^64 calls win with chance below 2^-63. -/
theorem lean_sound (H : LeanSound) : (lean 136).SoundAt ∧
    ((lean 136).system (Outer.fixed (S := (lean 136).S) _ (say _))).Sound Pt.law (fun q => boundTwo (q + 213632)) ∧
    boundTwo (2 ^ 64 + 213632) ≤ 1 / 2 ^ 63 := by
  have := (leanAt H (lean 136) 112 (lean_page _) (grinds _ _ (by norm_num) rfl rfl) (.inr room) (card_fin _) (graded _)).2
    (9, 112, 17) (by decide +kernel) ⟨rfl, card_bits _, by decide⟩
  refine ⟨this, ?_, by norm_num [boundTwo]⟩
  have h := (this.2 (flat _) (boolean _) (say _)).2
  rwa [lean_nv, Nat.cast_ofNat] at h
/-- The same with long commitments and extraction. -/
theorem lean_extracts (H : LeanExtracts) : ((lean 256).system (Outer.fixed (S := (lean 256).S) _ (say _))).Extracts Pt.law
    fun q n m => let N : ℝ := q + (n + m) * 213632; N / 2 ^ 127 + 7 * N ^ 2 / 2 ^ 256 := fun G α RG E X q n m f => by
  refine ((leanLongAt H (lean 256) 112 19 (lean_page _) (by decide) (.inr room) (card_bits _).ge (graded _) (boolean _)).2.1
    (flat _) (say _) G α RG E X q n m f).trans (add_le_add ?_ (by rw [lean_nv]; norm_num))
  rw [lean_nv, div_eq_mul_one_div _ (2 ^ 127 : ℝ), show (lean 256).toForm.d = 9 from rfl]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  norm_num

/-- A tree with the leaves of a list, as a comb. -/
def comb {ι : Type} (x : ι) : List ι → Tr ℕ ι | [] => .leaf x | y :: l => .node l.length (.leaf x) (comb y l)
theorem comb_leaves {ι : Type} (x : ι) (l) : (comb x l).leaves = x :: l := by
  induction l generalizing x <;> simp [comb, Tr.leaves, *]
theorem comb_nodes {ι : Type} (x : ι) (l) : (comb x l).nodes = (List.range l.length).reverse := by
  induction l generalizing x <;> simp [comb, Tr.nodes, List.range_succ, *]
theorem exists_formed (ι : Type) [Fintype ι] (h : 2 ≤ card ι) : ∃ t : Tr ℕ ι × Tr ℕ ι, Tr.Formed t := by
  have n := (Finset.univ : Finset ι).nodup_toList
  have m : ∀ x, x ∈ (Finset.univ : Finset ι).toList := by simp
  have k := (Finset.univ : Finset ι).length_toList
  rcases e : (Finset.univ : Finset ι).toList with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> rw [e] at n m k
  · simp at k; omega
  · simp at k; omega
  · exact ⟨(.leaf x, comb y l), by simpa [Tr.leaves, comb_leaves] using n, by simpa [Tr.leaves, comb_leaves] using m,
      by simp [Tr.nodes, comb_nodes, List.nodup_range]⟩
theorem two_le : 2 ≤ card (Σ i, Idx ((Crt.even 11 121).n i)) := by rw [card_leaves]; decide
/-- The proof on one tree at 11 groups of 2^11 leaves, with 11 further bits. -/
@[reducible] def whole : Whole :=
  { G := Crt.even 11 121, Tail := Fin 840, Pad := Empty, Com := Long, dm := 8, ln := 4, z := sizes 1 11, co := .derived (),
    t := 1, Seed := Bits (Fin 128), P := ℕ, R := rel (.inr 0), sa := .hashed, tree := (exists_formed _ two_le).choose,
    cap := 2 ^ 15, formed := (exists_formed _ two_le).choose_spec }
/-- All premises of Theorem 1 hold, and the first term is N/2^128. -/
theorem whole_extracts (H : WholeExtracts) : (whole.system (Outer.fixed (S := whole.S) _ (say _))).Extracts Pt.law
    fun q n m => let N : ℝ := q + (n + m) * nv whole.S whole.R; N / 2 ^ 128 + 7 * N ^ 2 / 2 ^ 256 := fun G α RG E X q n m f => by
  have := wholeAt H whole 121 11 (page (by decide) _ rfl rfl (card_bits 256).ge) (by decide) (.inr room) (card_bits _).ge
    (graded _) (boolean _)
  exact (this.2.1 (flat _) (say _) G α RG E X q n m f).trans_eq (this.2.2 (by norm_num) (by decide) _ (by positivity))

/-! ## A further round -/
/-- The statement (a, b) is true if both are zero, and the constraint is a + c b = 0 at the challenge c of the further round. -/
@[reducible] def round (K W : Type) [Field K] [Fintype K] : Rel K W Empty where
  St := K × K
  M0 := Unit
  Ch := K
  Msg := Unit
  NQ := Empty
  NH := Unit
  more := 1
  quad := nofun
  high s _ l _ _ := s.1 + (l.headD (0, ())).1 * s.2
/-- A false statement escapes at one challenge at most. -/
def roundDoom (K W : Type) [Field K] [Fintype K] : (round K W).Doom (1 / card K) where
  doomed s _ _ l := if l.length = 1 then s ≠ 0 else s.1 + (l.headD (0, ())).1 * s.2 ≠ 0
  step s _ _ l h a b := by
    obtain e : l.length = 1 := le_antisymm b a
    rw [if_pos e] at h
    rw [one_div, inv_mul_cancel₀ (Nat.cast_ne_zero.2 card_ne_zero), Nat.cast_le_one, Finite.card_le_one_iff_subsingleton]
    refine ⟨fun ⟨c, _, hc⟩ ⟨c', _, hc'⟩ => Subtype.ext ?_⟩
    simp only [List.length_cons, e, List.headD_cons, not_not, OfNat.ofNat_ne_one, if_false, Nat.reduceAdd] at hc hc'
    by_cases z : s.2 = 0
    · exact (h (Prod.ext (by simpa [z] using hc) z)).elim
    · exact mul_right_cancel₀ z (add_left_cancel (hc.trans hc'.symm))
  last _ _ _ l h e := ⟨(), by rwa [if_neg (by simp [e])] at h⟩
theorem round_false (K W : Type) [Field K] [Fintype K] (s : K × K) : (roundDoom K W).False s () () ↔ s ≠ 0 :=
  ⟨fun h => (h 0 0).elim (fun ⟨k, _⟩ => k.elim) id, fun h _ _ => .inr h⟩
end Vrf.Vole.Real
