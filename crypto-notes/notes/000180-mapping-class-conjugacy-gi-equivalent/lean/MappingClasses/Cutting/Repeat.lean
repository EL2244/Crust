import MappingClasses.Curves.Length
import MappingClasses.Cutting.Refine

/-!
# Cutting until every piece is periodic or pseudo-Anosov

Each round adds a curve, so there are few rounds. The point is that the curves stay short. The norm of a first-return
map is bounded in terms of the class alone, however long the old curves are. So the new curves have polynomially many
bits in their piece, and in the surface they are longer only by the length of a strip. Each round therefore *adds* a
fixed polynomial number of bits.
-/

noncomputable section

namespace MappingClasses.Cutting

open Complexity Equiv Triangulation

/-- An upper bound for the distance between two edges that is easy to compute: the total weight of the four arcs between
the far corners of the triangles beside them. -/
def spread (E F : Chord) : ℕ :=
  weight (apex E.1 E.2) (apex F.1 F.2) + weight (apex E.1 E.2) (apex F.2 F.1) +
    weight (apex E.2 E.1) (apex F.1 F.2) + weight (apex E.2 E.1) (apex F.2 F.1)

theorem edgeDist_le_spread {E F : Chord} (hE : Farey E.1 E.2) (hF : Farey F.1 F.2) : edgeDist E F ≤ spread E F := by
  obtain ⟨B, u, start, finish, length⟩ := exists_walkEdge_length hE hF
  have hB : Farey B.2 B.1 := by obtain rfl | rfl := start; exacts [hE.symm, hE]
  have := weight_walkApex hB.triangle u
  obtain rfl | rfl := start <;> obtain eq | eq := finish <;>
    simp only [spread, walkApex, eq, Prod.fst_swap, Prod.snd_swap] at this ⊢ <;> omega

/-- On surfaces of size at most `n`, the curves that we find for classes with `n` bits have at most `B` bits. -/
def FindsShortCurves (n B : ℕ) : Prop := ∀ (Y : Triangulation) (g : Lift), Y.size ≤ n → NormBits g.1 n →
  ∀ β ∈ canFind_reducing.run (Y, tidyClass Y Y g), spread (⊤, 0) (β.1 ⊤, β.1 0) < 2 ^ B

/-- The curves are short because they are found quickly from a short input. -/
theorem exists_findsShortCurves : ∃ c, ∀ n, FindsShortCurves n ((n + 2) ^ c) := by
  have fast : PolyTime fun p : Triangulation × Lift =>
    (canFind_reducing.run p).map fun β => (spread (⊤, 0) (β.1 ⊤, β.1 0)).log2 + 1 := by polytime
  have bound : PBound (enc : ℕ → Tree) fun n => n := by polytime
  obtain ⟨c, short⟩ :=
    exists_exponent_of_smallIf (smallIf_image ((smallIf_size_le bound).prod (smallIf_tidyClass bound bound)) fast)
  refine ⟨c, fun n Y g size norm β mem => Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right two_pos ?_)⟩
  refine le_trans ?_ ((codeLength_le_of_mem (List.mem_map_of_mem mem)).trans
    (short n _ ⟨(Y, _), ⟨size, Y, Y, g, size, size, norm, rfl⟩, rfl⟩))
  simp only [codeLength_eq, size_enc_nat]
  omega

section
variable {T : Triangulation} {L : List Lift} {f β : Lift} {i n B H K : ℕ} (h : T.IsCurveSystem (T.curves L))
  (short : ∀ γ ∈ T.curves L, LengthBits γ H)
include h short

theorem systemCode_lt : ∀ w ∈ T.systemCode (T.curves L), w.val < 2 ^ (H + 1 + T.size) := fun w mem =>
  (h.systemCode_le short w mem).trans_lt
    (Nat.pow_add 2 (H + 1) _ ▸ Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (Nat.two_pow_pos _))

/-- The strips are not much longer than the curves between which they run. -/
theorem length_strip_lt (e : Fin T.size) :
    (strip T (T.systemCode (T.curves L)) e).toList.length < 2 ^ (T.size + (H + 1 + T.size + 2)) := by
  have entry (k : ℕ) : ((T.systemCode (T.curves L)).getD k ⟨0⟩).val < 2 ^ (H + 1 + T.size) := by
    rw [List.getD_eq_getElem?_getD]
    cases found : (T.systemCode (T.curves L))[k]?
    exacts [Nat.two_pow_pos _, systemCode_lt h short _ (List.mem_of_getElem? found)]
  refine (length_strip_le (N := 2 ^ (H + 1 + T.size)) (fun d => ?_) e).trans_lt ?_
  · have := entry d; have := entry (T.next (T.next d))
    unfold cornerWeight
    omega
  · have := entry 0
    rw [Nat.pow_add 2 T.size, Nat.pow_add 2 _ 2]
    exact Nat.mul_lt_mul'' Nat.lt_two_pow_self (by omega)

/-- So the number of bits of a curve in the surface is about that in its piece plus that of the old curves. -/
theorem lengthBits_inclusion (mem : β.1 ∈ (T.piece L i).deck) (small : spread (⊤, 0) (β.1 ⊤, β.1 0) < 2 ^ B) :
    LengthBits (T.inclusion L i β).1 (H + B + 2 * T.size + 6) := by
  have piece := h.isPiece i
  obtain ⟨hE, base⟩ := h.central_centralEdge i farey_base
  obtain ⟨hF, moved⟩ := hE.embed piece mem
  have far := hE.edgeDist_le piece (h.isTight i) (length_strip_lt h short) hF
  have near := edgeDist_le_spread (E := (⊤, 0)) (F := (_, _)) farey_base (farey_base.map (deck_le_modular mem))
  rw [moved, base, Prod.map_apply β.1] at far
  rw [h.inclusion_eq mem]
  refine (LengthBits.of_edgeDist (H := B + 2 + (T.size + (H + 1 + T.size + 2)))
    (deck_le_modular (piece.embed_mem mem)) hE.farey (far.trans_lt ?_)).mono (by omega)
  rw [Nat.pow_add 2 (B + 2), Nat.pow_add 2 B]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)

/-- **A round adds a number of bits that does not depend on the old curves.** -/
theorem lengthBits_refine (hf : IsLift T T f.1) (invariant : Preserves f.1 (T.curves L)) (norm : NormBits f.1 K)
    (large : (T.size + 1) * (K + 2) ≤ n) (finds : FindsShortCurves n B) :
    ∀ γ ∈ T.curves (refine T L f), LengthBits γ (H + (B + 3 * n + 8)) := by
  have size : T.size ≤ n := (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ (by omega)).trans large)
  have lt := getD_firstReducible_lt (f := f) h
  rw [curves_refine h hf invariant, curves_eq_saturate]
  generalize Option.getD _ 0 = i at lt
  have power {k} (le : k ≤ period T L f i) : NormBits (f.1 ^ k) n :=
    (norm.pow hf.preservesOrder k).mono ((Nat.mul_le_mul_right _ (le.trans (firstTime_le ..))).trans large)
  refine fun _ => LengthBits.of_mem_saturate ?_
  rintro _ ⟨γ, listed, rfl⟩
  obtain old | new := List.mem_append.1 listed
  · exact (short _ (mem_curves old)).mono (by omega)
  obtain ⟨k, early, new⟩ := List.mem_flatMap.1 new
  obtain ⟨β, mem, rfl⟩ := List.mem_map.1 new
  obtain ⟨j, -, -, δ, hδ, induces⟩ := restricts_power h hf invariant ⟨i, lt⟩ (period T L f i)
  have small := finds (T.piece L i) _ ((h.cut.size_le ⟨i, lt⟩).trans size)
    ((h.isPiece i).normBits (h.isPiece j) (h.isTight i) (h.isTight j) induces
      ((power le_rfl).modular_mul (deck_le_modular hδ)))
    β (List.mem_ite_nil_left.1 mem).2
  have curve := (reducing_spec h hf invariant lt).1.isCurve _ (mem_curves mem)
  have := (lengthBits_inclusion h short curve.mem small).conj (power (List.mem_range.1 early).le)
    (hf.pow k).preservesOrder
  simpa [hf.power_eq] using this.mono (K := H + (B + 3 * n + 8)) (by omega)

end

/-- The curves that have been found after `k` rounds. -/
def rounds (T : Triangulation) (f : Lift) : ℕ → List Lift
  | 0 => []
  | k + 1 => refine T (rounds T f k) f

section
variable {T : Triangulation} {f : Lift} {n B K : ℕ} (hf : IsLift T T f.1)
include hf

theorem isCurveSystem_rounds : ∀ k, T.IsCurveSystem (T.curves (rounds T f k)) ∧ Preserves f.1 (T.curves (rounds T f k))
  | 0 => T.curves_nil.symm ▸ ⟨isCurveSystem_empty, fun _ => Iff.rfl⟩
  | k + 1 => by
    obtain ⟨h, invariant⟩ := isCurveSystem_rounds k
    rw [rounds, curves_refine h hf invariant]
    exact isCurveSystem_append_newCurves h hf invariant (getD_firstReducible_lt h)

theorem rounds_mono : Monotone fun k => T.curves (rounds T f k) := monotone_nat_of_le_succ fun k => by
  obtain ⟨h, invariant⟩ := isCurveSystem_rounds hf k
  simp only [rounds, curves_refine h hf invariant, curves_append]
  exact Set.subset_union_left

/-- Chains of curve systems are short, so the cutting soon stops. -/
theorem crs_subset_rounds : T.crs f.1 ⊆ T.curves (rounds T f (T.size + 1)) := by
  by_contra no
  refine Nat.not_succ_le_self _ (T.le_size_of_ssubset (fun k _ => (isCurveSystem_rounds hf k).1) fun k lt =>
    ⟨rounds_mono hf k.le_succ, fun same => no ?_⟩)
  obtain ⟨h, invariant⟩ := isCurveSystem_rounds hf k
  exact Set.Subset.trans (crs_subset_of_refine_subset h hf invariant same) (rounds_mono hf lt.le)

theorem lengthBits_rounds (norm : NormBits f.1 K) (large : (T.size + 1) * (K + 2) ≤ n) (finds : FindsShortCurves n B) :
    ∀ k, ∀ γ ∈ T.curves (rounds T f k), LengthBits γ (k * (B + 3 * n + 8))
  | 0 => fun _ ⟨_, mem, _⟩ => nomatch mem
  | k + 1 => Nat.succ_mul .. ▸ lengthBits_refine (isCurveSystem_rounds hf k).1 (lengthBits_rounds norm large finds k) hf
      (isCurveSystem_rounds hf k).2 norm large finds

end

/-- **One can find an invariant curve system that contains the canonical one.** -/
theorem canFind_reduction : CanFind (fun ((T, f) : Triangulation × Lift) => IsLift T T f.1)
    fun (T, f) (L : List Lift) =>
      T.IsCurveSystem (T.curves L) ∧ Preserves f.1 (T.curves L) ∧ T.crs f.1 ⊆ T.curves L := by
  obtain ⟨c₁, norm⟩ := exists_normBits_codeLength
  obtain ⟨c₂, finds⟩ := exists_findsShortCurves
  obtain ⟨c₃, tidy⟩ := exists_codeLength_tidyCurves_le
  -- We make `T.size + 1` rounds. The bound on the state comes from `lengthBits_rounds`.
  refine (canFind_loop (P := fun (T, f) => IsLift T T f.1) (fun _ => []) (fun a L => refine a.1 L a.2)
    (fun a => a.1.size + 1)
    (fun (T, f) =>
      let n := (T.size + 1) * ((codeLength f + 1) ^ c₁ + 2)
      (T.size + ((T.size + 1) * ((n + 2) ^ c₂ + 3 * n + 8) + 1 + T.size) + 2) ^ c₃)
    (fun a k L => L = rounds a.1 a.2 k) (fun _ _ => rfl) ?_).mono (fun _ => id) ?_
  · rintro ⟨T, f⟩ hf k lt _ rfl
    obtain ⟨h, invariant⟩ := isCurveSystem_rounds hf k
    have next := (isCurveSystem_append_newCurves h hf invariant (getD_firstReducible_lt (f := f) h)).1
    exact ⟨rfl, tidy T _ _ next
      (systemCode_lt next fun γ mem => (lengthBits_rounds hf (norm f) le_rfl (finds _) (k + 1) γ
      ((curves_refine h hf invariant).symm.subset mem)).mono (Nat.mul_le_mul_right _ lt))⟩
  · rintro ⟨T, f⟩ _ hf rfl
    exact (isCurveSystem_rounds hf _).imp_right (⟨·, crs_subset_rounds hf⟩)

end MappingClasses.Cutting
