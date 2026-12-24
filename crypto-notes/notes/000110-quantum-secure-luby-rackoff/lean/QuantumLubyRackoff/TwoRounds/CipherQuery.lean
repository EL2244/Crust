import QuantumLubyRackoff.TwoRounds.Map
import QuantumLubyRackoff.TwoRounds.RealWorld

/-! # A query to the cipher (Lemma 9.1, Step 3)

The real world decompresses the two edges of a path one after the other. If the queried vertex `x` is isolated, the first
decompression gives it a uniform neighbor `b`. If `x` is already on a path, it does almost nothing, because the second edge
holds a copy of `b`. In both cases the second decompression then acts on a copy of the ideal block. -/

noncomputable section
namespace QuantumLubyRackoff.EvenMansour
open Matrix Finset Shared.Quantum IdealOracle
variable {G : Type} [Fintype G] [DecidableEq G] {D : Graph G} {s : Bool} {x b : G} {t : ℕ} {h : Ket (Graph G)}

local notation "N" => Fintype.card G

open Classical in
/-- The state that we expect between the two decompressions, on the databases in which `x` has the neighbor `b`. The edge is
either new and lone, or part of an old path. -/
def halfwayVia (s : Bool) (x b : G) (h : Ket (Graph G)) : Ket (Graph G) := fun D =>
  if IsReal D ∧ (some s, x, b) ∈ D then
    if Free D (some (!s), true, b) then (Ψ G *ᵥ h) (D.erase (some s, x, b)) / (√N : ℝ) else (Ψ G *ᵥ h) D
  else 0

def halfway (s : Bool) (x : G) (h : Ket (Graph G)) : Ket (Graph G) := fun D => ∑ b, halfwayVia s x b h D

theorem of_halfwayVia_ne_zero (ne : halfwayVia s x b h D ≠ 0) : IsReal D ∧ (some s, x, b) ∈ D :=
  not_not.1 fun outside => ne (ite_eq_right outside)

theorem of_halfway_ne_zero (ne : halfway s x h D ≠ 0) : ∃ b, IsReal D ∧ (some s, x, b) ∈ D :=
  (exists_ne_zero_of_sum_ne_zero ne).imp fun _ ne => of_halfwayVia_ne_zero ne.2

theorem halfway_eq (mem : (some s, x, b) ∈ D) : halfway s x h D = halfwayVia s x b h D :=
  sum_eq_single_of_mem b (mem_univ b) fun _ _ other => not_not.1 fun ne =>
    have ⟨real, mem'⟩ := of_halfwayVia_ne_zero ne
    other ((real.injective _ _ _ _ _ mem' mem).1 rfl)

/-! ## The first edge -/

/-- The image of the ideal databases that have no public edge at `x`. -/
def withoutLoneEdge (s : Bool) (x : G) (h : Ket (Graph G)) : Ket (Graph G) := Ψ G *ᵥ proj (Free · (some s, false, x)) *ᵥ h

theorem withoutLoneEdge_eq (free : Free (reading D) (some s, false, x)) : withoutLoneEdge s x h D = (Ψ G *ᵥ h) D := by
  classical rw [withoutLoneEdge, Ψ_mulVec, Ψ_mulVec, proj_mulVec, ite_eq_left free]

theorem withoutLoneEdge_lone (hb : Isolated D (some s, true, b)) : withoutLoneEdge s x h (insert (some s, x, b) D) = 0 := by
  have recorded : ¬Free (reading (insert (some s, x, b) D)) (some s, false, x) := fun free =>
    free b (round_mem_reading.2 ⟨mem_insert_self _ _, free_insert_other.2 hb.2⟩)
  classical rw [withoutLoneEdge, Ψ_mulVec, proj_mulVec, ite_eq_right recorded, mul_zero]

theorem normSq_sub_withoutLoneEdge : normSq (Ψ G *ᵥ h - withoutLoneEdge s x h) ≤ meeting (none, s, x) h := by
  rw [withoutLoneEdge, ← mulVec_sub, ← eq_sub_of_add_eq' (proj_mulVec_add_not _ h), meeting, outcomeProb_eq_normSq]
  exact norm₂_le_norm₂.1 (norm₂_Ψ_le _)

theorem halfway_insert (real : IsReal D) (hx : Free D (some s, false, x)) (b : G) :
    halfway s x h (insert (some s, x, b) D) = withoutLoneEdge s x h (insert (some s, x, b) D) +
      if b ∈ isolated D s true then ((√(N : ℝ))⁻¹ : ℝ) * withoutLoneEdge s x h D else 0 := by
  have mem := mem_insert_self (some s, x, b) D
  rw [halfway_eq mem, halfwayVia]
  by_cases hb : Isolated D (some s, true, b)
  · rw [ite_eq_left ⟨(real.insert_iff hx).2 hb.1, mem⟩, ite_eq_left (free_insert_other.2 hb.2), ite_eq_left (mem_isolated.2 hb),
      withoutLoneEdge_lone hb, withoutLoneEdge_eq hx.reading, hx.erase_insert]
    simp [div_eq_inv_mul]
  rw [ite_eq_right (mt mem_isolated.1 hb), add_zero]
  by_cases real' : IsReal (insert (some s, x, b) D)
  · have path : ¬Free (insert (some s, x, b) D) (some (!s), true, b) := fun free =>
      hb ⟨(real.insert_iff hx).1 real', free_insert_other.1 free⟩
    rw [ite_eq_left ⟨real', mem⟩, ite_eq_right path, withoutLoneEdge_eq fun b' lone => ?_]
    obtain ⟨mem', lone⟩ := round_mem_reading.1 lone
    obtain rfl := (real'.injective _ _ _ _ _ mem mem').1 rfl
    exact path lone
  · rw [ite_eq_right (real' ·.1), withoutLoneEdge, Ψ_mulVec, weight_of_not_real real', zero_mul]

theorem first_edge (size : ∀ {I}, h I ≠ 0 → #I ≤ t) (small : 4 * t ≤ N) :
    normSq ((triangle G).compress (some s, false, x) *ᵥ withoutLoneEdge s x h - halfway s x h) ≤ 20 * t / N * normSq h := by
  refine (normSq_le_of_blocks (fun D => D)
    (bound := fun D => 10 * (2 * t : ℕ) / N * onBlock (triangle G) (some s, false, x) (withoutLoneEdge s x h) D)
    (fun _ => mul_nonneg (by positivity) onBlock_nonneg) fun I ne => ⟨_, rfl, ?_⟩).trans ?_
  · have realI : IsReal I := ne.elim (of_Ψ_mulVec_ne_zero · |>.1) fun ne => (of_halfway_ne_zero ne).elim fun _ => And.left
    have real := realI.mono ((triangle G).forget_subset (some s, false, x) I)
    have hx := realI.free_forget (some s, false, x)
    generalize (triangle G).forget (some s, false, x) I = D at real hx ⊢
    have sub : isolated D s true ⊆ (triangle G).answers (some s, false, x) D := fun b hb =>
      mem_answers.2 ((real.insert_iff hx).2 (mem_isolated.1 hb).1).isDatabase
    refine onBlock_le real.isDatabase hx.not_defined sub (subset_univ _) ⟨x, mem_univ x⟩ (fun ne => ?_) (by omega)
      (not_not.1 fun ne => (of_halfway_ne_zero ne).elim fun b mem => hx b mem.2) (halfway_insert real hx) ?_ ?_
    · obtain ⟨D', sub, ne⟩ := exists_of_onBlock_ne_zero ne
      obtain ⟨real', ne⟩ := of_Ψ_mulVec_ne_zero ne
      classical rw [proj_mulVec] at ne
      calc _ ≤ #D' := (real.card_compl_isolated s true).trans (card_le_card sub)
        _ ≤ 2 * t := real'.card_le.trans (Nat.mul_le_mul_left 2 (size fun zero => ne (by simp [zero])))
    · rw [onBlock_eq hx.not_defined]
      exact le_add_of_nonneg_right (by positivity)
    -- The neighbor of `x` on an old path is one of the few vertices that are not isolated.
    · have zero : ∑ b ∈ isolated D s true, withoutLoneEdge s x h (insert (edge (some s, false, x) b) D) = 0 :=
        sum_eq_zero fun b hb => withoutLoneEdge_lone (mem_isolated.1 hb)
      rw [← sum_sdiff sub, zero, add_zero]
      exact norm_sum_sdiff_sq_le hx.not_defined _ _
  · rw [← mul_sum, sum_onBlock]
    exact mul_le_mul (le_of_eq (by push_cast; ring))
      (norm₂_le_norm₂.1 ((norm₂_Ψ_le _).trans (norm₂_proj_mulVec_le _ _))) (normSq_nonneg _) (by positivity)

/-! ## The second edge -/

/-- After the edge from `x` to `b` is added to `D`, the block at `b` is a copy of the block of κ(D) at `x`. -/
theorem halfwayVia_insert (real : IsReal (insert (some s, x, b) D)) (hx : Free D (some s, false, x))
    (hb : Isolated D (some s, true, b)) (h : Ket (Graph G)) (y : G) :
    halfwayVia s x b h (insert (some (!s), y, b) (insert (some s, x, b) D)) =
      if y ∈ isolated D (!s) false then weight D / (√N : ℝ) * h (insert (edge (none, s, x) y) (reading D)) else 0 := by
  split_ifs with hy
  · have real' := (real.insert_path_iff hb).2 hy
    rw [halfwayVia, ite_eq_left ⟨real', by simp⟩, ite_eq_right fun free => free y (mem_insert_self _ _), Ψ_insert_path real' hx hb]
  · exact ite_eq_right fun real' => hy ((real.insert_path_iff hb).1 real'.1)

theorem second_edge_via (ideal : IdealState (triangle G) (none, s, x) t h) (small : 4 * t ≤ N) (b : G) :
    normSq ((triangle G).compress (some (!s), true, b) *ᵥ halfwayVia s x b h -
      halfwayVia s x b ((triangle G).compress (none, s, x) *ᵥ h)) ≤ 20 * t / N * normSq h / N := by
  refine le_trans ?_ (div_le_div_of_nonneg_right (sum_weight_blocks (none, s, x) h (by positivity)) (Nat.cast_nonneg N))
  rw [sum_div]
  refine normSq_le_of_blocks (insert (some s, x, b)) (fun D => ?_) fun I ne => ?_
  · exact div_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) onBlock_nonneg)) (Nat.cast_nonneg N)
  obtain ⟨realI, mem⟩ := ne.elim of_halfwayVia_ne_zero of_halfwayVia_ne_zero
  have real' := realI.mono ((triangle G).forget_subset (some (!s), true, b) I)
  obtain ⟨D, root, hx, hb⟩ := real'.exists_without_lone ((mem_forget_of_ne (by simp)).2 mem) (realI.free_forget _)
  rw [root] at real'
  have real := real'.mono (subset_insert _ _)
  refine ⟨D, root, (onBlock_copy_le ideal (halfwayVia s x b) ⟨real'.isDatabase, (free_insert_other.2 hb.2).not_defined⟩
    ⟨real.isDatabase_reading, hx.reading_cipher.not_defined⟩ (fun y hy => ?_)
    ((real.card_compl_isolated (!s) false).trans real.card_le) small (fun h => ?_)
    (halfwayVia_insert real' hx hb)).trans_eq ?_⟩
  · have path := (real'.insert_path_iff hb).2 hy
    exact ⟨path.isDatabase, reading_insert_path hb ▸ path.isDatabase_reading⟩
  · rw [halfwayVia, ite_eq_left ⟨real', mem_insert_self _ _⟩, ite_eq_left (free_insert_other.2 hb.2), hx.erase_insert, Ψ_mulVec,
      mul_div_right_comm]
  · rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Nat.cast_nonneg N)]
    ring

theorem second_edge (ideal : IdealState (triangle G) (none, s, x) t h) (small : 4 * t ≤ N) :
    normSq (compressNext s x *ᵥ halfway s x h - Ψ G *ᵥ (triangle G).compress (none, s, x) *ᵥ h) ≤ 20 * t / N * normSq h := by
  -- After decompression the ideal database has an edge at `x`, so its image has a path from `x`.
  have path {D : Graph G} (lone : IsReal D → ∀ b, (some s, x, b) ∈ D → Free D (some (!s), true, b)) :=
    Ψ_compress_eq_zero (D := D) ideal.valid fun real y mem =>
      (edge_mem_reading.1 mem).elim fun b path => lone real b path.1 y path.2
  refine (normSq_compressNext_le (halfwayVia s x · h) (halfwayVia s x · ((triangle G).compress (none, s, x) *ᵥ h))
    (fun D found => ?_) fun D b found => ⟨halfway_eq (entry_mem_of_lookup found), ?_⟩).trans
    ((sum_le_sum fun b _ => second_edge_via ideal small b).trans_eq ?_)
  · have free := not_exists.1 (lookup_eq_none.1 found)
    rw [path fun _ b mem => (free b mem).elim]
    exact not_not.1 fun ne => (of_halfway_ne_zero ne).elim fun b mem => free b mem.2
  · have mem : (some s, x, b) ∈ D := entry_mem_of_lookup found
    have unique (real : IsReal D) {b'} (mem' : (some s, x, b') ∈ D) : b = b' := (real.injective _ _ _ _ _ mem mem').1 rfl
    rw [halfwayVia]
    split_ifs with real lone
    · rw [path fun real _ mem' => unique real mem' ▸ lone, path fun _ b' mem' => ?_, zero_div]
      exact (ne_of_mem_erase mem' (by rw [unique real.1 (mem_of_mem_erase mem')])).elim
    · rfl
    · exact path fun real' => (real ⟨real', mem⟩).elim
  · rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ (mod_cast (Fintype.card_pos_iff.2 ⟨x⟩).ne')]

/-- **Step 3.** -/
theorem cipher_query (ideal : IdealState (triangle G) (none, s, x) t h) (small : 4 * t ≤ N) :
    normSq (compressNext s x *ᵥ (triangle G).compress (some s, false, x) *ᵥ Ψ G *ᵥ h -
      Ψ G *ᵥ (triangle G).compress (none, s, x) *ᵥ h) ≤ 4 * meeting (none, s, x) h + 120 * (t / N * normSq h) :=
  (normSq_mulVec_sub_le (isUnitary_compressNext s x)
    (normSq_mulVec_sub_le (isUnitary_compress _ _) normSq_sub_withoutLoneEdge (first_edge ideal.card_le small))
    (second_edge ideal small)).trans_eq (by ring)

end QuantumLubyRackoff.EvenMansour
