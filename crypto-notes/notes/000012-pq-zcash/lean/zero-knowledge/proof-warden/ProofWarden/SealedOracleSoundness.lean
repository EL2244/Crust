import ProofWarden.PerfectZeroKnowledge

/-! Soundness of the interactive IOP for an arbitrary committed table, with mutual correlated agreement as a hypothesis. -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
open Finset
namespace WardenIop
open Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F]
lemma avg_sum {ι : Type} (s : Finset ι) (g : ι → F → ℝ) :
    avg (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, avg (g i) := by
  simp only [avg]; rw [sum_comm, sum_div]
lemma avgL_sum {ι : Type} (s : Finset ι) : ∀ (n : ℕ) (g : ι → List F → ℝ),
    avgL n (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, avgL n (g i)
  | 0, _ => rfl
  | n+1, g => by simp only [avgL, avgL_sum s n, avg_sum]
lemma avg_add (g h : F → ℝ) : avg (fun x => g x + h x) = avg g + avg h := by
  simp only [avg, sum_add_distrib, add_div]
lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num

/-- average over t independent uniform positions -/
def avgJ {D : Type} [Fintype D] (t : ℕ) (E : (Fin t → D) → Prop) : ℝ :=
  (∑ J, ind (E J)) / (Fintype.card D : ℝ) ^ t
lemma avgJ_le {D : Type} [Fintype D] [Nonempty D] (t : ℕ) (S : Finset D) (θ : ℝ)
    (hS : (S.card : ℝ) ≤ θ * Fintype.card D) (E : (Fin t → D) → Prop)
    (h : ∀ J, E J → ∀ j, J j ∈ S) : avgJ t E ≤ θ ^ t := by
  have hp : (0:ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  unfold avgJ ind
  rw [sum_boole, div_le_iff₀ (by positivity), ← mul_pow]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hS t)
  have : (univ.filter E) ⊆ Fintype.piFinset fun _ => S := fun J hJ =>
    Fintype.mem_piFinset.2 (h J (mem_filter.1 hJ).2)
  have := card_le_card this
  rw [Fintype.card_piFinset_const] at this
  exact_mod_cast this

/-- all t positions fall in S with probability (|S|/|D|)^t -/
theorem avgJ_subset {D : Type} [Fintype D] (t : ℕ) (S : Finset D) :
    avgJ t (fun J : Fin t → D => ∀ j, J j ∈ S) = ((S.card : ℝ) / Fintype.card D) ^ t := by
  have : (univ.filter fun J : Fin t → D => ∀ j, J j ∈ S) = Fintype.piFinset fun _ => S := by
    ext J; simp
  rw [div_pow, ← Nat.cast_pow, ← Fintype.card_piFinset_const, ← this, card_filter]
  unfold avgJ ind
  push_cast
  congr!

variable [CharP F 2] [Algebra (ZMod 2) F]
variable {X : Type} [Fintype X] {n a b ng : ℕ} (K : Circ F X a ng) (deg : Ix X n a b → ℕ)
local notation "W" => Ix X n a b → F

/-- Oracle (Uf,Um) on domain D with points pt, list Lam, MCA as a hypothesis: off a set Bad of
lambdas of mass at most eps, every q agreeing with Um + lam Uf on more than theta |D| points is the fold
of a list member that equals the table wherever q agrees with it. Then acceptance is rare unless q is the
fold of such a member, valid and with canonical messages. -/
theorem mca_fold_soundness {D : Type} [Fintype D] [Nonempty D] (pt : D → F) (Uf Um : D → F)
    (Λ : Finset (W × W)) (θ ε : ℝ) (hθ : 0 ≤ θ) (Bad : F → Prop)
    (hB : avg (fun l => ind (Bad l)) ≤ ε)
    (mca : ∀ l, ¬ Bad l → ∀ q : W, θ * Fintype.card D
      < ((univ.filter fun j => ev deg (pt j) q = Um j + l * Uf j).card : ℝ) →
      ∃ p ∈ Λ, q = p.2 + l • p.1 ∧ ∀ j, ev deg (pt j) q = Um j + l * Uf j →
        ev deg (pt j) p.1 = Uf j ∧ ev deg (pt j) p.2 = Um j)
    (t : ℕ) (P : Strat F) (Q : Ch F → W) :
    (avgL (n+1) fun r => avgL n fun zs => avg fun zl => avg fun η => avgL a fun es =>
      avg fun lam => avgJ t fun J : Fin t → D =>
        let c : Ch F := ⟨r, zs, zl, η, es, lam⟩
        K.Accept deg c (fun j => pt (J j)) ⟨P.msg c, Q c, fun j => Uf (J j), fun j => Um (J j)⟩ ∧
        ¬ ∃ p ∈ Λ, K.Valid p.1 ∧ K.Canon c (P.msg c) p.1 p.2 ∧ Q c = p.2 + lam • p.1 ∧
          ∀ j, ev deg (pt j) (Q c) = Um j + lam * Uf j →
            ev deg (pt j) p.1 = Uf j ∧ ev deg (pt j) p.2 = Um j)
    ≤ Λ.card * (((n+1) + 2*n + 4 + (ng+3) + 2*a + 1) / Fintype.card F) + (ε + θ ^ t) := by
  have h1 : ∑ p ∈ Λ, prob n a (fun c => K.Final c (P.msg c) (p.2 + c.lam • p.1) ∧
      ¬ (K.Valid p.1 ∧ K.Canon c (P.msg c) p.1 p.2))
      ≤ Λ.card * (((n+1) + 2*n + 4 + (ng+3) + 2*a + 1) / Fintype.card F) := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun p _ => sound_form K P p.1 p.2
  refine le_trans ?_ (add_le_add_left h1 _)
  simp only [prob, ← avgL_sum, ← avg_sum]
  refine avgL_le_add _ fun r _ => avgL_le_add _ fun zs _ => avg_le_add fun zl =>
    avg_le_add fun η => avgL_le_add _ fun es _ => ?_
  refine le_trans ?_ (add_le_add_right (add_le_add_left hB _) _)
  rw [← add_assoc, ← avg_add]
  refine avg_le_add fun lam => ?_
  set c : Ch F := ⟨r, zs, zl, η, es, lam⟩ with hc
  have hs : 0 ≤ ∑ p ∈ Λ, ind (K.Final c (P.msg c) (p.2 + lam • p.1) ∧
      ¬ (K.Valid p.1 ∧ K.Canon c (P.msg c) p.1 p.2)) := sum_nonneg fun _ _ => ind_nonneg _
  have hb := ind_nonneg (Bad lam)
  have ht : 0 ≤ θ ^ t := by positivity
  have one : ∀ E : (Fin t → D) → Prop, avgJ t E ≤ 1 := fun E => by
    simpa using avgJ_le t univ 1 (by simp) E (by simp)
  by_cases hl : Bad lam
  · refine (one _).trans ?_
    have : ind (Bad lam) = 1 := if_pos hl
    linarith
  by_cases hq : θ * Fintype.card D
      < ((univ.filter fun j => ev deg (pt j) (Q c) = Um j + lam * Uf j).card : ℝ)
  · obtain ⟨p, hp, e, hU⟩ := mca lam hl _ hq
    by_cases hf : K.Final c (P.msg c) (p.2 + lam • p.1) ∧
      ¬ (K.Valid p.1 ∧ K.Canon c (P.msg c) p.1 p.2)
    · refine (one _).trans ?_
      have := single_le_sum (f := fun p : W × W => ind (K.Final c (P.msg c) (p.2 + lam • p.1) ∧
        ¬ (K.Valid p.1 ∧ K.Canon c (P.msg c) p.1 p.2))) (fun _ _ => ind_nonneg _) hp
      have e1 : ind _ = 1 := if_pos hf
      simp only [e1] at this
      linarith
    · refine (avgJ_le t ∅ θ (by simp; positivity) _ fun J hJ => (hf ⟨?_, fun h => ?_⟩).elim).trans
        (by linarith)
      · rw [← e]; exact hJ.1.1
      · exact hJ.2 ⟨p, hp, h.1, h.2, e, hU⟩
  · refine (avgJ_le t _ θ (not_lt.1 hq) _ fun J hJ j => ?_).trans (by linarith)
    exact mem_filter.2 ⟨mem_univ _, hJ.1.2 j⟩
end
end WardenIop
#print axioms WardenIop.mca_fold_soundness
#print axioms WardenIop.avgJ_subset
