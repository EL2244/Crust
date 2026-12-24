import QuantumSponge.Filing.Gamma
import QuantumSponge.Filing.Routes
import QuantumSponge.Filing.Extend
import QuantumSponge.Worlds.Tracking
import Shared.Quantum.Permutation.Degree

/-! # Γ matches a call to the primitive with a call to the simulator (Lemma 9.7)

The error has three parts: the simulator's search (3√τ), a fresh answer that causes an accident (1.93√τ), and the embedding
(√τ/16). -/

noncomputable section
namespace QuantumSponge.Setting
open Matrix Finset Shared.Quantum Iteration
open scoped Kronecker
variable {Φ Z M Ω X G : Type} (S : Setting Φ Z M Ω X G) [DecidableEq M] [Fintype Ω] [DecidableEq Ω] [Fintype X] [DecidableEq X]
  [Nonempty X] [Fintype G] [DecidableEq G] [Inhabited G] {A : Type} [Zero A]

/-- `I` is good, and in it the query `z` has the route `r`. -/
def Routed (z : Z) (r : Option (List M × M)) (I : Finset (Ω × X)) : Prop := S.trueRoute (S.prim.point z) (S.file I).1 = r ∧ S.Good I

/-- The map Λ files a database that holds an answer to `z` so that the simulator returns that answer. -/
def Λ (z : Z) : Matrix S.Ideal (Finset (Ω × X)) ℂ :=
  (of fun k I => S.writeAnswer z (S.trueRoute (S.prim.point z) (S.file I).1) k (S.file I)) * proj S.Good * proj (S.prim.Defined z)

variable {S} {z : Z} {t : ℕ} {h : Ket (Finset (Ω × X))}

theorem routed_none : S.Routed z none = S.Off z := funext fun _ => propext <| and_comm.trans <| and_congr_right fun good => by
  simp only [Option.eq_none_iff_forall_ne_some, ne_eq, good.trueRoute_eq_some]

theorem routed_some {e : List M × M} : S.Routed z (some e) = fun I => S.Good I ∧ S.Asks I (S.prim.point z) e :=
  funext fun _ => propext <| and_comm.trans <| and_congr_right fun good => good.trueRoute_eq_some

/-- Different routes are orthogonal, so they can be treated one at a time. -/
theorem mask_route {B : Option (List M × M) → Matrix S.Ideal S.Table ℂ}
    (hB : ∀ r k x, B r k x ≠ 0 → S.routeOf z k.1 k.2 = S.trueRoute (S.prim.point z) x.1) (r) (h : Ket (Finset (Ω × X))) :
    mask (fun k => S.routeOf z k.1 k.2 = r) ((of fun k I => B (S.trueRoute (S.prim.point z) (S.file I).1) k (S.file I)) *ᵥ mask S.Good h) =
      B r *ᵥ rewrite (S.Routed z r) S.file h := by
  rw [mask_mulVec (F := fun I => S.trueRoute (S.prim.point z) (S.file I).1 = r) fun k I ne => by rw [hB _ _ _ ne], mask_mask, rewrite,
    mulVec_mulVec, mul_basisMap]
  exact mulVec_congr fun I hI k => congrArg (B · k (S.file I)) (mask_ne_zero.1 hI).1.1

theorem mask_Λ (r) (h : Ket (Finset (Ω × X))) : mask (fun k => S.routeOf z k.1 k.2 = r) (S.Λ z *ᵥ h) =
    S.writeAnswer z r *ᵥ rewrite (S.Routed z r) S.file (mask (S.prim.Defined z) h) := by
  simp only [Λ, ← mulVec_mulVec, proj_eq_mask]
  exact mask_route (S := S) (z := z) (B := S.writeAnswer z) (fun _ _ _ => route_of_writeAnswer) r _

theorem norm_Λ_le (h : Ket (Finset (Ω × X))) : ‖S.Λ z *ᵥ h‖₂ ≤ ‖h‖₂ := by
  refine (norm_le_of_classes zero_le_one (fun k : S.Ideal => S.routeOf z k.1 k.2) (fun I => S.trueRoute (S.prim.point z) (S.file I).1)
    fun r => ?_).trans_eq (one_mul _)
  rw [mask_Λ, one_mul]
  refine le_trans ?_ ((norm_file_le (Kept := S.Routed z r) (fun _ h => h.2) (mask (S.prim.Defined z) h)).trans ?_)
  · cases r with
    | none =>
      rw [writeAnswer, ← mulVec_mulVec]
      refine (norm_writeFound_le fun x hx => ?_).trans_eq ((isUnitary_one.kronecker (S.prim.isUnitary_compress z)).norm₂_mulVec _)
      rw [one_kronecker_mulVec] at hx
      obtain ⟨U, -, hU⟩ := exists_ne_zero_of_mulVec_ne_zero hx
      obtain ⟨I, hI, -, e⟩ := exists_of_rewrite_ne_zero hU
      exact ⟨by simpa only [e] using prefixClosed_file hI.2.isDatabase, has_nil⟩
    | some e =>
      refine norm_writeFound_le fun x hx => ?_
      obtain ⟨I, ⟨route, good⟩, ne, rfl⟩ := exists_of_rewrite_ne_zero hx
      obtain ⟨a, mem⟩ := (mask_ne_zero.1 ne).1
      obtain ⟨s, hs, -⟩ := (good.trueRoute_eq_some.1 route).reply good.isDatabase mem
      exact ⟨prefixClosed_file good.isDatabase, (has_file good.isDatabase).2 ⟨s, hs⟩⟩
  · rw [mask_mask, norm₂_le_norm₂, normSq_mask, normSq_mask]
    exact outcomeProb_mono _ fun _ h => h.1.1

/-- The error on the route `r`, given that the search is right. -/
def routeError (S : Setting Φ Z M Ω X G) (z : Z) (h : Ket (Finset (Ω × X))) (r : Option (List M × M)) : Ket S.Ideal :=
  S.writeFound (S.prim.point z) [] *ᵥ rewrite (S.Routed z r) S.file h -
    S.writeAnswer z r *ᵥ rewrite (S.Routed z r) S.file (S.prim.compress z *ᵥ h)

theorem fits_of_rewrite {r} {x : S.Table} (hx : rewrite (S.Routed z r) S.file h x ≠ 0) : S.Fits [] x := by
  obtain ⟨I, hI, -, rfl⟩ := exists_of_rewrite_ne_zero hx
  exact ⟨prefixClosed_file hI.2.isDatabase, has_nil⟩

/-- A forward query that extends the tree. -/
theorem routeError_forward (small : SmallLoad X G t) (valid : ValidAlong (S.prim.forget z) h) (size : ∀ I, h I ≠ 0 → #I ≤ t) {x : Ω}
    (point : S.prim.point z = .inl x) (e : List M × M) :
    normSq (S.routeError z h (some e)) ≤ 2.68 * tau G t * outcomeProb h fun I => S.Routed z (some e) (S.prim.forget z I) := by
  have found {g y} (hy : rewrite (S.Routed z (some e)) S.file g y ≠ 0) : S.search (S.prim.point z) (S.labels y.1) = some e.1 := by
    obtain ⟨I, hI, -, rfl⟩ := exists_of_rewrite_ne_zero hy
    obtain ⟨p, finds, follows⟩ := route_eq_some.1 hI.1
    rw [point] at follows
    exact search_eq_some.2 (follows.1 ▸ finds)
  have unpinch (o g) : S.writeFound (S.prim.point z) o *ᵥ rewrite (S.Routed z (some e)) S.file g =
      mask (fun k => S.search (S.prim.point z) (S.extend none k.2.1) = some e.1) (S.write o *ᵥ rewrite (S.Routed z (some e)) S.file g) :=
    pinch_mulVec_of_key fun _ => found
  have projection : S.writeFound (S.prim.point z) [] *ᵥ rewrite (S.Routed z (some e)) S.file h =
      S.writeFound (S.prim.point z) e.1 *ᵥ rewrite (S.Routed z (some e)) S.file h := mulVec_congr fun y hy k => by
    simp only [writeFound, pinch, of_apply]
    split_ifs with same
    · rcases (search_eq_some.1 (same.trans (found hy))).holds with root | shows
      exacts [by rw [root], (write_eq_write_nil (.inr (by simp [shows]))).symm]
    · rfl
  rw [routeError, projection, writeAnswer, unpinch, unpinch, ← mask_sub]
  refine (normSq_mask_le _ _).trans ?_
  rw [routed_some, point]
  exact extend_error (p := e.1) (m := e.2) small point valid size

/-- An inverse query whose answer is on the tree. Only a fresh answer that has joined the tree contributes. -/
theorem routeError_inverse {w : X} (point : S.prim.point z = .inr w) (e : List M × M) :
    normSq (S.routeError z h (some e)) ≤ outcomeProb (S.prim.compress z *ᵥ h - h) (S.Routed z (some e)) := by
  have projection (g) : S.writeAnswer z (some e) *ᵥ rewrite (S.Routed z (some e)) S.file g =
      S.writeFound (S.prim.point z) [] *ᵥ rewrite (S.Routed z (some e)) S.file g := mulVec_congr fun y hy k => by
    obtain ⟨I, ⟨route, good⟩, -, rfl⟩ := exists_of_rewrite_ne_zero hy
    have asks := good.trueRoute_eq_some.1 route
    rw [point] at asks
    have inner : ¬Childless (S.Has (S.file I).1) (source (S.prim.point z) e) := by
      rw [point]; exact fun leaf => leaf e.2 ((has_file good.isDatabase).2 ⟨w, asks⟩)
    simp only [writeAnswer, writeFound, pinch, of_apply, write_eq_write_nil (.inl inner)]
    congr
  rw [routeError, projection, ← normSq_neg, neg_sub, ← mulVec_sub, ← rewrite_sub, ← normSq_mask, ← norm₂_le_norm₂]
  exact (norm_writeFound_le fun _ => fits_of_rewrite).trans (norm_file_le (fun _ h => h.2) _)

variable [Fintype M]

/-- A query that goes to the private database. -/
theorem routeError_private (small : SmallLoad X G t) (valid : ValidAlong (S.prim.forget z) h) (size : ∀ I, h I ≠ 0 → #I ≤ t) :
    normSq (S.routeError z h none) + outcomeProb (S.prim.compress z *ᵥ h - h) (fun I => S.Off z (S.prim.forget z I) ∧ ¬S.Off z I) ≤
      3.7 * tau G t * outcomeProb h fun I => S.Routed z none (S.prim.forget z I) := by
  have estimate := off_tree_error small valid size
  rw [← routed_none] at estimate ⊢
  refine le_trans (add_le_add ?_ le_rfl) estimate
  rw [routeError, writeAnswer, ← mulVec_mulVec, ← mulVec_sub, ← norm₂_le_norm₂]
  refine norm_writeFound_le fun x hx => by_contra fun unfit => hx ?_
  have zero (g U) : rewrite (S.Routed z none) S.file g (x.1, U) = 0 := by_contra fun ne => unfit (fits_of_rewrite (x := (x.1, U)) ne)
  rw [Pi.sub_apply, one_kronecker_mulVec, zero h x.2]
  simp [zero, mulVec, dotProduct]

/-- Equation (9.3): the error from fresh answers. -/
theorem fresh_error (small : SmallLoad X G t) (valid : ValidAlong (S.prim.forget z) h) (size : ∀ I, h I ≠ 0 → #I ≤ t) :
    ‖S.writeFound (S.prim.point z) [] *ᵥ rewrite S.Good S.file h - S.Λ z *ᵥ S.prim.compress z *ᵥ h‖₂ ≤ 1.93 * √(tau G t) * ‖h‖₂ := by
  have τ : 0 ≤ tau G t := tau_nonneg
  let route (I : Finset (Ω × X)) := S.trueRoute (S.prim.point z) (S.file I).1
  let joined := mask (fun I => S.Off z (S.prim.forget z I) ∧ ¬S.Off z I) (S.prim.compress z *ᵥ h - h)
  have part (r) : mask (fun k => S.routeOf z k.1 k.2 = r)
      (S.writeFound (S.prim.point z) [] *ᵥ rewrite S.Good S.file h - S.Λ z *ᵥ S.prim.compress z *ᵥ h) = S.routeError z h r := by
    rw [mask_sub, mask_Λ]
    refine congrArg₂ _ ?_ (congrArg (S.writeAnswer z r *ᵥ basisMap S.file *ᵥ ·)
      ((mask_mask _ _ _).trans (mask_congr fun I hI => and_iff_left_of_imp fun routed => ?_)))
    · rw [rewrite, mulVec_mulVec, mul_basisMap]
      exact mask_route (B := fun _ => S.writeFound (S.prim.point z) []) (fun _ _ _ => route_of_writeFound) r h
    · exact by_contra fun new => hI (IdealOracle.compress_mulVec_of_not_defined valid routed.2.isDatabase new)
  classical
  have each (r) : normSq (S.routeError z h r) + (if r = none then normSq joined else 0) ≤
      3.7 * tau G t * normSq (mask (fun I => route (S.prim.forget z I) = r) h) + normSq (mask (route · = r) joined) := by
    have weight := mul_le_mul_of_nonneg_left (outcomeProb_mono h (E := fun I => S.Routed z r (S.prim.forget z I))
      (F := fun I => route (S.prim.forget z I) = r) fun _ h => h.1) τ
    have pos := mul_nonneg τ (outcomeProb_nonneg h fun I => route (S.prim.forget z I) = r)
    have pos' := normSq_nonneg (mask (route · = r) joined)
    rw [normSq_mask _ h]
    cases r with
    | none => rw [ite_eq_left rfl, show normSq joined = _ from normSq_mask _ _]; linarith [routeError_private small valid size]
    | some e =>
      rw [ite_eq_right (by simp)]
      cases point : S.prim.point z with
      | inl x => linarith [routeError_forward small valid size point e]
      | inr w =>
        suffices outcomeProb (S.prim.compress z *ᵥ h - h) (S.Routed z (some e)) ≤ normSq (mask (route · = some e) joined) by
          linarith [routeError_inverse (h := h) point e]
        rw [mask_mask, normSq_mask]
        refine outcomeProb_mono _ fun I ⟨routed, good⟩ => ⟨routed, ⟨good.mono (S.prim.forget_subset z I), fun e' asks => ?_⟩,
          fun off => off.2 e (good.trueRoute_eq_some.1 routed)⟩
        rw [point] at asks
        obtain ⟨x, -, mem⟩ := reaches_snoc.1 asks
        exact (good.isDatabase.mem_forget.1 mem).2 _ ((S.prim.entry_inverse point _ _).2 ⟨rfl, rfl⟩)
  obtain ⟨s, hs, hs'⟩ := exists_classes (fun k : S.Ideal => S.routeOf z k.1 k.2) route
  have total := sum_le_sum (s := insert none s) fun r _ => each r
  simp only [← part] at total
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_classes _ _ fun k => mem_insert_of_mem (hs k),
    sum_classes h _ fun I => mem_insert_of_mem (hs' _), sum_classes joined _ fun I => mem_insert_of_mem (hs' I), sum_ite_eq',
    ite_eq_left (mem_insert_self _ _)] at total
  rw [norm_le_iff_normSq_le (by positivity), mul_pow, Real.sq_sqrt τ]
  linarith [mul_nonneg τ (normSq_nonneg h)]

variable [Fintype Φ] [DecidableEq Φ]

/-- A state that depends on one more answer has one more degree. -/
theorem splice_mem_degreeLE (z : Z) {χ : X → Ket Φ} (hχ : ∀ a, χ a ∈ S.prim.degreeLE t) :
    (fun φ => χ (S.prim.answer φ z) φ) ∈ S.prim.degreeLE (t + 1) := by
  simpa using IdealOracle.sum_mul_mem_degreeLE univ (fun _ => 1) fun a =>
    IdealOracle.answer_mul_mem_degreeLE (fun b => if b = a then 1 else 0) z (hχ a)

/-- **Lemma 9.7.** After Γ, the simulator returns the answer of the real primitive, up to an error of 5√τ. -/
theorem tracks_call (e : S.prim.Embedding) (close : e.Close (t + 1) (2 / √(Fintype.card X))) (small : SmallLoad X G (t + 1))
    (shown : X → A) (z : Z) :
    (S.idealReading shown z).Tracks (S.Γ e) (fun φ => shown (S.prim.answer φ z)) (S.prim.degreeLE t) (5 * √(tau G (t + 1))) := by
  refine ⟨S.Λ z * e.Wz z, fun k φ ne => ?_, fun χ hχ => ?_⟩
  · change ((S.idealReading shown z).unpack *ᵥ S.Λ z *ᵥ fun I => e.Wz z I φ) k ≠ 0 at ne
    simp only [Λ, ← mulVec_mulVec, proj_eq_mask] at ne
    rw [mulVec_mulVec] at ne
    obtain ⟨I, written, hI⟩ := exists_ne_zero_of_mulVec_ne_zero ne
    simp only [mask_ne_zero] at hI
    exact hI.1.answer_certain shown (e.read z I φ hI.2.2) written
  have hψ := splice_mem_degreeLE z fun a => hχ (shown a)
  generalize (fun φ => χ (shown (S.prim.answer φ z)) φ) = ψ at hψ ⊢
  have size := e.size _ ψ hψ
  have search : ‖(S.write [] - S.writeFound (S.prim.point z) []) *ᵥ rewrite S.Good S.file (e.W *ᵥ ψ)‖₂ ≤
      3 * √(tau G (t + 1)) * ‖e.W *ᵥ ψ‖₂ := by
    refine (search_error (t := t + 1) _ fun x hx => ?_).trans (mul_le_mul ?_ ((norm_file_le (fun _ => id) _).trans (norm_mask_le _ _))
      (norm₂_nonneg _) (by positivity))
    · obtain ⟨I, good, hI, rfl⟩ := exists_of_rewrite_ne_zero hx
      exact ⟨⟨prefixClosed_file good.isDatabase, has_nil⟩, good.distinct_file, (Nat.le.intro good.card_file).trans (size I hI)⟩
    · unfold tau; gcongr; linarith
  have fresh := fresh_error small (e.valid z ψ) size
  have embedding := (norm_Λ_le (S := S) (z := z) _).trans
    ((close z ψ hψ).trans (mul_le_mul_of_nonneg_right small.two_div_sqrt_le (norm₂_nonneg _)))
  rw [e.isIsometry.norm₂_mulVec] at search fresh
  rw [sub_mulVec] at search
  rw [mulVec_sub] at embedding
  rw [sub_mulVec, Γ_mulVec, ← mulVec_mulVec]
  refine ((norm₂_triangle _ _ _).trans (add_le_add search ((norm₂_triangle _ _ _).trans (add_le_add fresh embedding)))).trans ?_
  linarith [mul_nonneg (Real.sqrt_nonneg (tau G (t + 1))) (norm₂_nonneg ψ)]

end QuantumSponge.Setting
