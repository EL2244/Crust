import SparseSearchToDecision.Background.Subsets
import SparseSearchToDecision.Covers.Closed

/-!
# Rings (Remark 9.6)

A ring is a cover of `2 u` tuples that contains no smaller cover. Its tuples come in pairs that share `t - 1` positions,
and one more position joins each pair to the next.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Filter Finset Function

variable {ι W : Type} {n m k t u : ℕ} {I : Finset (Fin k)} {e₀ : Fin k}

/-! ## Closed families -/

theorem closedOver_iff {V : Finset (Fin n)} {A : ι → Tuple n k} {J : Finset ι} : ClosedOver t V A J ↔
    ∃ marked : ι → Finset (Fin k), (∀ i ∈ J, t ≤ #(marked i)) ∧ ∀ i ∈ J, ∀ e ∈ marked i, A i e ∉ V →
      ∃ i' ∈ J, ∃ e' ∈ marked i', A i' e' = A i e ∧ (i', e') ≠ (i, e) := by
  simp only [ClosedOver, timesMarked_ne_one_iff]
  refine exists_congr fun marked => and_congr_right fun _ => ⟨fun h i hi e he outside => h _ outside i hi e he rfl, ?_⟩
  rintro h v outside i hi e he rfl
  exact h i hi e he outside

/-- The part of a closed family that lies in `S` is closed over the positions of the rest. -/
theorem ClosedOver.part [Fintype ι] [DecidableEq ι] {S J : Finset ι} {A fresh : ι → Tuple n k}
    (h : ClosedOver t ∅ (S.piecewise fresh A) J) : ClosedOver t (positions A Sᶜ) fresh (J ∩ S) := by
  obtain ⟨marked, many, partner⟩ := closedOver_iff.1 h
  refine closedOver_iff.2 ⟨marked, fun i hi => many i (mem_inter.1 hi).1, fun i hi e he outside => ?_⟩
  obtain ⟨in_J, in_S⟩ := mem_inter.1 hi
  obtain ⟨i', hi', e', he', same, other⟩ := partner i in_J e he (notMem_empty _)
  rw [piecewise_eq_of_mem _ _ _ in_S] at same
  by_cases h' : i' ∈ S
  · exact ⟨i', mem_inter.2 ⟨hi', h'⟩, e', he', by rwa [piecewise_eq_of_mem _ _ _ h'] at same, other⟩
  · rw [piecewise_eq_of_notMem _ _ _ h'] at same
    exact (outside (mem_positions.2 ⟨i', mem_compl.2 h', e', same⟩)).elim

/-! ## Rings -/

/-- A ring has `u` pairs of tuples. -/
abbrev Link (u : ℕ) : Type := ZMod u × Bool

/-- The tuple that shares the entry `e` with the tuple `w`. It is the other tuple of the pair, except that the entry
`e₀` joins the second tuple of a pair to the first tuple of the next. -/
def neighbour (e₀ e : Fin k) : Link u → Link u
  | (j, true) => (j + if e = e₀ then 1 else 0, false)
  | (j, false) => (j - if e = e₀ then 1 else 0, true)

/-- The entry from which the entry `p` takes its position. -/
def source (I : Finset (Fin k)) (e₀ : Fin k) (p : Link u × Fin k) : Link u × Fin k :=
  if p.1.2 = true ∧ p.2 ∈ I then (neighbour e₀ p.2 p.1, p.2) else p

/-- Two entries hold the same position exactly if they have the same source. -/
def Follows (source : W × Fin k → W × Fin k) (A : W → Tuple n k) : Prop :=
  ∀ p q : W × Fin k, A p.1 p.2 = A q.1 q.2 ↔ source p = source q

theorem source_eq_iff {w w' : Link u} {e e' : Fin k} :
    source I e₀ (w', e') = source I e₀ (w, e) ↔ e' = e ∧ (w' = w ∨ e ∈ I ∧ w' = neighbour e₀ e w) := by
  obtain rfl | other := eq_or_ne e' e
  · obtain ⟨j, _ | _⟩ := w <;> obtain ⟨j', _ | _⟩ := w' <;> by_cases mem : e' ∈ I <;>
      simp [source, neighbour, mem, eq_sub_iff_add_eq]
  · refine iff_of_false (fun same => other ?_) fun h => other h.1
    have snd (p : Link u × Fin k) : (source I e₀ p).2 = p.2 := by unfold source; split_ifs <;> rfl
    simpa [snd] using congrArg Prod.snd same

theorem neighbour_ne (e : Fin k) (w : Link u) : neighbour e₀ e w ≠ w := by
  obtain ⟨j, _ | _⟩ := w <;> simp [neighbour]

namespace Follows
variable {A : Link u → Tuple n k} {G : ι → Tuple n k} {c : Link u → ι}

theorem eq_iff (ring : Follows (source I e₀) A) {w w' : Link u} {e e' : Fin k} :
    A w' e' = A w e ↔ e' = e ∧ (w' = w ∨ e ∈ I ∧ w' = neighbour e₀ e w) :=
  (ring (w', e') (w, e)).trans source_eq_iff

variable [NeZero u]

/-- The parities of a ring cancel. -/
theorem prod_chi (ring : Follows (source I e₀) A) (x : Str n) : ∏ w, Cube.chi I (x ∘ A w) = 1 := by
  have same : ∏ j, Cube.chi I (x ∘ A (j, true)) = ∏ j, Cube.chi I (x ∘ A (j, false)) := by
    simp only [Cube.chi]
    rw [Finset.prod_comm, Finset.prod_comm (s := univ)]
    refine prod_congr rfl fun e mem => ?_
    rw [← Equiv.prod_comp (Equiv.addRight (if e = e₀ then 1 else 0 : ZMod u)) fun j => bitSign ((x ∘ A (j, false)) e)]
    exact prod_congr rfl fun j _ => congrArg (fun v => bitSign (x v)) (ring.eq_iff.2 ⟨rfl, .inr ⟨mem, rfl⟩⟩).symm
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, prod_mul_distrib, same]
  simp only [← prod_mul_distrib, Cube.chi_mul_self, prod_const_one]

variable [DecidableEq ι]

theorem closed (ring : Follows (source I e₀) (G ∘ c)) (inj : Injective c) : ClosedOver #I ∅ G (univ.image c) := by
  refine closedOver_iff.2 ⟨fun _ => I, fun _ _ => le_rfl, fun i hi e he _ => ?_⟩
  obtain ⟨w, -, rfl⟩ := mem_image.1 hi
  exact ⟨c (neighbour e₀ e w), mem_image_of_mem c (mem_univ _), e, he, ring.eq_iff.2 ⟨rfl, .inr ⟨he, rfl⟩⟩,
    fun same => neighbour_ne e w (inj (Prod.mk.inj same).1)⟩

/-- No part of a ring is closed. -/
theorem subset_of_closed (ring : Follows (source I e₀) (G ∘ c)) (mem : e₀ ∈ I) (two : 2 ≤ #I) {J : Finset ι}
    (nonempty : J.Nonempty) (within : J ⊆ univ.image c) (closed : ClosedOver #I ∅ G J) : univ.image c ⊆ J := by
  obtain ⟨marked, many, partner⟩ := closedOver_iff.1 closed
  have next (w : Link u) (hw : c w ∈ J) (e : Fin k) (he : e ∈ marked (c w)) : e ∈ I ∧ c (neighbour e₀ e w) ∈ J := by
    obtain ⟨i', hi', e', -, same, other⟩ := partner _ hw e he (notMem_empty _)
    obtain ⟨w', -, rfl⟩ := mem_image.1 (within hi')
    obtain ⟨rfl, rfl | ⟨in_I, rfl⟩⟩ := ring.eq_iff.1 same
    · exact (other rfl).elim
    · exact ⟨in_I, hi'⟩
  have step (w : Link u) (hw : c w ∈ J) (e : Fin k) (he : e ∈ I) : c (neighbour e₀ e w) ∈ J := by
    have all : marked (c w) = I := eq_of_subset_of_card_le (fun e he => (next w hw e he).1) (many _ hw)
    exact (next w hw e (all ▸ he)).2
  obtain ⟨e₁, mem₁, other⟩ := exists_mem_ne two e₀
  have up (j : ZMod u) (h : c (j, false) ∈ J) : c (j, true) ∈ J := by simpa [neighbour, other] using step _ h e₁ mem₁
  have down (j : ZMod u) (h : c (j, true) ∈ J) : c (j, false) ∈ J := by simpa [neighbour, other] using step _ h e₁ mem₁
  obtain ⟨j, start⟩ : ∃ j, c (j, false) ∈ J := by
    obtain ⟨i, hi⟩ := nonempty
    obtain ⟨⟨j, _ | _⟩, -, rfl⟩ := mem_image.1 (within hi)
    exacts [⟨j, hi⟩, ⟨j, down j hi⟩]
  have around (i : ℕ) : c (j + i, false) ∈ J := by
    induction i with
    | zero => simpa using start
    | succ i ih => simpa [neighbour, add_assoc] using step _ (up _ ih) e₀ mem
  have all (j' : ZMod u) : c (j', false) ∈ J := by simpa using around (j' - j).val
  refine image_subset_iff.2 ?_
  rintro ⟨j', _ | _⟩ -
  exacts [all j', up j' (all j')]

end Follows

/-! ## The chance of a ring -/

variable [NeZero u] [NeZero n]

/-- Random tuples form a ring with probability `Ω(n ^ (-u #I))`. -/
theorem le_pr_ring (large : 2 * (2 * u * k) ^ 2 ≤ n) :
    1 / 2 * (1 / n ^ (u * #I)) ≤ ((Positions.distinct.tuple n k).iid (Link u)).pr (Follows (source I e₀)) := by
  classical
  have large' : 2 * k ^ 2 ≤ n := le_trans (by gcongr; nlinarith [NeZero.pos u]) large
  let copies : Finset (Link u × Fin k) := ((univ : Finset (ZMod u)) ×ˢ {true}) ×ˢ I
  have mem_copies (p : Link u × Fin k) : p ∈ copies ↔ p.1.2 = true ∧ p.2 ∈ I := by
    simp only [copies, mem_product, mem_univ, mem_singleton, true_and]
  have apart : (1 / 2 : ℝ) ≤ ((unif (Fin n)).iid (Link u × Fin k)).pr Injective := by
    have birthday := pr_not_injective (ι := Link u × Fin k) (α := Fin n)
    have rare : ((2 * u * k : ℕ) : ℝ) ^ 2 / n ≤ 1 / 2 := by
      rw [div_le_iff₀ (Nat.cast_pos.2 (NeZero.pos n))]
      linarith [show 2 * ((2 * u * k : ℕ) : ℝ) ^ 2 ≤ n from mod_cast large]
    rw [Law.pr_not, unif_fun, Fintype.card_fin, show Fintype.card (Link u × Fin k) = 2 * u * k by simp [mul_comm]]
      at birthday
    linarith
  calc _ ≤ ((unif (Fin n)).iid (Link u × Fin k)).ex fun z => ind (Injective z) * (1 / n ^ (u * #I)) := by
        rw [Law.ex_mul_const, ex_ind]
        exact mul_le_mul_of_nonneg_right apart (by positivity)
    _ ≤ ((unif (Fin n)).iid (Link u × Fin k)).pr fun a => Follows (source I e₀) (curry a) := by
        rw [← ex_ind _ fun a => Follows (source I e₀) (curry a),
          ex_resample _ copies fun a => ind (Follows _ (curry a))]
        refine Law.ex_mono _ fun z => ?_
        by_cases inj : Injective z
        · rw [ind_pos inj, one_mul, ex_ind]
          calc _ = ((unif (Fin n)).iid (Link u × Fin k)).pr fun fresh => ∀ p ∈ copies, fresh p = z (source I e₀ p) := by
                rw [Law.pr_pi_forall_mem _ copies fun p (v : Fin n) => v = z (source I e₀ p)]
                simp [pr_unif_eq, copies]
            _ ≤ _ := Law.pr_mono _ fun fresh agrees p q => ?_
          have copied (p : Link u × Fin k) : copies.piecewise fresh z p = z (source I e₀ p) := by
            by_cases h : p ∈ copies
            · rw [piecewise_eq_of_mem _ _ _ h, agrees p h]
            · rw [piecewise_eq_of_notMem _ _ _ h, source, ite_eq_right (mt (mem_copies p).2 h)]
          exact (congrArg₂ Eq (copied p) (copied q)).to_iff.trans inj.eq_iff
        · rw [ind_neg inj, zero_mul]
          exact Law.ex_nonneg _ _ fun _ => ind_nonneg _
    _ = (((unif (Fin n)).iid (Fin k)).iid (Link u)).pr (Follows (source I e₀)) :=
        congrArg (·.pr fun a => Follows (source I e₀) (curry a)) (Law.pi_uncurry fun _ : Link u × Fin k => unif (Fin n))
    _ ≤ _ := Law.ex_le_ex_of_mass_mul_le fun A => ?_
  split_ifs with ring
  · rw [mul_one, mul_one, Law.mass_pi, Law.mass_pi]
    gcongr with w
    refine le_trans ?_ (Positions.distinct.le_mass_tuple large' fun _ e e' same => (ring.eq_iff.1 same).1)
    simp [Law.mass_pi, mass_unif]
  · simp

/-- Every closed family of at most `2 u` tuples lies among the tuples chosen by `c`. -/
def Alone (t : ℕ) (c : Link u → Fin m) (G : Tuples n m k) : Prop :=
  ∀ J, #J ≤ 2 * u → ClosedOver t ∅ G J → J ⊆ univ.image c

theorem le_pr_ring_alone (large : 2 * (2 * u * k) ^ 2 ≤ n) (sparse : m * closedBound k t n (2 * k * (2 * u)) ≤ 1 / 4)
    {c : Link u → Fin m} (inj : Injective c) : 1 / 4 * (1 / n ^ (u * #I)) ≤
      (distinctTuples n m k).pr fun G => Follows (source I e₀) (G ∘ c) ∧ Alone t c G := by
  have large' : 2 * k ^ 2 ≤ n := le_trans (by gcongr; nlinarith [NeZero.pos u]) large
  set μ := Positions.distinct.tuple n k
  set S := (univ.image c)ᶜ with hS
  have ring : 1 / 2 * (1 / (n : ℝ) ^ (u * #I)) ≤ (μ.iid (Fin m)).pr fun G => Follows (source I e₀) (G ∘ c) :=
    (le_pr_ring large).trans_eq (congrArg (·.pr (Follows (source I e₀))) (Law.pi_map_comp (fun _ => μ) inj).symm)
  have alone (z : Tuples n m k) : 1 / 2 ≤ (μ.iid (Fin m)).pr fun fresh => Alone t c (S.piecewise fresh z) := by
    have few : #(positions z Sᶜ) ≤ k * (2 * u) := (card_positions_le _ _).trans (Nat.mul_le_mul_left k (by
      rw [hS, compl_compl]
      exact card_image_le.trans_eq (by simp [mul_comm])))
    have fails : ((μ.iid (Fin m)).pr fun fresh => ¬Alone t c (S.piecewise fresh z)) ≤ 1 / 2 :=
      calc _ ≤ (μ.iid (Fin m)).pr fun fresh => ∃ J ∈ (univ : Finset (Fin m)).powerset.erase ∅,
                #J ≤ 2 * u ∧ ClosedOver t (positions z Sᶜ) fresh J := by
            refine Law.pr_mono _ fun fresh h => ?_
            obtain ⟨J, small, closed, outside⟩ : ∃ J, #J ≤ 2 * u ∧ ClosedOver t ∅ (S.piecewise fresh z) J ∧
                ¬J ⊆ univ.image c := by simpa [Alone] using h
            obtain ⟨i, in_J, out⟩ := not_subset.1 outside
            exact ⟨J ∩ S, mem_erase.2 ⟨ne_empty_of_mem (mem_inter.2 ⟨in_J, mem_compl.2 out⟩), by simp⟩,
              (card_le_card inter_subset_left).trans small, closed.part⟩
        _ ≤ ∑ J ∈ (univ : Finset (Fin m)).powerset.erase ∅, closedBound k t n (2 * k * (2 * u)) ^ #J := by
            refine (Law.pr_exists_mem_le _ _ _).trans (sum_le_sum fun J _ => ?_)
            by_cases small : #J ≤ 2 * u
            · exact (Law.pr_mono _ fun _ => And.right).trans (pr_closedOver_le .distinct large' t (by nlinarith))
            · simpa [small] using pow_nonneg (closedBound_nonneg ..) _
        _ ≤ 1 / 2 := by
            have sum := sum_pow_card_le (univ : Finset (Fin m)) (closedBound_nonneg k t n (2 * k * (2 * u)))
            rw [card_fin] at sum
            linarith [sum (by linarith)]
    rw [Law.pr_not] at fails
    linarith
  rw [distinctTuples_eq, ← ex_ind, ex_resample _ S]
  calc _ ≤ (μ.iid (Fin m)).ex fun z => ind (Follows (source I e₀) (z ∘ c)) * (1 / 2) := by
        rw [Law.ex_mul_const, ex_ind]
        linarith
    _ ≤ _ := Law.ex_mono _ fun z => ?_
  have unchanged (fresh : Tuples n m k) : S.piecewise fresh z ∘ c = z ∘ c :=
    funext fun w => piecewise_eq_of_notMem _ _ _ (by simp [hS])
  by_cases h : Follows (source I e₀) (z ∘ c)
  · simpa only [unchanged, h, true_and, ind_true, one_mul, ex_ind] using alone z
  · simp [unchanged, h]

/-- Some tuples of the hypergraph form a ring. -/
def HasRing (source : W × Fin k → W × Fin k) (G : Tuples n m k) : Prop :=
  ∃ c : W → Fin m, Injective c ∧ Follows source (G ∘ c)

/-- A ring is the smallest cover with probability `Ω((m² / n ^ #I) ^ u)`. -/
theorem le_pr_hasRing (mem : e₀ ∈ I) (two : 2 ≤ #I) (large : 2 * (2 * u * k) ^ 2 ≤ n)
    (sparse : m * closedBound k #I n (2 * k * (2 * u)) ≤ 1 / 4) :
    ((m / (2 * u) : ℕ) : ℝ) ^ (2 * u) * (1 / 4 * (1 / n ^ (u * #I))) ≤
      (distinctTuples n m k).pr fun G => GirthAbove #I (2 * u - 1) G ∧ HasRing (source (u := u) I e₀) G := by
  have links : Fintype.card (Link u) = 2 * u := by simp [mul_comm]
  -- Each tuple of the ring is chosen from a block of its own.
  obtain ⟨block⟩ : Nonempty (Link u × Fin (m / (2 * u)) ↪ Fin m) :=
    Embedding.nonempty_of_card_le (by simpa [links, mul_comm u] using Nat.mul_div_le m (2 * u))
  let c (f : Link u → Fin (m / (2 * u))) (w : Link u) := block (w, f w)
  have inj (f) : Injective (c f) := fun w w' same => (Prod.mk.inj (block.injective same)).1
  have size (f) : #(univ.image (c f)) = 2 * u := by rw [card_image_of_injective _ (inj f), card_univ, links]
  let E (f) (G : Tuples n m k) := Follows (source I e₀) (G ∘ c f) ∧ Alone #I (c f) G
  calc _ = ∑ _f : Link u → Fin (m / (2 * u)), (1 / 4 * (1 / n ^ (u * #I)) : ℝ) := by simp [links, mul_comm u]
    _ ≤ ∑ f, (distinctTuples n m k).ex fun G => ind (E f G) :=
        sum_le_sum fun f _ => le_pr_ring_alone large sparse (inj f)
    _ ≤ _ := (Law.ex_sum ..).ge.trans (Law.ex_mono _ fun G => ?_)
  change _ ≤ ind _
  by_cases h : ∃ f, E f G
  · obtain ⟨f, ring, alone⟩ := h
    have only (f') (h : E f' G) : f' = f := funext fun w => by
      obtain ⟨w', -, same⟩ := mem_image.1
        (alone _ (size f').le (h.1.closed (inj f')) (mem_image_of_mem _ (mem_univ w)))
      obtain ⟨rfl, same⟩ := Prod.mk.inj (block.injective same)
      exact same.symm
    rw [Fintype.sum_eq_single f fun f' other => ind_neg (mt (only f') other)]
    refine ind_mono fun _ => ⟨fun J cover => not_le.1 fun small => ?_, _, inj f, ring⟩
    have closed : ClosedOver #I ∅ G J :=
      let ⟨marked, many, even⟩ := cover.2
      ⟨marked, many, fun v _ once => Nat.not_even_one (once ▸ even v)⟩
    have all := card_le_card (ring.subset_of_closed mem two cover.1 (alone J (by omega) closed) closed)
    have := NeZero.pos u
    rw [size] at all
    omega
  · rw [sum_eq_zero fun f _ => ind_neg fun hf => h ⟨f, hf⟩]
    exact ind_nonneg _

end SparseSearchToDecision
