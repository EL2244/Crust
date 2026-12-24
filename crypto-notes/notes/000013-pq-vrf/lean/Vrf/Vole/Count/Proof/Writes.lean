import Vrf.Vole.Count.Statement
import Vrf.Qrom.Proof.Plant.Top
/-! # Plantings that write listed answers -/
noncomputable section
namespace Vrf.Vole.Count
open Classical Common Qrom Function
open scoped ENNReal
variable {Ω Z α ι : Type} {V : Z → Type} {τ : PMF Ω} {tab : Ω → Table V} {put : Ω → (z : Z) → V z → Ω}
  {ν : (z : Z) → PMF (V z)} {o : Z → Bool}

/-- The points of a list of answers. -/
abbrev keys (l : List (Σ z, V z)) : List Z := l.map Sigma.fst
/-- The chance of a list of answers. -/
abbrev chance (ν : (z : Z) → PMF (V z)) (l : List (Σ z, V z)) : ℝ≥0∞ := (l.map fun e => ν e.1 e.2).prod

theorem step (f : Fresh τ tab put ν o) {z : Z} (hz : o z) (a : V z) (F : Ω → ℝ≥0∞) :
    ∑' W, τ W * ind (tab W z = a) * F W ≤ ν z a * ∑' w, τ w * F (put w z a) := by
  have back : ∀ (W : {W // tab W z = a}) v, put (put W.1 z v) z a = W.1 := fun W v => by
    have := f.back W.1 z v hz; rwa [W.2] at this
  have inj : Injective fun x : {W // tab W z = a} × V z => put x.1.1 z x.2 := fun x y e => by
    have e : put x.1.1 z x.2 = put y.1.1 z y.2 := e
    refine Prod.ext (Subtype.ext ?_) ?_
    · rw [← back x.1 x.2, e, back]
    · have := congrArg (fun w => tab w z) e
      simpa [f.writes _ _ _ hz] using this
  calc _ = ∑' W : {W // tab W z = a}, τ W.1 * F W.1 := by
        refine (tsum_congr fun W => ?_).trans (tsum_subtype {W | tab W z = a} fun W => τ W * F W).symm
        by_cases h : tab W z = a <;> simp [ind, h, Set.indicator]
    _ = ν z a * ∑' x : {W // tab W z = a} × V z, τ (put x.1.1 z x.2) * F (put (put x.1.1 z x.2) z a) := by
        rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
        refine tsum_congr fun W => ?_
        simp only [back, ENNReal.tsum_mul_right]
        rw [f.law W.1 z hz, W.2, mul_assoc]
    _ ≤ _ := mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective inj fun w => τ w * F (put w z a)) _

theorem putAll_off (f : Fresh τ tab put ν o) {l : List (Σ z, V z)} (c : ∀ z ∈ keys l, o z) (w : Ω) {z : Z} (h : z ∉ keys l) :
    tab (putAll put w l) z = tab w z := by
  induction l generalizing w with
  | nil => rfl
  | cons e l ih =>
    simp only [keys, List.map_cons, List.mem_cons, not_or, forall_eq_or_imp] at c h
    exact (ih c.2 (put w e.1 e.2) h.2).trans (by rw [f.writes _ _ _ c.1, update_of_ne h.1])

theorem cover_list (f : Fresh τ tab put ν o) {l : List (Σ z, V z)} (c : ∀ z ∈ keys l, o z) (nd : (keys l).Nodup) {u : Ω}
    (agree : ∀ e ∈ l, tab u e.1 = e.2) : τ u ≤ ∑' w, τ w * (chance ν l * ind (putAll put w l = u)) := by
  induction l with
  | nil =>
    refine le_trans ?_ (ENNReal.le_tsum u)
    simp [putAll, ind, chance]
  | cons e l ih =>
    simp only [keys, List.map_cons, List.mem_cons, forall_eq_or_imp, List.nodup_cons] at c nd agree
    refine (ih c.2 nd.2 agree.2).trans (le_trans (ENNReal.tsum_le_tsum fun W => ?_)
      ((step f c.1 e.2 fun W => chance ν l * ind (putAll put W l = u)).trans ?_))
    · by_cases h : putAll put W l = u
      · rw [ind_pos (p := tab W e.1 = e.2) (by rw [← putAll_off f c.2 W nd.1, h, agree.1]), mul_one]
      · simp [ind_neg h]
    · rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun w => le_of_eq ?_
      simp only [chance, List.map_cons, List.prod_cons, putAll, List.foldl_cons]
      ring

variable {κ : ℝ≥0∞} {l : ι → List (Σ z, V z)} {ok : Table V → ι → Prop} {out : Table V → ι → α → Prop}
/-- Enough triples write what the winning table holds. -/
theorem writes_covers (f : Fresh τ tab put ν o) (c : ∀ i, ∀ z ∈ keys (l i), o z) {win : Ω → α → Prop}
    (h : ∀ u y, win u y → ∃ I : Finset ι, 1 ≤ I.card * κ ∧ ∀ i ∈ I, (keys (l i)).Nodup ∧ (∀ e ∈ l i, tab u e.1 = e.2) ∧
      ∀ g : Table V, (∀ z, z ∉ keys (l i) → g z = tab u z) → ok g i ∧ out g i y) :
    (writes tab put ν κ l ok out).Covers τ win := fun u y hw => by
  obtain ⟨I, hI, H⟩ := h u y hw
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  refine le_trans ?_ (ENNReal.sum_le_tsum I)
  calc τ u ≤ I.card * κ * τ u := le_mul_of_one_le_left' hI
    _ = ∑ _i ∈ I, κ * τ u := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := Finset.sum_le_sum fun i hi => ?_
  obtain ⟨nd, agree, inv⟩ := H i hi
  refine (mul_le_mul_right (cover_list f (c i) nd agree) κ).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun w => ?_
  by_cases e : putAll put w (l i) = u
  · obtain ⟨a, b⟩ := inv (tab w) fun z hz => by rw [← e, putAll_off f (c i) w hz]
    simp only [writes, ind_pos e, ind_pos a, ind_pos (And.intro e b), chance]
    exact le_of_eq (by ring)
  · simp [ind_neg e]

theorem writes_load (f : Fresh τ tab put ν o) (c : ∀ i, ∀ z ∈ keys (l i), o z) (w : Ω) (z : Z) :
    (writes tab put ν κ l ok out).load tab w z ≤ ∑' i, κ * chance ν (l i) * ind (ok (tab w) i ∧ z ∈ keys (l i)) := by
  refine ENNReal.tsum_le_tsum fun i => ?_
  simp only [writes, ind_and, chance, mul_assoc]
  gcongr
  exact ind_mono fun h => by_contra fun n => h (putAll_off f (c i) w n)
theorem writes_off (f : Fresh τ tab put ν o) (c : ∀ i, ∀ z ∈ keys (l i), o z) (w : Ω) {z : Z} (h : ∀ i, z ∉ keys (l i)) :
    (writes tab put ν κ l ok out).load tab w z = 0 :=
  le_antisymm ((writes_load f c w z).trans (by simp [ind_neg, h])) zero_le
theorem writes_heap (w : Ω) (y : α) :
    (writes tab put ν κ l ok out).heap w y = ∑' i, κ * chance ν (l i) * ind (ok (tab w) i ∧ out (tab w) i y) :=
  tsum_congr fun i => by simp only [writes, ind_and, chance, mul_assoc]

/-- The bound of Vrf.Qrom.planting, for a planting with bounds on each table. -/
theorem Serves.wins {P : Planting Ω α} {win m} {ε ε' : ℝ} (s : Serves P τ tab win m ε ε') (h0 : 0 ≤ ε) (h0' : 0 ≤ ε')
    (mo : ∀ z, m z → o z) {n : ℕ} (hn : ε' ≤ n * ε) {p j q d h} (c : Counted Qrom.all o j q d h p) :
    wins τ tab p win ≤ Core.work (j * q) d (h + n) * ε :=
  (Qrom.plant Ω Z α V τ tab P win p o j q d h ε ε' h0 h0' c s.1 (fun w z hz => s.2.1 w z fun k => hz (mo z k))
    (mean_le _ fun w _ => iSup_le (s.2.2.1 w)) (mean_le _ fun w _ => iSup_le (s.2.2.2 w))).2.1 n hn
theorem Serves.mono {P : Planting Ω α} {win m} {ε ε' δ δ' : ℝ} (s : Serves P τ tab win m ε ε') (h : ε ≤ δ) (h' : ε' ≤ δ') :
    Serves P τ tab win m δ δ' :=
  ⟨s.1, s.2.1, fun w z => (s.2.2.1 w z).trans (ENNReal.ofReal_le_ofReal h),
    fun w y => (s.2.2.2 w y).trans (ENNReal.ofReal_le_ofReal h')⟩
end Vrf.Vole.Count
