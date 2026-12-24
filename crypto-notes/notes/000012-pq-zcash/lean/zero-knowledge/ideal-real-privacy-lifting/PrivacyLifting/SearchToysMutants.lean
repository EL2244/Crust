import PrivacyLifting.MeetingToysMutants
/-! Toys and mutants for SearchAny, and for Gather's free list. -/
open Finset Classical
noncomputable section
namespace SearchSampler

theorem rep_le {U V : Type} [Fintype U] {Q : U → ℝ} (hQ : IsLaw Q) (f : U → V) (n : ℕ) :
    pr (iid Q n) (fun b => Rep fun i => f (b i)) ≤ n * n * pr (both Q Q) (fun z => f z.1 = f z.2) / 2 := by
  refine le_trans ?_ (dup_avg (iid Q n) (fun a i => f (a i)) (pr_nonneg (law_both hQ hQ) _)
    (fun i j hij => (pair_iid hQ f i j hij).le))
  rw [pr_eq]
  refine avg_le (law_iid hQ n) fun b => ?_
  by_cases h : Rep fun i => f (b i)
  swap
  · rw [ind_neg h]; exact dup_nonneg _
  rw [ind_pos h]
  have key : ∀ i j, j < i → f (b j) = f (b i) → 1 ≤ dup fun i => f (b i) := fun i j h1 h2 => by
    refine le_trans ?_ (single_le_sum (f := fun i => ∑ j, ind (j < i ∧ f (b j) = f (b i)))
      (fun _ _ => sum_nonneg fun _ _ => ind_nonneg _) (mem_univ i))
    refine le_trans ?_ (single_le_sum (f := fun j => ind (j < i ∧ f (b j) = f (b i))) (fun _ _ => ind_nonneg _) (mem_univ j))
    exact (ind_pos ⟨h1, h2⟩).ge
  obtain ⟨i, j, hij, e⟩ := h
  rcases lt_or_gt_of_ne hij with c | c
  · exact key j i c e
  · exact key i j c e.symm

/-- SearchAny with the threshold 1/8 for a spread word as a parameter. -/
def SearchAnyDial (β : ℝ) : Prop := ∀ (W V Ω : Type) [Fintype W] [Fintype V] [Fintype Ω] (h : W × W × W → V) (T : W → ℝ) (Q : W × W → ℝ)
  (μ : Ω → ℝ) (N N' n ρ : ℕ) (w : Ω → Fin ρ → W) (εR ε' : ℝ), IsLaw T → IsLaw Q → IsLaw μ → 2 * √N' + 1 ≤ n →
  let ν := both T (both T T); let δ : ℝ := 1 / Fintype.card V; let π := fun v => pr ν (fun t => h t = v)
  pr μ (fun ω => ∃ r, β < pr Q (fun u => π (h (w ω r, u)) < δ / 2)) ≤ εR →
  (∀ r, pr (both μ (iid Q n)) (fun z => Rep fun i => h (w z.1 r, z.2 i)) ≤ ε') →
  pr (both μ (both (iid (iid Q N') ρ) (iid ν N))) (fun z => ∃ r, Miss (fun i => h (w z.1 r, z.2.1 r i)) (fun j => h (z.2.2 j)))
    ≤ εR + ρ * (Real.exp (-N' / 32) + 5 * ε' + Real.exp (-δ * N * N' / 4))
theorem dial_searchAny : SearchAnyDial (1 / 8) ↔ SearchAny := Iff.rfl

abbrev Wd := ZMod 1024
def Qu : Wd × Wd → ℝ := fun _ => 1 / 1024 / 1024
theorem lawQ : IsLaw Qu := ⟨fun _ => by norm_num [Qu], by simp [Qu]; norm_num⟩
theorem sq16 : 2 * √((16 : ℕ) : ℝ) + 1 ≤ ((9 : ℕ) : ℝ) := by
  have : √((16 : ℕ) : ℝ) ≤ 4 := Real.sqrt_le_iff.mpr (by norm_num)
  push_cast at this ⊢; linarith
theorem nums : Real.exp (-(1 / 2)) + 5 * (81 / 2048) + Real.exp (-16) ≤ 93 / 100 := by
  have a := exp_neg_le (y := 1 / 2) (by norm_num)
  have b := exp_neg_le (y := 16) (by norm_num)
  norm_num at a b ⊢; linarith
theorem repQ {V : Type} (f : Wd → V) (hf : Function.Injective f) :
    pr (both (fun _ : Unit => (1 : ℝ)) (iid Qu 9)) (fun z => Rep fun i => f (z.2 i).2) ≤ 81 / 2048 := by
  rw [pr_both]
  simp only [univ_unique, sum_singleton, one_mul]
  refine (rep_le lawQ (fun u => f u.2) 9).trans (le_of_eq ?_)
  simp [pr, both, Qu, Fintype.sum_prod_type, hf.eq_iff]; norm_num

/-- Toy: 1024 words, h = last word, N = 4096, N' = 16, n = 9, one upload: premises hold, bound 0.93. -/
theorem toy_searchAny : let T := fun _ : Wd => (1 / 1024 : ℝ); let h := fun t : Wd × Wd × Wd => t.2.2
    pr (both (fun _ : Unit => (1 : ℝ)) (both (iid (iid Qu 16) 1) (iid (both T (both T T)) 4096)))
      (fun z => ∃ r, Miss (fun i => h (0, z.2.1 r i)) (fun j => h (z.2.2 j))) ≤ 93 / 100 := by
  intro T h
  have p : ∀ v, pr (both T (both T T)) (fun t => h t = v) = 1 / 1024 := fun v => by
    simp only [pr_both, h, pr_point]; simp [T]
  have := searchAny Wd Wd Unit h T Qu (fun _ => 1) 4096 16 9 1 (fun _ _ => 0) 0 (81 / 2048)
    ⟨fun _ => by norm_num [T], by simp [T]⟩ lawQ unit_law sq16
    (by simp only [p]; norm_num [pr]) (fun _ => repQ (fun x => x) fun _ _ e => e)
  refine this.trans (le_trans (le_of_eq ?_) nums)
  simp; norm_num

/-- Mutant: no premise on spread (threshold 1). h marks the word 0, which the table never draws. -/
theorem mutant_no_spread : ¬ SearchAnyDial 1 := by
  intro hm
  let T : Wd → ℝ := fun x => if x = 1 then 1 else 0
  have hT : IsLaw T := ⟨fun x => by simp only [T]; split_ifs <;> norm_num, by simp [T]⟩
  have := hm Wd (Wd × Prop) Unit (fun t => (t.2.2, t.1 = 1)) T Qu (fun _ => 1) 8192 16 9 1 (fun _ _ => 0) 0 (81 / 2048)
    hT lawQ unit_law sq16 (by simp [fun E => not_lt.mpr (pr_le_one lawQ E)]; simp [pr])
    (fun _ => repQ (fun x => (x, (0 : Wd) = 1)) fun _ _ e => congrArg Prod.fst e)
  have hL := law_both unit_law (law_both (law_iid (law_iid lawQ 16) 1) (law_iid (law_both hT (law_both hT hT)) 8192))
  have one : pr (both (fun _ : Unit => (1 : ℝ)) (both (iid (iid Qu 16) 1) (iid (both T (both T T)) 8192)))
      (fun z => ∃ r, Miss (fun i => ((z.2.1 r i).2, (0 : Wd) = 1)) (fun j => ((z.2.2 j).2.2, (z.2.2 j).1 = 1))) = 1 := by
    rw [pr_eq]
    refine Eq.trans (sum_congr rfl fun z _ => ?_) hL.2
    by_cases c : ∀ j, (z.2.2 j).1 = 1
    · rw [ind_pos ⟨0, fun i j e => absurd ((congrArg Prod.snd e).mpr (c j)) (show ¬ ((0 : Wd) = 1) by decide)⟩, mul_one]
    · obtain ⟨j, hj⟩ := not_forall.mp c
      have : iid (both T (both T T)) 8192 z.2.2 = 0 := prod_eq_zero (mem_univ j) (by simp [both, T, hj])
      simp only [both] at this ⊢
      rw [this]; simp
  have := (one.ge.trans this).trans (le_trans (le_of_eq (by simp; norm_num)) nums)
  norm_num at this

theorem hone_inj (a b : List ℕ) (h : Hone.ch a = Hone.ch b) :
    (if a = [4, 5, 6] ++ List.replicate 13 0 then [1, 2, 3] ++ List.replicate 13 0 else a) =
    (if b = [4, 5, 6] ++ List.replicate 13 0 then [1, 2, 3] ++ List.replicate 13 0 else b) := Encodable.encode_injective h
/-- Mutant: Gather with no free list D cannot turn the met triple into the one-word list. -/
theorem mutant_no_drop : ¬ ∃ ml mr my, Opens Hone (L Hone [1, 2, 3]) ml ∧ Opens Hone (L Hone []) mr ∧
    Opens Hone (L Hone [4]) my ∧ my = ml + mr := by
  rintro ⟨ml, mr, my, ⟨d, r, _, t, e⟩, -, ⟨d', r', _, t', e'⟩, s⟩
  simp only [L, show Hone.ls = Nat.pair from rfl, Nat.pair_eq_pair] at e e'
  obtain ⟨rfl, e⟩ := e
  obtain ⟨rfl, e'⟩ := e'
  cases t with | chunk c _ =>
  cases t' with | chunk c' _ =>
  have e := hone_inj ([1, 2, 3] ++ List.replicate 13 0) c e
  have e' := hone_inj ([4] ++ List.replicate 15 0) c' e'
  have hc' : c' = [4] ++ List.replicate 15 0 := by
    split_ifs at e' with h1 h2 h2
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd e' (by decide)
    · exact e'.symm
  have hc : c = [4, 5, 6] ++ List.replicate 13 0 ∨ c = [1, 2, 3] ++ List.replicate 13 0 := by
    split_ifs at e with h1 h2 h2
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact Or.inl h2
    · exact Or.inr e.symm
  subst hc'
  rcases hc with rfl | rfl
  · have := congrArg (5 ∈ ·) s; simp at this
  · have := congrArg (1 ∈ ·) s; simp at this
end SearchSampler
