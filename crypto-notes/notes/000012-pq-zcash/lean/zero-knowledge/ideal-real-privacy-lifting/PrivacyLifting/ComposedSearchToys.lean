import PrivacyLifting.ResamplingAskedSet
import PrivacyLifting.SearchToysMutants
/-! Join, toys and mutants for search with h = g∘f and for reopening on equal list names. -/
open Finset Classical
noncomputable section
namespace SearchSampler

/-- The two parts fit: one program names all ρ words from its coins and the answers of a uniform g. -/
theorem joined (C W X V : Type) [Fintype C] [Fintype W] [Fintype X] [Fintype V] [Nonempty V] (f : W × W × W → X) (T : W → ℝ)
    (Q : W × W → ℝ) (κ : C → ℝ) (N N' n n' ρ : ℕ) (A : C × (X → V) → Finset X) (w : C × (X → V) → Fin ρ → W) (ε' ε'' : ℝ)
    (hT : IsLaw T) (hQ : IsLaw Q) (hκ : IsLaw κ) (hn : 2 * √N + 1 ≤ n) (hn' : 2 * √N' + 1 ≤ n')
    (hA : ∀ ω, 4 * (A ω).card ≤ min N N') (h4 : 4 ∣ N) (h4' : 4 ∣ N')
    (hq : ∀ c g g', (∀ x ∈ A (c, g), g' x = g x) → A (c, g') = A (c, g) ∧ w (c, g') = w (c, g))
    (h1 : ∀ r, pr (both (both κ (unif (X → V))) (iid Q n')) (fun z => Rep fun i => f (w z.1 r, z.2 i)) ≤ ε')
    (h2 : pr (iid (both T (both T T)) n) (fun b => Rep fun j => f (b j)) ≤ ε'') :
    pr (both (both κ (unif (X → V))) (both (iid (iid Q N') ρ) (iid (both T (both T T)) N)))
      (fun z => ∃ r, Miss (fun i => z.1.2 (f (w z.1 r, z.2.1 r i))) (fun j => z.1.2 (f (z.2.2 j)))) ≤
      5 * ε'' + ρ * (5 * ε' + (N * (1 / Fintype.card V) / 2 + Real.exp (-(1 / Fintype.card V) * N * N' / 32))) :=
  searchComposed W X V _ f (fun ω => ω.2) T Q _ N N' n n' ρ w ε' ε'' _ hT hQ (law_both hκ law_unif) hn hn' h1 h2 fun r =>
    asked C _ W X V κ _ N N' (fun z j => f (z.2 j)) (fun v z i => f (v, z.1 i)) A (fun ω => w ω r) hκ
      (law_both (law_iid hQ N') (law_iid (law_both hT (law_both hT hT)) N)) hA h4 h4'
      fun c g g' h => ⟨(hq c g g' h).1, congrFun (hq c g g' h).2 r⟩

def SearchComposedDial (a b : ℝ) : Prop := ∀ (W X V Ω : Type) [Fintype W] [Fintype Ω] (f : W × W × W → X) (g : Ω → X → V) (T : W → ℝ) (Q : W × W → ℝ) (μ : Ω → ℝ)
  (N N' n n' ρ : ℕ) (w : Ω → Fin ρ → W) (ε' ε'' εg : ℝ), IsLaw T → IsLaw Q → IsLaw μ → 2 * √N + 1 ≤ n → 2 * √N' + 1 ≤ n' → let ν := both T (both T T)
  (∀ r, pr (both μ (iid Q n')) (fun z => Rep fun i => f (w z.1 r, z.2 i)) ≤ ε') → pr (iid ν n) (fun b => Rep fun j => f (b j)) ≤ ε'' →
  (∀ r, pr (both μ (both (iid Q N') (iid ν N))) (fun z => Game (g z.1) (fun i => f (w z.1 r, z.2.1 i)) (fun j => f (z.2.2 j))) ≤ εg) →
  pr (both μ (both (iid (iid Q N') ρ) (iid ν N))) (fun z => ∃ r, Miss (fun i => g z.1 (f (w z.1 r, z.2.1 r i))) (fun j => g z.1 (f (z.2.2 j))))
    ≤ a * ε'' + ρ * (b * ε' + εg)
theorem dial_searchComposed : SearchComposedDial 5 5 ↔ SearchComposed := Iff.rfl
theorem notMany : ¬ Many (fun _ : Fin 16 => ()) := fun h => by
  have : (univ.image fun _ : Fin 16 => ()).card ≤ 1 := (card_le_univ _).trans (by simp)
  unfold Many at h
  have : 16 ≤ 2 * 1 := h.trans (Nat.mul_le_mul_left 2 (by convert this))
  omega
/-- Mutant: no table term. No tries, so a sure miss; the table shows one value, so ε_g = 0. -/
theorem mutant_no_table_term : ¬ SearchComposedDial 0 5 := fun hm => by
  have u2 := law_both unit_law unit_law
  have u3 := law_both unit_law u2
  have := hm Unit Unit Unit Unit (fun _ => ()) (fun _ _ => ()) _ _ _ 16 0 9 1 1 (fun _ _ => ()) 0 1 0 unit_law u2 unit_law sq16 (by simp)
    (fun _ => (pr_none _ fun _ ⟨i, j, c, _⟩ => c (Subsingleton.elim i j)).le) (pr_le_one (law_iid u3 9) _)
    (fun _ => (pr_none _ fun _ h => notMany h.2.2).le)
  rw [pr_all (law_both unit_law (law_both (law_iid (law_iid u2 0) 1) (law_iid u3 16))) fun _ => ⟨0, fun i => i.elim0⟩] at this
  norm_num at this
/-- Mutant: no tries term. -/
theorem mutant_no_tries_term : ¬ SearchComposedDial 5 0 := fun hm => by
  have u2 := law_both unit_law unit_law
  have u3 := law_both unit_law u2
  have := hm Unit Unit Unit Unit (fun _ => ()) (fun _ _ => ()) _ _ _ 0 16 1 9 1 (fun _ _ => ()) 1 0 0 unit_law u2 unit_law (by simp) sq16
    (fun _ => pr_le_one (law_both unit_law (law_iid u2 9)) _) (pr_none _ fun _ ⟨i, j, c, _⟩ => c (Subsingleton.elim i j)).le
    (fun _ => (pr_none _ fun _ h => notMany h.2.1).le)
  rw [pr_all (law_both unit_law (law_both (law_iid (law_iid u2 16) 1) (law_iid u3 0))) fun _ => ⟨0, fun _ j => j.elim0⟩] at this
  norm_num at this
/-- Toy: 1024 words, f = last word, g constant or the identity by a coin, N = N' = 16: premises hold, bound 0.9. -/
theorem toy_searchComposed : let T := fun _ : Wd => (1 / 1024 : ℝ); let g := fun (ω : Bool) (x : Wd) => if ω then x else 0
    pr (both (fun _ : Bool => (1 / 2 : ℝ)) (both (iid (iid Qu 16) 1) (iid (both T (both T T)) 16)))
      (fun z => ∃ r, Miss (fun i => g z.1 (z.2.1 r i).2) (fun j => g z.1 (z.2.2 j).2.2)) ≤ 9 / 10 := by
  intro T g
  have hT : IsLaw T := ⟨fun _ => by norm_num [T], by simp [T]⟩
  have hB : IsLaw (fun _ : Bool => (1 / 2 : ℝ)) := ⟨fun _ => by norm_num, by simp⟩
  have h3 := law_both hT (law_both hT hT)
  have hM := law_both (law_iid lawQ 16) (law_iid h3 16)
  have := searchComposed Wd Wd Wd Bool (fun t => t.2.2) g T Qu _ 16 16 9 9 1 (fun _ _ => 0) (81 / 2048) (81 / 2048) (1 / 2) hT lawQ hB sq16 sq16
    (fun _ => (pr_snd hB (iid Qu 9) (fun b => Rep fun i => (b i).2)).le.trans
      ((pr_snd unit_law (iid Qu 9) (fun b => Rep fun i => (b i).2)).ge.trans (repQ (fun x => x) fun _ _ e => e)))
    ((rep_le h3 (fun u => u.2.2) 9).trans (le_of_eq (by simp [pr, both, T, Fintype.sum_prod_type]; norm_num)))
    (fun _ => (pr_mono (law_both hB hM) (F := fun z => z.1 = true) fun z h => by
      by_contra c
      exact h.1 0 0 (by simp [g, c])).trans ((pr_fst _ hM (· = true)).le.trans (pr_point _ _).le))
  refine this.trans ?_
  norm_num

def RandGDial (c : ℕ) : Prop := ∀ (X V : Type) [Fintype X] [Fintype V] [Nonempty V] (N N' : ℕ) (s : Fin N → X) (t : Fin N' → X) (A : Finset X) (g₀ : X → V),
  Many s → Many t → c * A.card ≤ min N N' → 4 ∣ N → 4 ∣ N' → let δ : ℝ := 1 / Fintype.card V
  pr (unif (X → V)) (fun g => Miss (A.piecewise g₀ g ∘ t) (A.piecewise g₀ g ∘ s)) ≤ N * δ / 2 + Real.exp (-δ * N * N' / 32)
theorem dial_randG : RandGDial 4 ↔ RandG := Iff.rfl
theorem many_inj {X : Type} {n : ℕ} {a : Fin n → X} (h : Function.Injective a) : Many a := by
  unfold Many; rw [card_image_of_injective _ h]; simp; omega
theorem numG : ((4 : ℕ) : ℝ) * (1 / Fintype.card (Fin 8)) / 2 + Real.exp (-(1 / Fintype.card (Fin 8)) * (4 : ℕ) * (128 : ℕ) / 32) ≤ 7 / 12 := by
  have b := exp_neg_le (y := 2) (by norm_num)
  norm_num at b ⊢; linarith
/-- A point set with no computable equality, so that instances match the statements. -/
def Pt := Fin 4 ⊕ Fin 128
instance : Fintype Pt := inferInstanceAs (Fintype (Fin 4 ⊕ Fin 128))
def ps : Fin 4 → Pt := Sum.inl
def pt : Fin 128 → Pt := Sum.inr
def sep : Pt → Fin 8 := Sum.elim (fun _ => 0) (fun _ => 1)
theorem sep_miss : Miss (sep ∘ pt) (sep ∘ ps) := fun _ _ => (by decide : (1 : Fin 8) ≠ 0)
/-- Toy: 4 table points, 128 tries, 8 values, one point fixed: premises hold, bound 7/12, and a miss can happen. -/
theorem toy_randG : pr (unif (Pt → Fin 8)) (fun g => Miss (({ps 0} : Finset Pt).piecewise sep g ∘ pt) (({ps 0} : Finset Pt).piecewise sep g ∘ ps)) ≤ 7 / 12 ∧
    Miss (({ps 0} : Finset Pt).piecewise sep sep ∘ pt) (({ps 0} : Finset Pt).piecewise sep sep ∘ ps) :=
  ⟨(randG Pt (Fin 8) 4 128 ps pt {ps 0} sep (many_inj Sum.inl_injective) (many_inj Sum.inr_injective) (by simp) (by norm_num) (by norm_num)).trans numG,
    by rw [piecewise_same]; exact sep_miss⟩
/-- Mutant: no cap on the fixed set. -/
theorem mutant_no_cap : ¬ RandGDial 0 := fun hm => by
  have := (hm Pt (Fin 8) 4 128 ps pt univ sep (many_inj Sum.inl_injective) (many_inj Sum.inr_injective) (by simp) (by norm_num) (by norm_num)).trans numG
  rw [pr_all law_unif fun g => by rw [piecewise_univ]; exact sep_miss] at this
  norm_num at this
/-- Toy: the program asks one point and names its value, which shifts the tries. -/
theorem toy_asked : pr (both (both (fun _ : Unit => (1 : ℝ)) (unif (Pt → Fin 8))) (fun _ : Unit => (1 : ℝ)))
    (fun z => Game z.1.2 (fun i => pt (i + (z.1.2 (ps 0)).castLE (by norm_num))) ps) ≤ 7 / 12 :=
  (asked Unit Unit (Fin 8) Pt (Fin 8) _ _ 4 128 (fun _ => ps) (fun v _ i => pt (i + v.castLE (by norm_num))) (fun _ => {ps 0}) (fun ω => ω.2 (ps 0))
    unit_law unit_law (by simp) (by norm_num) (by norm_num) fun _ _ _ h => ⟨rfl, h _ (by simp)⟩).trans numG

def AskedDial (on : Prop) : Prop := ∀ (C Z W X V : Type) [Fintype C] [Fintype Z] [Fintype X] [Fintype V] [Nonempty V] (κ : C → ℝ) (ξ : Z → ℝ) (N N' : ℕ) (s : Z → Fin N → X)
  (t : W → Z → Fin N' → X) (A : C × (X → V) → Finset X) (w : C × (X → V) → W), IsLaw κ → IsLaw ξ → (∀ ω, 4 * (A ω).card ≤ min N N') → 4 ∣ N → 4 ∣ N' →
  (∀ c g g', (∀ x ∈ A (c, g), g' x = g x) → A (c, g') = A (c, g) ∧ (on → w (c, g') = w (c, g))) → let δ : ℝ := 1 / Fintype.card V
  pr (both (both κ (unif (X → V))) ξ) (fun z => Game z.1.2 (t (w z.1) z.2) (s z.2)) ≤ N * δ / 2 + Real.exp (-δ * N * N' / 32)
theorem dial_asked : AskedDial True ↔ Asked := by simp only [AskedDial, Asked, true_imp_iff]
theorem row {X : Type} [Fintype X] (s : Fin 4 → X) (b : Fin 10 → X) (bi : Function.Injective b) (d : ∀ j k, b k ≠ s j) :
    pr (unif (X → Fin 8)) (fun g => ∀ k, ∃ j, g (b k) = g (s j)) ≤ (1 / 2) ^ 10 := by
  obtain ⟨R, _, σ, hσ⟩ : ∃ (R : Type) (_ : Fintype R) (σ : R ⊕ Fin 10 ≃ X), ∀ j, σ (Sum.inr j) = b j :=
    ⟨{x // ¬ x ∈ Set.range b}, inferInstance, (Equiv.sumComm _ _).trans
      ((Equiv.sumCongr (Equiv.ofInjective b bi) (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range b))), fun j => rfl⟩
  have ex : ∀ i, ∃ r, σ (Sum.inl r) = s i := fun i => by
    obtain ⟨r | j, e⟩ := σ.surjective (s i)
    · exact ⟨r, e⟩
    · exact absurd ((hσ j).symm.trans e) (d i j)
  choose a' ha' using ex
  have hq : IsLaw (unif (Fin 8)) := law_unif
  have eu : unif (X → Fin 8) = fun g : X → Fin 8 => ∏ x, unif (Fin 8) (g x) := by funext g; simp [unif]
  have hμ : IsLaw (fun c : R → Fin 8 => ∏ x, unif (Fin 8) (c x)) := by
    have : (fun c : R → Fin 8 => ∏ x, unif (Fin 8) (c x)) = unif (R → Fin 8) := by funext g; simp [unif]
    rw [this]; exact law_unif
  rw [eu, split1 σ, pr_both]
  refine avg_const hμ fun c => ?_
  simp only [← hσ, ← ha', σ.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  rw [pr_iid_all (unif (Fin 8)) (fun v => ∃ j, v = c (a' j))]
  refine pow_le_pow_left₀ (pr_nonneg hq _) ((pr_union hq fun j v => v = c (a' j)).trans ?_) _
  simp only [pr_point, unif]; norm_num
def Pu := Fin 4 ⊕ Fin 128 × Fin 10
instance : Fintype Pu := inferInstanceAs (Fintype (Fin 4 ⊕ Fin 128 × Fin 10))
def us : Fin 4 → Pu := Sum.inl
def ut (i : Fin 128) (k : Fin 10) : Pu := Sum.inr (i, k)
/-- Mutant: the word may read g beyond the asked set. It then picks tries that miss, with chance at least 7/8. -/
theorem mutant_word_reads_g : ¬ AskedDial False := fun hm => by
  let w : (Pu → Fin 8) → Fin 128 → Fin 10 := fun g i => epsilon fun k => ¬ ∃ j, g (ut i k) = g (us j)
  have a := (hm Unit Unit (Fin 128 → Fin 10) Pu (Fin 8) _ _ 4 128 (fun _ => us) (fun v _ i => ut i (v i)) (fun _ => ∅) (fun ω => w ω.2)
    unit_law unit_law (by simp) (by norm_num) (by norm_num) fun _ _ _ _ => ⟨rfl, False.elim⟩).trans numG
  have hu : IsLaw (unif (Pu → Fin 8)) := law_unif
  rw [pr_fst _ unit_law (fun ω : Unit × (Pu → Fin 8) => Game ω.2 (fun i => ut i (w ω.2 i)) us),
    pr_snd unit_law _ (fun g : Pu → Fin 8 => Game g (fun i => ut i (w g i)) us)] at a
  have b := (pr_union hu fun i g => ∀ k, ∃ j, g (ut i k) = g (us j)).trans (sum_le_sum fun i _ =>
    row us (ut i) (fun _ _ e => congrArg Prod.snd (Sum.inr_injective e)) fun _ _ => Sum.inr_ne_inl)
  have c := pr_compl hu fun g => ∃ i, ∀ k, ∃ j, g (ut i k) = g (us j)
  have d := pr_mono hu (E := fun g => ¬ ∃ i, ∀ k, ∃ j, g (ut i k) = g (us j)) (F := fun g => Game g (fun i => ut i (w g i)) us) fun g h =>
    ⟨fun i j e => epsilon_spec (p := fun k => ¬ ∃ j, g (ut i k) = g (us j)) (not_forall.mp fun x => h ⟨i, x⟩) ⟨j, e⟩,
      many_inj fun _ _ e => congrArg Prod.fst (Sum.inr_injective e), many_inj Sum.inl_injective⟩
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at b
  norm_num only at b
  linarith

def Hhead : Hs ℕ := ⟨Encodable.encode, Nat.pair, fun d r => Nat.pair d
  (if r = Encodable.encode ([4, 5, 6] ++ List.replicate 13 0) then Encodable.encode ([1, 2, 3] ++ List.replicate 13 0) else r)⟩
/-- Toy: chunk values differ, list names agree, and the list [4] is stamped. -/
theorem toy_heads : hch Hhead [1, 2, 3] ≠ hch Hhead [4, 5, 6] ∧ Stamp Hhead (· ≤ 3) (L Hhead [4]) :=
  ⟨fun e => absurd (Encodable.encode_injective (α := List ℕ) e) (by decide),
    (heads ℕ Hhead (· ≤ 3)).2 _ _ ⟨1, by norm_num⟩ (opensL Hhead [4] (by simp)) fun w hw => by
      have : w = 4 := by simpa using hw
      subst this
      refine ⟨1, 2, 3, 5, 6, by norm_num, by norm_num, by norm_num, ?_⟩
      simp only [L, hch, Hhead, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, zero_add, ite_self, ite_true]⟩
/-- Mutant: reopening with no equal names. -/
theorem mutant_no_equal_names : ¬ ∀ (W : Type) [Zero W] (H : Hs W) (x y z w : W), Gather H (L H [x, y, z]) (L H []) (L H [w]) := fun hm =>
  mutant_no_meeting fun W _ H P n m ⟨x, hx⟩ ho =>
    lower H P n m ⟨x, hx⟩ ho fun w _ => Stamp.one (reopen W H P x x x hx hx hx).1 (hm W H x x x w)
end SearchSampler
