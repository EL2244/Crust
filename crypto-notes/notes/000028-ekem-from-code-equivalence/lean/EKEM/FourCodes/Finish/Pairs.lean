import EKEM.Background.RandomCodes
import EKEM.Straight.Duals

/-! # From known coordinates to the mask (Section 12.3, Step 4)

If enough coordinates are known to determine a codeword, then linear equations single out true pairs. In a space of true
pairs, each coordinate has the same entries as its image, up to sign, and that is how its image is found. -/

noncomputable section
namespace EKEM.Finish
open Complexity Finset Module
set_option synthInstance.maxSize 2048

variable {m ℓ N : ℕ}

/-- The image of a coordinate, and whether it is negated. -/
abbrev Link (N : ℕ) : Type := Fin N × Prop

abbrev WordPair (N : ℕ) : Type := (Fin N → F) × (Fin N → F)

open Classical in
/-- The equation `c' j = ± c i` that the link `(j, ±)` for the coordinate `i` puts on a pair `(c, c')`. -/
def equation (i : Fin N) (g : Link N) : WordPair N →ₗ[F] F :=
  .proj g.1 ∘ₗ .snd F _ _ - (if g.2 then -1 else 1 : F) • .proj i ∘ₗ .fst F _ _

open Classical in
theorem equation_eq_zero {i : Fin N} {g : Link N} {p : WordPair N} :
    equation i g p = 0 ↔ p.2 g.1 = if g.2 then -p.1 i else p.1 i := by
  by_cases h : g.2 <;> simp [equation, h, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- The links of a mask. -/
def links (μ : Mask m) (ℓ : ℕ) : Fin (m + ℓ) → Link (m + ℓ) :=
  Fin.append (fun i => ((μ.perm i).castAdd ℓ, μ.negates i = true)) fun i => (i.natAdd m, False)

theorem equation_links (μ : Mask m) (c : Fin (m + ℓ) → F) (t) : equation t (links μ ℓ t) (c, μ.applyFirst c) = 0 := by
  induction t using Fin.addCases <;> simp [equation_eq_zero, links, Mask.applyFirst, Mask.apply_perm]

open Classical in
theorem applyFirst_links (μ : Mask m) (c : Fin (m + ℓ) → F) (t) :
    μ.applyFirst c (links μ ℓ t).1 = if (links μ ℓ t).2 then -c t else c t :=
  (equation_eq_zero (p := (c, μ.applyFirst c))).1 (equation_links μ c t)

theorem links_fixed (μ : Mask m) {t : Fin (m + ℓ)} (h : m ≤ t.val) : links μ ℓ t = (t, False) := by
  induction t using Fin.addCases with
  | left i => exact absurd i.2 (not_lt.2 h)
  | right i => exact Fin.append_right ..

theorem links_surjective (μ : Mask m) (t : Fin (m + ℓ)) : ∃ j, (links μ ℓ j).1 = t := by
  induction t using Fin.addCases with
  | left j => exact ⟨(μ.perm.symm j).castAdd ℓ, by simp [links]⟩
  | right j => exact ⟨j.natAdd m, by simp [links]⟩

/-- The pairs of codewords, the first with the given zeros, that satisfy the equations of the given links. -/
def agreeing (Y Y' : Code N) (zeros linked : Fin N → Prop) (link : Fin N → Link N) : Submodule F (WordPair N) where
  carrier := {p | p.1 ∈ Y ∧ p.2 ∈ Y' ∧ ∀ t, (zeros t → p.1 t = 0) ∧ (linked t → equation t (link t) p = 0)}
  zero_mem' := by simp
  add_mem' h h' := ⟨add_mem h.1 h'.1, add_mem h.2.1 h'.2.1, fun t => by simp +contextual [h.2.2 t, h'.2.2 t]⟩
  smul_mem' c _ h := ⟨Y.smul_mem c h.1, Y'.smul_mem c h.2.1, fun t => by simp +contextual [h.2.2 t]⟩

def Holds (P : Submodule F (WordPair N)) (i : Fin N) (g : Link N) : Prop := ∀ p ∈ P, equation i g p = 0

variable {μ : Mask m} {Y : Code (m + ℓ)}

theorem mem_image_self {c} (h : c ∈ Y) : μ.applyFirst c ∈ image μ.applyFirst Y := Submodule.subset_span ⟨c, h, rfl⟩

/-- A pair that agrees with the mask on coordinates that determine a codeword is a true pair. -/
theorem true_of_determined {known : Fin (m + ℓ) → Prop} (determined : ∀ c ∈ Y, (∀ t, known t → c t = 0) → c = 0)
    {p : WordPair (m + ℓ)} (first : p.1 ∈ Y) (second : p.2 ∈ image μ.applyFirst Y)
    (agree : ∀ t, known t → equation t (links μ ℓ t) p = 0) : p.2 = μ.applyFirst p.1 := by
  obtain ⟨d, hd, eq⟩ := (mem_image (μ.isLinear_applyFirst ℓ)).1 second
  refine eq.symm.trans (congrArg _ (sub_eq_zero.1 (determined _ (Y.sub_mem hd first) fun t ht => sub_eq_zero.2 ?_)))
  have same := applyFirst_links μ d t
  rw [eq, equation_eq_zero.1 (agree t ht)] at same
  split_ifs at same
  exacts [neg_injective same.symm, same.symm]

/-- If some true pair tells the coordinate `i` from each other one, then only its true link holds. -/
theorem Holds.eq_links {P : Submodule F (WordPair (m + ℓ))} {i g} (h : Holds P i g)
    (free : ∀ j, ∃ c, (c, μ.applyFirst c) ∈ P ∧ c i = 1 ∧ (j ≠ i → c j = 0)) : g = links μ ℓ i := by
  obtain ⟨j, hj⟩ := links_surjective μ g.1
  obtain ⟨c, mem, one, zero⟩ := free j
  have same := equation_eq_zero.1 (equation_links μ c j)
  rw [hj, equation_eq_zero.1 (h _ mem)] at same
  have ne : (-1 : F) ≠ 1 := by decide
  obtain rfl : j = i := by_contra fun other => by by_cases sign : g.2 <;> simp [one, zero other, sign] at same
  exact Prod.ext hj.symm
    (by by_cases a : g.2 <;> by_cases b : (links μ ℓ j).2 <;> simp [one, a, b, ne, ne.symm] at same ⊢)

/-- A function that finds, for each coordinate, a link that holds if there is one. -/
def IsMatcher (f : Submodule F (WordPair N) → Fin N → Link N) : Prop := ∀ P i g, Holds P i g → Holds P i (f P i)

theorem IsMatcher.eq_links {f} (hf : IsMatcher f) {P : Submodule F (WordPair (m + ℓ))} {i}
    (onlyTrue : ∀ p ∈ P, p.2 = μ.applyFirst p.1)
      (free : ∀ j, ∃ c, (c, μ.applyFirst c) ∈ P ∧ c i = 1 ∧ (j ≠ i → c j = 0)) :
    f P i = links μ ℓ i :=
  (hf P i (links μ ℓ i) fun p hp => by rw [← Prod.mk.eta (p := p), onlyTrue p hp, equation_links]).eq_links free

/-- The links of coordinates that determine a codeword give all the others. -/
theorem IsMatcher.complete {f} (hf : IsMatcher f) {known : Fin (m + ℓ) → Prop} {link}
    (right : ∀ t, known t → link t = links μ ℓ t) (determined : ∀ c ∈ Y, (∀ t, known t → c t = 0) → c = 0)
    (free : ∀ i j, ∃ c ∈ Y, c i = 1 ∧ (j ≠ i → c j = 0)) :
    f (agreeing Y (image μ.applyFirst Y) (fun _ => False) known link) = links μ ℓ :=
  funext fun i => hf.eq_links
    (fun _ ⟨first, second, agree⟩ => true_of_determined determined first second fun t ht => right t ht ▸ (agree t).2 ht)
    fun j => (free i j).imp fun c h =>
      ⟨⟨h.1, mem_image_self h.1, fun t => ⟨nofun, fun ht => (right t ht).symm ▸ equation_links μ c t⟩⟩, h.2⟩

/-! ## Random codes have no codewords with small support -/

theorem exists_supported (S : Finset (Fin N)) : ∃ U : Code N, finrank F U ≤ #S ∧ ∀ v, (∀ t ∉ S, v t = 0) → v ∈ U :=
  ⟨Pi.spanSubset F S, (Pi.dim_spanSubset.trans (Set.ncard_coe_finset S)).le, fun _ => Pi.mem_spanSubset_iff.2⟩

theorem pr_supported {k s : ℕ} (room : 2 * k ≤ N) (long : 4 ≤ N) (S : Finset (Fin N)) :
    (k + #S + s ≤ N → ((randomCode N k).pr fun Y => ∃ v ∈ Y, (∀ t ∉ S, v t = 0) ∧ v ≠ 0) ≤ 1.1 / 37 ^ s) ∧
      (#S + s ≤ k → ((randomCode N k).pr fun Y => ∃ v ∈ Y.dual, (∀ t ∉ S, v t = 0) ∧ v ≠ 0) ≤ 1.1 / 37 ^ s) := by
  have ratio {a b : ℕ} (h : a + s ≤ b) : (1.1 * 37 ^ a / 37 ^ b : ℝ) ≤ 1.1 / 37 ^ s := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) (by norm_num)
  obtain ⟨U, dim, mem⟩ := exists_supported S
  exact ⟨fun h => (Law.pr_mono _ fun _ ⟨v, hv, zero, ne⟩ => ⟨v, hv, mem v zero, ne⟩).trans
      ((pr_randomCode_meets room long U).trans (ratio (by omega))),
    fun h => (Law.pr_mono _ fun _ ⟨v, hv, zero, ne⟩ => ⟨v, hv, mem v zero, ne⟩).trans
      ((pr_dual_meets room long U).trans (ratio (by omega)))⟩

/-- If no word of the dual is supported on `S`, then the entries of a codeword on `S` can be anything. -/
theorem free_of_dual {Y : Code N} {S : Finset (Fin N)} (h : ∀ v ∈ Y.dual, (∀ t ∉ S, v t = 0) → v = 0) (y : Fin N → F) :
    ∃ c ∈ Y, ∀ t ∈ S, c t = y t := by
  have : y ∈ Y ⊔ LinearCode.vanishingOn ⊤ S := by_contra fun no => by
    obtain ⟨v, hv, one⟩ := Submodule.exists_mem_ortho_form_eq_one no
    rw [Submodule.ortho_sup] at hv
    rw [h v hv.1 fun t ht => by
      simpa [form_pi] using hv.2 (Pi.single t 1) ⟨trivial, fun i hi =>
        Pi.single_eq_of_ne (ne_of_mem_of_not_mem hi ht) _⟩] at one
    simp at one
  obtain ⟨c, hc, z, hz, rfl⟩ := Submodule.mem_sup.1 this
  exact ⟨c, hc, fun t ht => by simp [hz.2 t ht]⟩

/-! ## Costs -/

theorem straight_agreeing {α : Type} [Bits α] {t : ℕ} (hN : N ≤ 20000) {Y Y' : α → Code N}
    {zeros linked : α → Fin N → Prop} {link : α → Fin N → Link N}
    (h : Straight (fun x => ((Y x, Y' x), zeros x, linked x, link x)) t) :
    Straight (fun x => agreeing (Y x) (Y' x) (zeros x) (linked x) (link x)) (t + 2 ^ 55) := h.stage fun _ input => by
  classical
  have short := len_fin_le (show N ≤ 2 ^ 15 by omega)
  let row (i : Fin N) (q : Prop × Prop × Link N) : WordPair N →ₗ[F] F × F :=
    .prod (if q.1 then .proj i ∘ₗ .fst F _ _ else 0) (if q.2.1 then equation i q.2.2 else 0)
  let part (f : F × F →ₗ[F] F) (x) := LinearMap.pi fun i => f ∘ₗ row i (zeros x i, linked x i, link x i)
  have rows := Straight.vector fun i : Fin N => have : Nonempty (Fin N) := ⟨i⟩
    ((input.then_free fun x => (x.2.1 i, x.2.2.1 i, x.2.2.2 i)).small (row i) (by add_up using [short])).rows
  have system : Straight (fun x => (part (.fst F F F) x).prod (part (.snd F F F) x)) _ :=
    .linearMap (rows.then_free fun M u => (fun i => (M i u).1, fun i => (M i u).2))
  have pairs := (input.then_free (·.1.1)).prodSubspace (input.then_free (·.1.2))
  refine ((pairs.solve system (.const .id)).congr fun x => Submodule.ext fun p => ?_).mono ?_
  · rw [Submodule.map_id]
    simp [agreeing, part, row, funext_iff, forall_and, and_assoc, DFunLike.ite_apply]
  · add_up using [short, hN]

theorem straight_holds (hN : N ≤ 20000) (i : Fin N) : Straight (Holds · i) (2 ^ 36) := by
  classical
  refine (Straight.pi fun g : Link N => ((((Straight.free fun P : Submodule F (WordPair N) => P).generators.then_free
    fun p u => ((p u).1 i, (p u).2 g.1)).map fun c => c.2 = if g.2 then -c.1 else c.1).all.congr fun P => ?_)).mono
    (by add_up [Fintype.card_prop] using [hN])
  simp only [← equation_eq_zero]
  exact propext ⟨fun h p hp => by rw [← sum_generators hp]; simp [h], fun h u => h _ (generators_mem P u)⟩

theorem straight_lookup (hN : N ≤ 20000) [NeZero N] : Straight (fun p : (Link N → Prop) × Link N => p.1 p.2) (2 ^ 17) :=
  have short := len_fin_le (show N ≤ 2 ^ 15 by omega)
  (((Straight.gather (α := Link N) (by add_up using [short])).comp
    (.free fun p : (Link N → Prop) × Link N => (p.1, fun _ : Fin 1 => p.2))).then_free (· 0)).mono
      (by add_up using [short])

/-- For each coordinate, find a link that holds. -/
theorem exists_matcher (hN : N ≤ 20000) [NeZero N] : ∃ f : Submodule F (WordPair N) → Fin N → Link N,
    Straight f (2 ^ 51) ∧ IsMatcher f := by
  obtain ⟨f, cost, spec⟩ := exists_search (v := fun (_ : Link N → Prop) (g : Link N) => g)
    (fun p g => p g) Straight.const
    (straight_lookup hN)
  exact ⟨_, (Straight.vector fun i => cost.comp (straight_holds hN i)).mono
    (by add_up [Fintype.card_prop] using [len_fin_le (show N ≤ 2 ^ 15 by omega), hN]), fun P i => (spec _).2⟩

end EKEM.Finish
