import ProjectedQuotients.CertifiedRowConclusion
import ProjectedQuotients.ThicknessStatement
import ProjectedQuotients.PolynomialCommitmentReading
import Certificates.RowGroupZero
/-! Rows with short samples, the points, and the running example end to end. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr Proto IsGenerator LastRound stratified Points)
variable {B K W ι : Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]
  {x : ι → B} {U : ι → W → B}

namespace Row
section
variable {ρ : Row} (h : ρ.Holds) (hQ : Fintype.card B = ρ.Q) (hn : Fintype.card ι ≤ ρ.n) (O : Finset W)
  (hK : finrank B K = ρ.c) {ℓ w' : ℕ} (𝒮 : Short B K W ℓ w')
include hQ hK in
lemma cardK : (Fintype.card K : ℝ) = ρ.Q ^ ρ.c := by
  rw [Module.card_eq_pow_finrank (K := B) (V := K), hQ, hK, Nat.cast_pow]
include h hQ hn hK

theorem classes {tot prod : ℕ} (hl : ρ.law = .classes ℓ w' tot prod) (hc : 𝒮.Classes)
    (h1 : ∑ l, #(𝒮.A l) ≤ tot) (h2 : prod ≤ ∏ l, #(𝒮.A l)) :
    Names ρ.d x U 𝒮.psi ρ.s ρ.A ρ.r ρ.r₀ ρ.c' O (dy ρ.t₁) (dy ρ.tγ) := by
  have f := h.1
  have c2 := f.hc
  refine general h hQ hn O (hK ▸ 𝒮.gap) (fun db => ?_) (fun ν => ?_) ((hl ▸ h.2.1 :) _ h1 h2)
  · simpa only [cardK hQ hK, hK, ω] using 𝒮.col_classes hc db (omega_nonneg (f.h1.trans_le f.h3)) f.hω
  · simpa only [cardK hQ hK, hK, hQ, zero_pow (show ρ.c ≠ 0 by omega), add_zero] using
      sp_one (fun o => (𝒮.gap o).mono (by omega)) (𝒮.col_classes hc (ρ.j ν - 2) le_rfl zero_le_one) ν

theorem unpacked {tot prod : ℕ} (hl : ρ.law = .unpacked ℓ w' tot prod) (hw : 0 < w') (hc : 𝒮.Classes)
    (hu : 𝒮.Unpacked) (h1 : ∑ l, #(𝒮.A l) ≤ tot) (h2 : prod ≤ ∏ l, #(𝒮.A l)) :
    Names ρ.d x U 𝒮.psi ρ.s ρ.A ρ.r ρ.r₀ ρ.c' O (dy ρ.t₁) (dy ρ.tγ) := by
  have f := h.1
  refine general h hQ hn O (hK ▸ 𝒮.gap) (fun db => ?_) (fun ν => ?_) ((hl ▸ h.2.1 :) _ h1 h2)
  · simpa only [cardK hQ hK, hK, ω] using 𝒮.col_classes hc db (omega_nonneg (f.h1.trans_le f.h3)) f.hω
  · simpa only [cardK hQ hK, hK, hQ] using spFine_classes_unpacked 𝒮 (hK ▸ f.hc) hw hc hu ν

theorem one {a₀ a : ℕ} (hl : ρ.law = .one ℓ w' a₀) (hw : 0 < w') (ha : ∀ l, #(𝒮.A l) = a) (h1 : a₀ ≤ a) :
    Names ρ.d x U 𝒮.psi ρ.s ρ.A ρ.r ρ.r₀ ρ.c' O (dy ρ.t₁) (dy ρ.tγ) := by
  have f := h.1
  refine general h hQ hn O (hK ▸ 𝒮.gap) (fun db => ?_) (fun ν => ?_) ((hl ▸ h.2.1 :) _ h1)
  · simpa only [cardK hQ hK, hK, ω] using 𝒮.col_one ha db (omega_nonneg (f.h1.trans_le f.h3)) f.hω
  · simpa only [cardK hQ hK, hK, hQ] using spFine_one_packed 𝒮 (hK ▸ f.hc) hw ha ν
end

variable {ρ : Row} (h : ρ.Holds) {Dom : Finset B} {t : ℕ}
include h
theorem independent (hp : ρ.pts = .independent #Dom t) :
    LastRound (fun x : Fin t → Dom => Set.range x) (ρ.A - 1) (dy ρ.tq) := fun T hT => by
  refine le_trans ?_ (hp ▸ h.2.2.2 :)
  have e : Pr (fun x : Fin t → Dom => Set.range x ⊆ T) = ∏ _q : Fin t, Pr (fun x : Dom => x ∈ T) := by
    rw [← PolyMultLevels.Pr_pi]
    convert PolyMultLevels.Pr_congr (α := Fin t → Dom) fun x => ?_
    simp [Set.range_subset_iff]
  rw [e, prod_const, card_univ, Fintype.card_fin]
  refine pow_le_pow_left₀ (PolyMultLevels.Pr_nonneg _) ?_ _
  simpa using PolyMultLevels.Pr_le_of_card (E := fun x : Dom => x ∈ T) (n := ρ.A - 1)
    ((card_le_card fun x hx => by simpa using hx).trans hT)

theorem refused {X : Type} [Fintype X] (hp : ρ.pts = .independent (#Dom + Fintype.card X) t)
    (hA : ρ.A - 1 < #Dom) :
    LastRound (fun x : Fin t → Dom ⊕ X => {p | ∃ q, x q = .inl p ∨ (x q).isRight}) (ρ.A - 1) (dy ρ.tq) :=
  fun T hT => by
  refine le_trans ?_ (hp ▸ h.2.2.2 :)
  obtain ⟨p₀, hp₀⟩ : ∃ p, p ∉ T := by
    by_contra hc
    have : T = univ := eq_univ_iff_forall.2 fun p => by_contra fun hp => hc ⟨p, hp⟩
    rw [this, card_univ, Fintype.card_coe] at hT
    omega
  have e : Pr (fun x : Fin t → Dom ⊕ X => ∀ q, x q ∈ T.map .inl) =
      ∏ _q : Fin t, Pr (fun y : Dom ⊕ X => y ∈ T.map .inl) := by
    rw [← PolyMultLevels.Pr_pi]
    convert PolyMultLevels.Pr_congr (α := Fin t → Dom ⊕ X) fun x => Iff.rfl
  refine (PolyMultLevels.Pr_mono (F := fun x : Fin t → Dom ⊕ X => ∀ q, x q ∈ T.map .inl) fun x hx q => ?_).trans ?_
  · cases hq : x q with
    | inl p => exact mem_map.2 ⟨p, hx ⟨q, .inl hq⟩, rfl⟩
    | inr y => exact absurd (hx ⟨q, .inr (by simp [hq])⟩) hp₀
  rw [e, prod_const, card_univ, Fintype.card_fin]
  refine pow_le_pow_left₀ (PolyMultLevels.Pr_nonneg _) ?_ _
  simpa using PolyMultLevels.Pr_le_of_card (E := fun y : Dom ⊕ X => y ∈ T.map .inl) (n := ρ.A - 1)
    ((card_le_card (t := T.map .inl) fun y hy => by simpa using hy).trans ((card_map _).trans_le hT))

theorem distinct (hp : ρ.pts = .distinct #Dom t) :
    LastRound (fun x : powersetCard t (univ : Finset Dom) => (x.1 : Set Dom)) (ρ.A - 1) (dy ρ.tq) :=
  fun T hT => (PolyMultLevels.lastRound_distinct t _ T hT).trans (hp ▸ h.2.2.2 :)

theorem strata {l : List (ℕ × ℕ)} (hp : ρ.pts = .strata l) (str : Fin t → Finset Dom)
    (hd : Pairwise fun q q' => Disjoint (str q) (str q')) (ht : t = (l.map (·.2)).sum)
    (hs : ∏ q, #(str q) = (l.map fun p => p.1 ^ p.2).prod) :
    LastRound (stratified str) (ρ.A - 1) (dy ρ.tq) := fun T hT => by
  refine (PolyMultLevels.lastRound_strata str hd _ T hT).trans (le_trans (le_of_eq ?_) (hp ▸ h.2.2.2 :))
  rw [Points.q, ← ht, ← hs, Nat.cast_prod]
end Row

/-! ### the sample laws exist -/
lemma gen_of_deg {ξ : K} (h : (minpoly B ξ).natDegree = finrank B K) : IsGenerator B ξ :=
  IntermediateField.eq_of_le_of_finrank_eq le_top (by
    rw [IntermediateField.adjoin.finrank (.of_finite B ξ), IntermediateField.finrank_top', h])

theorem packing (w' : ℕ) : ∃ lam : Fin w' × Fin (finrank B K) → K,
    ∀ t, LinearIndependent B fun i : {i : Fin w' × Fin (finrank B K) // (i.1 : ℕ) = t} => lam i.1 :=
  ⟨fun i => finBasis B K i.2, fun t => (finBasis B K).linearIndependent.comp _ fun a b e =>
    Subtype.ext (Prod.ext (Fin.ext (a.2.trans b.2.symm)) e)⟩

variable {ℓ w' : ℕ} {a : W → ℕ} (ha : ∀ i, a i < w') {lam : W → K}
  (hl : ∀ t, LinearIndependent B fun i : {i // a i = t} => lam i.1)
include ha hl
theorem one_exists : ∃ 𝒮 : Short B K W ℓ w', 𝒮.a = a ∧ 𝒮.lam = lam ∧ ∃ m, (∀ l, #(𝒮.A l) = m) ∧
    Fintype.card B ^ finrank B K ≤ m + 2 * Fintype.card B ^ (finrank B K / 2) := by
  have : Module.Finite B K := .of_finite
  obtain ⟨ξ, hξ⟩ := Field.exists_primitive_element B K
  exact ⟨⟨fun _ => {ξ | IsGenerator B ξ}, fun _ _ h => (mem_filter.1 h).2,
    fun _ => ⟨ξ, mem_filter.2 ⟨mem_univ _, hξ⟩⟩, a, ha, lam, hl⟩, rfl, rfl, _, fun _ => rfl, gen_card⟩

theorem classes_exist [CharP B 2] {c : ℕ} (hK : finrank B K = 2 ^ c) (m : Fin ℓ → ℕ) (h0 : ∀ l, 0 < m l)
    (hm : ∑ l, m l < Fintype.card B) : ∃ 𝒮 : Short B K W ℓ w', 𝒮.a = a ∧ 𝒮.lam = lam ∧ 𝒮.Classes ∧
      ∀ l, #(𝒮.A l) = m l * (Fintype.card K / Fintype.card B) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Σ l, Fin (m l)) (β := {b : B // b ≠ 0})
    (by simp; omega)
  let Cs : Fin ℓ → Finset B := fun l => univ.image fun i : Fin (m l) => (e ⟨l, i⟩).1
  have nz : ∀ l ξ, ξ ∈ SampledLists.tcl K (Cs l) → Algebra.trace B K ξ ≠ 0 := fun l ξ h => by
    obtain ⟨i, -, hi⟩ := mem_image.1 (SampledLists.mem_tcl.1 h)
    exact hi ▸ (e ⟨l, i⟩).2
  refine ⟨⟨fun l => SampledLists.tcl K (Cs l), fun l ξ h => gen_of_deg (hK ▸ (SampledLists.full_of_trace hK (nz l ξ h)).1),
    fun l => card_pos.1 (SampledLists.tcl_pos ⟨_, mem_image_of_mem _ (mem_univ ⟨0, h0 l⟩)⟩), a, ha, lam, hl⟩, rfl, rfl,
    fun l l' hne ξ h ξ' h' eq => hne ?_, fun l => (SampledLists.tcl_card _).trans ?_⟩
  · obtain ⟨i, -, hi⟩ := mem_image.1 (SampledLists.mem_tcl.1 h)
    obtain ⟨i', -, hi'⟩ := mem_image.1 (SampledLists.mem_tcl.1 h')
    rw [(SampledLists.full_of_trace hK (nz l ξ h)).2, eq, ← (SampledLists.full_of_trace hK (nz l' ξ' h')).2, ← hi'] at hi
    exact congrArg Sigma.fst (e.injective (Subtype.ext hi))
  · rw [card_image_of_injective _ fun i i' h => by simpa using e.injective (Subtype.ext h)]
    simp
omit ha hl

/-! ### the polynomial commitment -/
section
variable {F Ω Qs : Type} [Field F] [Algebra B F] [Fintype F] [Fintype Ω] [Fintype Qs] {Dom : Finset B}
  {R : Ω → Type} [∀ o, AddCommGroup (R o)] [∀ o, Module B (R o)] [∀ o, Module B[X] (R o)]
  [∀ o, IsScalarTower B B[X] (R o)] [∀ o, Finite (R o)] {ψ : ∀ o, W → R o}
  {d s As r r₀ μ H : ℕ} [NeZero μ] {Zs : Finset F} {ε₁ εγ εq : ℝ≥0} {pts : Qs → Set Dom}

theorem pcs_sound (hk : d + 1 = μ * H) (hZ : ∀ ζ ∈ Zs, IsGenerator B ζ)
    (h1 : ∀ U : Dom → W → B, Names d Subtype.val U ψ s As r r₀ (finrank B F) ∅ ε₁ εγ)
    (hq : LastRound pts (As - 1) εq) : (pcs μ H Zs d s As r₀ ψ ε₁ εγ εq pts).Knowledge (Opens H) :=
  compiled_knowledge_form h1 (fun o' => open_gap (hZ _ o'.1.2.2)) (fun _ _ => open_sound hk) hq

theorem pcs_binding {O : Finset W} {ε₁ : ℝ} (hk : d + 1 = μ * H) (hZ : ∀ ζ ∈ Zs, IsGenerator B ζ)
    (h1 : Names d x U ψ s As r r₀ (finrank B F) O ε₁ εγ) (hq : LastRound pts (As - 1) εq) :
    Pr (fun o => ¬ ∀ v : R o, ∃ f : W × Fin μ → B[X], ∀ st : Claim F W,
      ((opening d s O x U ψ (openEnds B μ H Zs) (openRound B μ H Zs r₀ st) εγ v st).bind
        (points As (readPart (monomials B μ) H) εq pts)).RBR
        fun out => out.accept → out.extracted = some f ∧ Opens H st f) ≤ ε₁ := by
  refine (PolyMultLevels.Pr_mono fun o => mt fun ho v => ?_).trans (compiled_fixed (π := fun _ _ => openRound B μ H Zs r₀) h1
    (fun o' => open_gap (hZ _ o'.1.2.2)) (fun _ _ => open_sound hk) hq)
  obtain ⟨w₀, h⟩ := ho v
  refine ⟨w₀.getD 0, fun st => (h st).mono fun out h2 h3 => ?_⟩
  obtain ⟨h4, w, rfl, h5⟩ := h2 h3
  exact ⟨h4, h5⟩

theorem pcs_complete (hk : d + 1 = μ * H) (hZ : ∀ ζ ∈ Zs, IsGenerator B ζ) (hF : 2 ≤ finrank B F)
    (hg : ∀ o, Gap B (R o) 2) {st : Claim F W} {f : W × Fin μ → B[X]} (hf : Opens H st f) :
    (pcs μ H Zs d s As r₀ ψ ε₁ εγ εq pts).Complete fun o => o.st = st ∧ o.accept :=
  compiled_complete (f := fun i => (monomials B μ).asm fun u => f (i, u)) hg
    (fun o' => (open_gap (hZ _ o'.1.2.2)).mono hF) (fun i => hk ▸ (monomials B μ).asm_deg fun u => hf.1 _)
    (fun i hi => absurd hi (notMem_empty i)) rfl (fun q b _ => ⟨b, rfl⟩) fun _ => open_complete hf

theorem pcs_total : (pcs μ H Zs d s As r₀ ψ ε₁ εγ εq pts).Total (ε₁ + (H - 1 + r₀ : ℕ) / #Zs + εγ + εq) := by
  have : (0 : ℝ) ≤ (H - 1 + r₀ : ℕ) / #Zs := by positivity
  have e : ((((H - 1 + r₀ : ℕ) / #Zs : ℝ≥0)) : ℝ) = (H - 1 + r₀ : ℕ) / #Zs := by
    rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
  have := εγ.2; have := εq.2
  have a : (0 : ℝ) ≤ εγ := εγ.2
  have b : (0 : ℝ) ≤ εq := εq.2
  refine fun U => ⟨by linarith, fun o m h => ⟨by linarith, fun ζ v => ⟨by linarith, fun γ g =>
    ⟨by linarith, fun q => show (0 : ℝ) ≤ _ by linarith⟩⟩⟩⟩

lemma zeta_le (hB : Fintype.card B = 2 ^ 32) (hF : finrank B F = 4) :
    ((23 - 1 + 3 : ℕ) : ℝ) / #{ζ : F | IsGenerator B ζ} ≤ 1 / 2 ^ 123 := by
  have g := gen_card (B := B) (K := F)
  rw [hB, hF] at g
  have : (25 * 2 ^ 123 : ℝ) ≤ #{ζ : F | IsGenerator B ζ} := by exact_mod_cast (by omega)
  rw [div_le_div_iff₀ (lt_of_lt_of_le (by norm_num) this) (by positivity)]
  push_cast; linarith

variable (hB : Fintype.card B = 2 ^ 32) (hF : finrank B F = 4) (hn : #Dom = 230685)
include hB hF hn
lemma example_of {ψ : ∀ o, Fin 211 → R o} (hg : ∀ o, Gap B (R o) 2)
    (h1 : ∀ U : Dom → Fin 211 → B, Names 413 Subtype.val U ψ 1 729 174 3 4 ∅ (dy (1, 128)) (dy (1, 125))) :
    Example (F := F) (Dom := Dom) ψ := by
  have hZ : ∀ ζ ∈ ({ζ | IsGenerator B ζ} : Finset F), IsGenerator B ζ := fun ζ h => (mem_filter.1 h).2
  have k := pcs_sound (μ := 18) (H := 23) (ε₁ := 1 / 2 ^ 128) (εγ := 1 / 2 ^ 125) (εq := 1 / 2 ^ 108) rfl hZ
    (fun U => hF ▸ (h1 U).mono (by norm_num [dy]) (by norm_num [dy])) fun T hT =>
      (Row.independent (Row.sound_all group0_ok _ List.mem_cons_self) (t := 13) (hn ▸ rfl) T hT).trans (by norm_num [dy])
  refine ⟨k, zeta_le hB hF, fun P => (Proto.failure_le k pcs_total P).trans ?_,
    fun st f hf => pcs_complete rfl hZ (by omega) hg hf⟩
  have := zeta_le hB hF
  push_cast at this ⊢
  linarith [show (1 : ℝ) / 2 ^ 128 + 1 / 2 ^ 123 + 1 / 2 ^ 125 + 1 / 2 ^ 108 ≤ 1 / 2 ^ 107 by norm_num]

theorem example_short (hK : finrank B K = 4) (𝒮 : Short B K (Fin 211) 73 211) (hc : 𝒮.Classes) (hu : 𝒮.Unpacked)
    (hs : ∀ l, #(𝒮.A l) = 58040098 * 2 ^ 96) : Example (F := F) (Dom := Dom) 𝒮.psi :=
  example_of hB hF hn (fun o => (𝒮.gap o).mono (by omega)) fun U =>
    Row.unpacked (Row.sound_all group0_ok _ List.mem_cons_self) hB (by simp [hn]) ∅ hK 𝒮 rfl (by norm_num) hc hu
      (by simp only [hs, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, le_refl])
      (by simp only [hs, prod_const, card_univ, Fintype.card_fin, le_refl])

theorem example_long (hK : finrank B K = 354) : Example (F := F) (Dom := Dom)
    (R := fun o : ({ξ | IsGenerator B ξ} : Finset K) × K => AEval B K o.1.1)
    fun o (i : Fin 211) => AEval.of B K o.1.1 (o.2 ^ (i : ℕ)) := by
  refine example_of hB hF hn (fun o => (gap_field (mem_filter.1 o.1.2).2).mono (by omega)) fun U => ?_
  obtain ⟨f, h1, h2, -⟩ := Row.sound_all group0_ok _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have g := gen_card (B := B) (K := K)
  refine (long_sample (n := 230685) (r := 174) (s := 1) ∅ (by simp [hn]) f.hA f.hc' (by omega) (fun ξ h => (mem_filter.1 h).2) (by positivity)
    delta_pow f.h1 f.h2).mono ?_ (hB ▸ h2)
  rw [Module.card_eq_pow_finrank (K := B) (V := K), Nat.cast_pow]
  rw [hB, hK] at g ⊢
  exact le_trans (le_add_of_nonneg_right (by positivity)) (h1.2 _ g)
end

theorem example_exists : ∃ (B K : Type) (_ : Field B) (_ : Fintype B) (_ : Field K) (_ : Fintype K)
    (_ : Algebra B K) (Dom : Finset B) (𝒮 : Short B K (Fin 211) 73 211), Fintype.card B = 2 ^ 32 ∧
      finrank B K = 4 ∧ #Dom = 230685 ∧ Nonempty 𝒮.Coins ∧ 𝒮.Classes ∧ 𝒮.Unpacked ∧
      (∀ l, #(𝒮.A l) = 58040098 * 2 ^ 96) ∧ Example (F := K) (Dom := Dom) 𝒮.psi := by
  have := Fintype.ofFinite (GaloisField 2 32)
  have := Fintype.ofFinite (FiniteField.Extension (GaloisField 2 32) 2 4)
  have hB : Fintype.card (GaloisField 2 32) = 2 ^ 32 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 32 (by norm_num)]
  have hK := FiniteField.finrank_extension (GaloisField 2 32) 2 4
  obtain ⟨Dom, -, hn⟩ := exists_subset_card_eq (s := (univ : Finset (GaloisField 2 32))) (n := 230685)
    (by rw [card_univ, hB]; norm_num)
  obtain ⟨𝒮, h1, -, h2, h3⟩ := classes_exist (B := GaloisField 2 32) (K := FiniteField.Extension (GaloisField 2 32) 2 4)
    (ℓ := 73) (a := fun i : Fin 211 => i) (fun i => i.2) (lam := fun _ => 1) (fun t =>
      have : Subsingleton {i : Fin 211 // (i : ℕ) = t} := ⟨fun a b => Subtype.ext (Fin.ext (a.2.trans b.2.symm))⟩
      (linearIndependent_subsingleton_index_iff _).2 fun _ => one_ne_zero) (c := 2) hK (fun _ => 58040098)
    (fun _ => by norm_num) (by rw [hB]; simp)
  have hu : 𝒮.Unpacked := by rw [Short.Unpacked, h1]; exact Fin.val_injective
  have hs : ∀ l, #(𝒮.A l) = 58040098 * 2 ^ 96 := fun l => by
    rw [h3, Module.card_eq_pow_finrank (K := GaloisField 2 32), hK, hB]
    norm_num
  exact ⟨_, _, _, _, _, _, _, Dom, 𝒮, hB, hK, hn, ⟨fun l => (⟨_, (𝒮.ne l).choose_spec⟩, 0)⟩, h2, hu, hs,
    example_short hB hK hn hK 𝒮 h2 hu hs⟩
end ProjQuotientTest
