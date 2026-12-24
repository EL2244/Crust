import ProjectedQuotients.CompilerDefinitions
import ProjectedQuotients.ModuleBasics
import PolyMultipliers.RandomOracleKnowledge
import PolyMultipliers.PointBound
/-! The soundness statement. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr Proto Outcome LastRound Pr_mono)
variable {B W ι Ω Out St Wit Or Qs : Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] [Fintype Ω]
  [Fintype Qs] {Dom : Finset B}
  {R : Ω → Type} [∀ o, AddCommGroup (R o)] [∀ o, Module B (R o)] [∀ o, Module B[X] (R o)]
  [∀ o, IsScalarTower B B[X] (R o)] [∀ o, Finite (R o)]
  {R' : Out → Type} [∀ o, AddCommGroup (R' o)] [∀ o, Module B (R' o)] [∀ o, Module B[X] (R' o)]
  [∀ o, IsScalarTower B B[X] (R' o)] [∀ o, Finite (R' o)]

lemma frac_unique {φ φ' : Vec B W} (h : IsFrac φ) (h' : IsFrac φ') {f f' : B[X]} (hf : f ≠ 0)
    (e : f • φ = f' • φ') : φ = φ' := by
  refine PinProtocolCounts.red_eq (isFrac_iff.1 h) (isFrac_iff.1 h') (funext fun i => ?_)
  have e1 : f * φ.1 = f' * φ'.1 := congrArg Prod.fst e
  have e2 : f * φ.2 i = f' * φ'.2 i := congrFun (congrArg Prod.snd e) i
  exact (mul_eq_zero.1 (show f * (φ.2 i * φ'.1 - φ'.2 i * φ.1) = 0 by
    linear_combination φ'.1 * e2 - φ'.2 i * e1)).resolve_left hf

lemma State.many {p : State B W ι St} {As : ℕ} {εq : ℝ} {pts : Qs → Set Dom}
    (hq : LastRound pts (As - 1) εq) {𝒟' : Finset ι} (h : εq < Pr (fun q => p.accepts 𝒟' (pts q))) :
    p.ok ∧ ∃ S ⊆ 𝒟' ∩ p.agree, Tr p.x S ∧ #S = As := by
  have h0 : 0 ≤ εq := (PolyMultLevels.Pr_nonneg _).trans (hq ∅ (by simp))
  refine ⟨by_contra fun hn => ?_, ?_⟩
  · rw [PolyMultLevels.Pr_false fun q hq => hn hq.1] at h; linarith
  by_cases hc : As ≤ #((𝒟' ∩ p.agree).image p.x)
  · obtain ⟨T, h1, h2⟩ := exists_subset_card_eq hc
    obtain ⟨S, h3, h4, h5⟩ := exists_subset_injOn_image_eq_of_surjOn (f := p.x) (↑(𝒟' ∩ p.agree)) T
      (fun a ha => by simpa using h1 ha)
    exact ⟨S, by exact_mod_cast h3, h4, by rw [← card_image_of_injOn h4, h5, h2]⟩
  · exfalso
    have := hq {a : Dom | a.1 ∈ (𝒟' ∩ p.agree).image p.x} (by
      have : #{a : Dom | a.1 ∈ (𝒟' ∩ p.agree).image p.x} ≤ #((𝒟' ∩ p.agree).image p.x) :=
        card_le_card_of_injOn Subtype.val (fun a ha => by simpa using ha) Subtype.val_injective.injOn
      omega)
    refine absurd (h.trans_le ((Pr_mono fun q hq a ha => ?_).trans this)) (lt_irrefl _)
    obtain ⟨c, c1, c2, c3⟩ := hq.2 a ha
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
    exact mem_image.2 ⟨c, mem_inter.2 ⟨c1, c2⟩, c3⟩

/-- what holds off the bad sets, for the fraction named by `v` -/
def State.Named (p : State B W ι St) (As : ℕ) (φs : Option (Vec B W)) (Rd : Vec B W → Option Wit)
    (Rel : St → Wit → Prop) : Prop :=
  p.ok → ∀ S ⊆ p.agree, Tr p.x S → #S = As → ∃ φ ∈ φs, IsFrac φ ∧ (∃ w ∈ Rd φ, Rel p.st w) ∧ p.N S ≠ ⊥ ∧
    ∀ χ ∈ p.N S, ∃ f : B[X], χ = f • φ

variable {d s As r r₀ c' : ℕ} {O : Finset W} {ψ : ∀ o, W → R o}
  {E : Ends W R'} {π : ∀ o, R o → St → Proto Out} {ε₁ εγ : ℝ≥0} {Rd : Vec B W → Option Wit}
  {Rel : St → Wit → Prop} {pts : Qs → Set Dom}

lemma named {x : ι → B} {U : ι → W → B} {ε₁ : ℝ} (h1 : Names d x U ψ s As r r₀ c' O ε₁ εγ)
    (hgap : ∀ o', Gap B (R' o') c') (hπ : ∀ o v st, SoundFF d r₀ E Rd (Rel st) (π o v st)) :
    Pr (fun o => ¬ ∀ v : R o, ∃ φs, ∀ st, (opening d s O x U ψ E (π o v st) εγ v st).RBR
      fun p => p.st = st ∧ p.Named As φs Rd Rel) ≤ ε₁ := by
  refine (Pr_mono fun o => mt fun ho v => ?_).trans h1
  obtain ⟨φs, hc, hφ⟩ := ho v
  refine ⟨φs, fun st => ?_⟩
  rw [opening, Proto.rbr_bind]
  have key : (π o v st).RBR fun o' => ∀ φ ∈ φs, nrm d φ ≤ r₀ → E.ok o' →
      defect (E.ψ o') (E.v o') φ = 0 → ∃ w ∈ Rd φ, Rel st w := by
    by_cases h : ∃ φ ∈ φs, nrm d φ ≤ r₀ ∧ ¬ ∃ w ∈ Rd φ, Rel st w
    · obtain ⟨φ, h2, h3, h4⟩ := h
      refine (hπ o v st φ (hc φ h2).1 h3 h4).mono fun o' h5 φ' h6 _ h7 h8 => ?_
      obtain rfl : φ = φ' := Option.mem_unique h2 h6
      exact (h5.elim (fun h => h h7) fun h => h h8).elim
    · exact Proto.rbr_of_forall (fun o' φ h2 h3 _ _ => by_contra fun h4 => h ⟨φ, h2, h3, h4⟩) _
  refine key.mono fun o' ho' => ⟨_, hφ (R' o') (hgap o') (E.ψ o') (E.v o'), fun γ hγ g =>
    ⟨rfl, fun hok S h1 h2 h3 => ?_⟩⟩
  obtain ⟨φ, h4, h8, h9, h5, h6⟩ := not_not.1 hγ g S h2 h3 fun p hp => (mem_filter.1 (h1 hp)).2
  exact ⟨φ, h4, (hc φ h4).1, ho' φ h4 h8.1 hok h9, h5, h6⟩

lemma State.Named.yields {p : State B W ι St} {φs} (h : p.Named As φs Rd Rel) (hok : p.ok) {𝒟' φ}
    (hy : p.Yields As 𝒟' φ) : φ ∈ φs ∧ ∃ w ∈ Rd φ, Rel p.st w := by
  obtain ⟨h0, S, h1, h2, h3, f, hf, h7⟩ := hy
  obtain ⟨φ', h4, h8, h9, -, h6⟩ := h hok S (h1.trans inter_subset_right) h2 h3
  obtain ⟨f', e⟩ := h6 _ h7
  rw [frac_unique h0 h8 hf e]
  exact ⟨h4, h9⟩

lemma State.Named.columns {p : State B W ι St} {φs} (h : p.Named As φs Rd Rel) {εq : ℝ}
    (hq : LastRound pts (As - 1) εq) : p.Columns As Rd Rel εq pts := fun 𝒟' hp => by
  obtain ⟨hok, hS⟩ := State.many hq hp
  refine ⟨hS, fun S h1 h2 h3 => ?_, fun φ hy => (h.yields hok hy).2⟩
  obtain ⟨φ, -, h4, -, h5, h6⟩ := h hok S (h1.trans inter_subset_right) h2 h3
  exact ⟨h5, fun χ hχ _ => (h6 χ hχ).imp fun f e => ⟨φ, h4, e⟩⟩

lemma State.Named.last {p : State B W ι St} {φs} (h : p.Named As φs Rd Rel) {εq : ℝ≥0}
    (hq : LastRound pts (As - 1) εq) : (points As Rd εq pts p).RBR fun out => out.st = p.st ∧ (out.accept →
      out.extracted = φs.bind Rd ∧ ∃ w ∈ out.extracted, Rel p.st w) := by
  by_cases hp : (εq : ℝ) < Pr (fun q => p.accepts univ (pts q))
  · obtain ⟨hok, S, s1, s2, s3⟩ := State.many hq hp
    obtain ⟨φ, -, h4, -, h5, h6⟩ := h hok S (s1.trans inter_subset_right) s2 s3
    obtain ⟨χ, h7, h8⟩ := (Submodule.ne_bot_iff _).1 h5
    obtain ⟨f, rfl⟩ := h6 χ h7
    have hy : ∃ φ, p.Yields As univ φ := ⟨φ, h4, S, s1, s2, s3, f, by rintro rfl; simp at h8, h7⟩
    obtain ⟨a, b⟩ := h.yields hok hy.choose_spec
    refine Proto.rbr_coin_of_forall fun q => ⟨rfl, fun _ => ?_⟩
    simp only [State.extract, dif_pos hy]
    exact ⟨by rw [Option.mem_def.1 a]; rfl, b⟩
  · exact ⟨_, not_lt.1 hp, fun q hq' => ⟨rfl, fun h' => (hq' h').elim⟩⟩

theorem compiled_fixed {x : ι → B} {U : ι → W → B} {ε₁ : ℝ} {εq : ℝ≥0}
    (h1 : Names d x U ψ s As r r₀ c' O ε₁ εγ) (hgap : ∀ o', Gap B (R' o') c')
    (hπ : ∀ o v st, SoundFF d r₀ E Rd (Rel st) (π o v st)) (hq : LastRound pts (As - 1) εq) :
    Pr (fun o => ¬ ∀ v : R o, ∃ w₀ : Option Wit, ∀ st,
      ((opening d s O x U ψ E (π o v st) εγ v st).bind (points As Rd εq pts)).RBR
        fun out => out.accept → out.extracted = w₀ ∧ ∃ w ∈ w₀, Rel st w) ≤ ε₁ := by
  refine (Pr_mono fun o => mt fun ho v => ?_).trans (named h1 hgap hπ)
  obtain ⟨φs, h⟩ := ho v
  refine ⟨φs.bind Rd, fun st => (Proto.rbr_bind _ _).2 ((h st).mono fun p hp => (hp.2.last hq).mono
    fun out h2 h3 => ⟨(h2.2 h3).1, ?_⟩)⟩
  exact (h2.2 h3).1 ▸ hp.1 ▸ (h2.2 h3).2

section
variable {x : Or → ι → B} {U : Or → ι → W → B} (h1 : ∀ a, Names d (x a) (U a) ψ s As r r₀ c' O ε₁ εγ)
  (hgap : ∀ o', Gap B (R' o') c') (hπ : ∀ o v st, SoundFF d r₀ E Rd (Rel st) (π o v st))
include h1 hgap hπ
lemma commit_named : (commit d s O x U ψ E π ε₁ εγ).RBR fun p => ∃ φs, p.Named As φs Rd Rel := fun a =>
  ⟨_, named (h1 a) hgap hπ, fun o ho m => by
    obtain ⟨φs, h⟩ := not_not.1 ho m.1
    exact (h m.2).mono fun p hp => ⟨φs, hp.2⟩⟩

theorem compiled_rbr {εq : ℝ} (hq : LastRound pts (As - 1) εq) :
    (commit d s O x U ψ E π ε₁ εγ).RBR fun p => p.Columns As Rd Rel εq pts :=
  (commit_named h1 hgap hπ).mono fun _ ⟨_, h⟩ => h.columns hq

theorem compiled_knowledge_form {εq : ℝ≥0} (hq : LastRound pts (As - 1) εq) :
    ((commit d s O x U ψ E π ε₁ εγ).bind (points As Rd εq pts)).Knowledge Rel :=
  (Proto.rbr_bind _ _).2 ((commit_named h1 hgap hπ).mono fun _ ⟨_, h⟩ => (h.last hq).mono
    fun _ h2 h3 => h2.1 ▸ (h2.2 h3).2)
end

open PolyMultLevels (Query Prog Accepts descent) in
theorem compiled_knowledge_oracle {Lab Ext Str Inp : Type} [Fintype Lab] [Fintype Ext] [Fintype Inp] [Inhabited B] {εq : ℝ≥0}
    (h : ((commit d s O (fun _ : Dom → W → B => Subtype.val) id ψ E π ε₁ εγ).bind
      (points As Rd εq pts)).Knowledge Rel) {ε : ℝ}
    (fmt : (clear B d s O R' π ε₁ εγ εq Qs).Format Str (Lab × Ext)) (hε : Proto.Ground ε _ fmt)
    (path : Dom → List Bool) (tag : Inp → Query (W → B) Lab Str) {n : ℕ} {adv : Prog Inp (Lab × Ext)}
    (hn : adv.Bound n) :
    Pr (fun H : Inp → Lab × Ext =>
      let log := adv.run tag H []
      ∃ root tr, Accepts log ⟨_, fmt⟩ path (fun tr => pts tr.q)
          (fun tr U => (state Subtype.val U ψ E tr.v tr.st tr.γ tr.g).accepts univ (pts tr.q)) root tr ∧
        ¬ ∃ w ∈ (state Subtype.val (descent log path root) ψ E tr.v tr.st tr.γ tr.g).extract As Rd,
          Rel tr.st w) ≤ n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab) := by
  refine PolyMultLevels.oracle_knowledge (start := ⟨_, fmt⟩) (good := fun U tr =>
    ∃ w ∈ (state Subtype.val U ψ E tr.v tr.st tr.γ tr.g).extract As Rd, Rel tr.st w) ?_ hε ?_ ?_ hn
  · obtain ⟨⟨γ, h, -⟩, -⟩ := hε
    exact le_trans (by positivity) h
  · refine fun tr U U' e ha => ⟨ha.1, fun a hx => ?_⟩
    obtain ⟨c, c1, c2, c3⟩ := ha.2 a hx
    obtain rfl : c = a := Subtype.ext c3
    have c4 := (mem_filter.1 c2).2
    refine ⟨c, c1, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
    simpa only [Agrees, word, e c hx] using c4
  · intro U
    obtain ⟨bad, b1, b2⟩ := h U
    refine ⟨bad, b1, fun o ho m => (Proto.rbr_bind _ _).2 ?_⟩
    have := (Proto.rbr_bind (π o m.1 m.2) _).1 ((Proto.rbr_bind _ _).1 (b2 o ho m))
    exact this

/-! ### completeness -/
section
variable {M : Type} [AddCommGroup M] [Module B M] [Module B[X] M] [IsScalarTower B B[X] M] [Finite M]
lemma quo_poly (hM : Gap B M 2) (l : M →ₗ[B] B) (m : M) : ∀ (n : ℕ) (f : B[X]), f.degree < (n + 1 : ℕ) →
    ∃ g : B[X], g.degree < n ∧ ∀ a, g.eval a = l (inv (C a - X) ((C (f.eval a) - f) • m))
  | 0, f, h => ⟨0, by simp, fun a => by
      rw [eq_C_of_natDegree_le_zero (PolyMultLevels.natDegree_le_pred h)]; simp⟩
  | n + 1, f, h => by
    obtain ⟨g, h1, h2⟩ := quo_poly hM l m n f.divX (by
      rw [degree_lt_iff_coeff_zero] at h ⊢
      exact fun k hk => by rw [coeff_divX]; exact h _ (by omega))
    refine ⟨X * g + C (l (f.divX • m)), PolyMultLevels.deg_add_lt (PolyMultLevels.deg_mul_lt natDegree_X_le h1 le_rfl)
      (degree_C_le.trans_lt (by exact_mod_cast n.succ_pos)), fun a => ?_⟩
    have e : C (f.eval a) - f = a • (C (f.divX.eval a) - f.divX) + (C a - X) * f.divX := by
      conv_lhs => rw [← f.divX_mul_X_add]
      simp only [eval_add, eval_mul, eval_X, eval_C, map_add, map_mul, smul_eq_C_mul]
      ring
    rw [e, add_smul, mul_smul, map_add, inv_smul (hM.lin' a), smul_assoc, (inv (C a - X)).map_smul_of_tower,
      map_add, l.map_smul, ← h2]
    simp

theorem honest_all (hM : Gap B M 2) (x : ι → B) {f : W → B[X]} (hf : ∀ i, (f i).degree < (d + 1 : ℕ))
    (hO : ∀ i ∈ O, (f i).degree < d) {ψ : W → M} {v : M} (hv : defect ψ v (1, f) = 0)
    (γ : M × (O → B) →ₗ[B] Fin s → B) :
    ∃ g, ∀ p, Agrees d x (fun p i => (f i).eval (x p)) O ψ v γ g p := by
  choose g h1 h2 using fun (a : Fin s) i =>
    quo_poly hM (LinearMap.proj a ∘ₗ γ ∘ₗ LinearMap.inl B M (O → B)) (ψ i) d (f i) (hf i)
  refine ⟨fun a => ⟨∑ i, g a i + ∑ i : O, γ (0, Pi.single i 1) a • f i, mem_degreeLT.2 (PolyMultLevels.deg_add_lt
    (PolyMultLevels.deg_sum_lt _ fun i _ => h1 a i) (PolyMultLevels.deg_sum_lt _ fun i _ => (degree_smul_le _ _).trans_lt (hO i i.2)))⟩,
    fun p a => ?_⟩
  have e : word x (fun p i => (f i).eval (x p)) O ψ v p =
      ∑ i, LinearMap.inl B M (O → B) (inv (C (x p) - X) ((C ((f i).eval (x p)) - f i) • ψ i)) +
        ∑ i : O, (f i).eval (x p) • (0, Pi.single i 1) := by
    rw [← map_sum, ← map_sum]
    rw [defect_apply, one_smul, sub_eq_zero] at hv
    ext
    · simp [word, quo, defect_apply, ← hv, sub_smul, Prod.fst_sum]
    · simp [word, Prod.snd_sum, Pi.single_apply]
  rw [e]
  simp only [eval_add, eval_finsetSum, h2, map_add, map_sum, map_smul, eval_smul, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl
end

theorem compiled_complete {x : Or → ι → B} {U : Or → ι → W → B} {εq : ℝ≥0} (hg : ∀ o, Gap B (R o) 2)
    (hg' : ∀ o', Gap B (R' o') 2) {a : Or} {f : W → B[X]} (hf : ∀ i, (f i).degree < (d + 1 : ℕ))
    (hO : ∀ i ∈ O, (f i).degree < d) (hU : U a = fun p i => (f i).eval (x a p))
    (hx : ∀ q, ∀ b ∈ pts q, ∃ p, x a p = b) {st : St}
    (hπ : ∀ o, (π o (∑ i, f i • ψ o i) st).Complete fun o' => E.ok o' ∧ ∑ i, f i • E.ψ o' i = E.v o') :
    ((commit d s O x U ψ E π ε₁ εγ).bind (points As Rd εq pts)).Complete fun o => o.st = st ∧ o.accept := by
  refine (Proto.complete_bind _ _).2 ⟨a, fun o => ⟨(∑ i, f i • ψ o i, st), (Proto.complete_bind _ _).2
    ((hπ o).mono fun o' h γ => ?_)⟩⟩
  obtain ⟨g, hg⟩ := honest_all ((hg o).prod (hg' o')) (x a) hf hO (ψ := fun i => (ψ o i, E.ψ o' i))
    (v := (∑ i, f i • ψ o i, E.v o')) (by
      rw [defect_apply, one_smul, sub_eq_zero, ← h.2]
      ext <;> simp [Prod.fst_sum, Prod.snd_sum]) γ
  refine ⟨g, fun q => ⟨rfl, h.1, fun b hb => ?_⟩⟩
  obtain ⟨p, hp⟩ := hx q b hb
  exact ⟨p, mem_univ _, mem_filter.2 ⟨mem_univ _, hU ▸ hg p⟩, hp⟩
end ProjQuotientTest
