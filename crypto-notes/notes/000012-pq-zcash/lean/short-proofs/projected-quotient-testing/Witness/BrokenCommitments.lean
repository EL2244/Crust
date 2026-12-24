import Statements
import StaggeredTestRows
/-! Why binding is stated, four broken verifiers of the commitment, and the staggered commitment at set 1. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest.Witness
open PolyMultLevels (Pr Proto Outcome IsGenerator LastRound)

/-- A scheme with no table, no challenge and error 0 meets `Knowledge` and accepts every true claim; binding is what excludes it. -/
noncomputable def trivialScheme {St Wit : Type} (Rel : St → Wit → Prop) : Proto (Outcome St Wit) :=
  .send St fun st => .done ⟨st, ∃ w, Rel st w, if h : ∃ w, Rel st w then some h.choose else none⟩

theorem trivial_passes {St Wit : Type} (Rel : St → Wit → Prop) : (trivialScheme Rel).Knowledge Rel ∧
    (trivialScheme Rel).Total 0 ∧ ∀ st w, Rel st w → (trivialScheme Rel).Complete fun o => o.st = st ∧ o.accept :=
  ⟨fun _ h => ⟨h.choose, dif_pos h, h.choose_spec⟩, fun _ => le_rfl, fun st w h => ⟨st, rfl, w, h⟩⟩

variable {B F W Ω Qs : Type} [Field B] [Fintype B] [Field F] [Algebra B F] [Fintype F] [Fintype W] [Fintype Ω]
  [Fintype Qs] {Dom : Finset B}
  {R : Ω → Type} [∀ o, AddCommGroup (R o)] [∀ o, Module B (R o)] [∀ o, Module B[X] (R o)]
  [∀ o, IsScalarTower B B[X] (R o)] [∀ o, Finite (R o)] {ψ : ∀ o, W → R o}
  {d s As r r₀ μ H : ℕ} [NeZero μ] {Zs : Finset F} {εγ εq : ℝ≥0} {pts : Qs → Set Dom}

/-- From the zero table the extractor reads the zero array or nothing. -/
lemma zero_reads {Out : Type} {R' : Out → Type} [∀ o, AddCommGroup (R' o)] [∀ o, Module B (R' o)]
    [∀ o, Module B[X] (R' o)] [∀ o, IsScalarTower B B[X] (R' o)] [∀ o, Finite (R' o)] (hd : d ≤ As) (E : Ends W R')
    {o : Ω} (v : R o) (st : Claim F W) {o' : Out} (γ : (R o × R' o') × ((∅ : Finset W) → B) →ₗ[B] Fin s → B)
    (g : Fin s → degreeLT B d) :
    ∀ w ∈ (state (Subtype.val : Dom → B) 0 ψ E v st γ g).extract As (readPart (monomials B μ) H), w = 0 := by
  intro w hw
  unfold State.extract at hw
  split_ifs at hw with h
  swap
  · cases hw
  have sp := h.choose_spec
  generalize h.choose = φ at sp hw
  obtain ⟨a, S, -, s1, s2, f, f0, m⟩ := sp
  have P0 : φ.2 = 0 := funext fun i => by
    have m' := NS_le m
    have := eq_zero_of_degree_lt_of_eval_index_eq_zero S s1 (f := f * φ.2 i)
      (by have := m'.2.1 i; rwa [show d + (#S - d) = #S by omega] at this)
      (fun p hp => by
        have := (m'.2.2 p hp i).symm
        rw [Pi.zero_apply, Pi.zero_apply, mul_zero] at this
        exact this)
    exact (mul_eq_zero.1 this).resolve_left f0
  rw [readPart, dif_pos a.1] at hw
  rw [← Option.some.inj hw]
  funext j
  have c : (monomials B μ).cmp 0 = 0 := by
    have := (monomials B μ).cmp_asm 0
    rwa [show (monomials B μ).asm 0 = 0 by simp [PolyMultLevels.Split.asm]] at this
  simp [Ptil, P0, c]

/-- Any change of the checks, of the final claim or of the points under which the zero table can pass with the
claim `z = 1` loses `Knowledge`. -/
theorem broken_fails [Nonempty Ω] [Nonempty Qs] (E : Ends W
      fun t : Σ t : (Claim F W × degreeLT F H) × Zs, OpenMod B μ t.2.1 => OpenMod B μ t.1.2.1) {ε₁ : ℝ≥0}
    (hd : d ≤ As) (hZ0 : H - 1 + r₀ < #Zs) (h1 : ε₁ < 1) (hγ : εγ < 1) (hq1 : εq < 1) (y : W → F) (χ : F)
    (h : degreeLT F H) (v' : ∀ ζ : Zs, OpenMod B μ ζ.1) (ok : ∀ ζ, E.ok ⟨(((y, χ, 1), h), ζ), v' ζ⟩)
    (pass : (∀ ζ, E.v ⟨(((y, χ, 1), h), ζ), v' ζ⟩ = 0) ∨ ∀ q, pts q = ∅) :
    ¬ ((commit d s ∅ (fun _ : Dom → W → B => Subtype.val) id ψ E (fun _ _ => openRound B μ H Zs r₀) ε₁ εγ).bind
      (points As (readPart (monomials B μ) H) εq pts)).Knowledge (Opens H) := fun k => by
  obtain ⟨out, a, b, c, e⟩ := runs_meet (g' := fun out => out.accept ∧ out.st = (y, χ, 1) ∧ ∀ w ∈ out.extracted, w = 0)
    (fun _ => ⟨h1, ‹_›, fun _ _ _ =>
      ⟨(div_lt_one (by exact_mod_cast (show 0 < #Zs by omega))).2 (by exact_mod_cast hZ0),
      (card_pos.1 (show 0 < #Zs by omega)).to_subtype, fun _ _ => ⟨hγ, ⟨0⟩, fun _ _ => ⟨hq1, ‹_›, fun _ => trivial⟩⟩⟩⟩)
    k ⟨0, fun o => ⟨(0, (y, χ, 1)), h, fun ζ => ⟨v' ζ, fun γ => ⟨0, fun q => ⟨⟨ok ζ, fun p hp => by
      rcases pass with z | z
      · refine ⟨p, mem_univ _, mem_filter.2 ⟨mem_univ _, fun a => ?_⟩, rfl⟩
        have : word (Subtype.val : Dom → B) (id (0 : Dom → W → B)) ∅
            (fun i => (ψ o i, E.ψ ⟨(((y, χ, 1), h), ζ), v' ζ⟩ i)) (0, E.v ⟨(((y, χ, 1), h), ζ), v' ζ⟩) p = 0 :=
          Prod.ext (by simp [word, quo, defect_apply, z, Prod.mk_zero_zero]) (Subsingleton.elim _ _)
        rw [this]; simp
      · rw [z] at hp; cases hp⟩, rfl, zero_reads hd E _ _ γ 0⟩⟩⟩⟩⟩
  obtain ⟨w, w1, w2⟩ := a b
  rw [e w w1, c] at w2
  simpa using w2.2

section
variable [Nonempty Ω] [Nonempty Qs] {ε₁ : ℝ≥0} (hd : d ≤ As) (hZ0 : H - 1 + r₀ < #Zs) (h1 : ε₁ < 1) (hγ : εγ < 1)
  (hq1 : εq < 1) (hH : 0 < H)
include hd hZ0 h1 hγ hq1 hH
/-- Without `h(χ^μ) = z`; without `{v'}(χ) = h(ζ)`; without the final claim in the projection; without points. -/
theorem four_broken :
    let E := openEnds (W := W) B μ H Zs
    let K := fun E' (pts : Qs → Set Dom) => ((commit d s ∅ (fun _ : Dom → W → B => Subtype.val) id ψ E'
      (fun _ _ => openRound B μ H Zs r₀) ε₁ εγ).bind (points As (readPart (monomials B μ) H) εq pts)).Knowledge (Opens H)
    ¬ K { E with ok := fun t => (AdjoinRoot.modByMonicHom (monic_X_pow_sub_C t.1.2.1 (NeZero.ne μ))
        ((AEval.of B _ _).symm t.2)).eval t.1.1.1.2.1 = t.1.1.2.1.eval t.1.2.1 } pts ∧
    ¬ K { E with ok := fun t => t.1.1.2.1.eval (t.1.1.1.2.1 ^ μ) = t.1.1.1.2.2 } pts ∧
    ¬ K { E with ψ := fun _ _ => 0, v := fun _ => 0 } pts ∧ ¬ K E fun _ => ∅ := by
  have one : (1 : F[X]) ∈ degreeLT F H := mem_degreeLT.2 (by rw [degree_one]; exact_mod_cast hH)
  have ok : ∀ ζ : Zs, (openEnds (W := W) B μ H Zs).ok ⟨(((0, 0, 1), ⟨1, one⟩), ζ), AEval.of B _ _ 1⟩ := fun ζ => by
    refine ⟨by simp, ?_⟩
    rw [LinearEquiv.symm_apply_apply, ← (AdjoinRoot.mk _).map_one, AdjoinRoot.modByMonicHom_mk,
      (modByMonic_eq_self_iff (monic_X_pow_sub_C ζ.1 (NeZero.ne μ))).2 (by
        rw [degree_X_pow_sub_C (NeZero.pos μ), degree_one]; exact_mod_cast NeZero.pos μ)]
    simp
  exact ⟨broken_fails _ hd hZ0 h1 hγ hq1 0 0 0 (fun _ => 0) (fun _ => by simp) (.inl fun _ => rfl),
    broken_fails _ hd hZ0 h1 hγ hq1 0 0 ⟨1, one⟩ (fun _ => 0) (fun _ => by simp) (.inl fun _ => rfl),
    broken_fails _ hd hZ0 h1 hγ hq1 0 0 ⟨1, one⟩ _ ok (.inl fun _ => rfl),
    broken_fails _ hd hZ0 h1 hγ hq1 0 0 ⟨1, one⟩ _ ok (.inr fun _ => rfl)⟩
end

lemma open_dim (ζ : F) : finrank B (OpenMod B μ ζ) = finrank B F * μ := by
  have := (AdjoinRoot.powerBasis (X_pow_sub_C_ne_zero (NeZero.pos μ) ζ)).finite
  rw [← (AEval.of B (AdjoinRoot (X ^ μ - C ζ)) _).finrank_eq, ← finrank_mul_finrank B F,
    (AdjoinRoot.powerBasis (X_pow_sub_C_ne_zero (NeZero.pos μ) ζ)).finrank, AdjoinRoot.powerBasis_dim,
    natDegree_X_pow_sub_C]

/-- Theorem 6 with no open hypothesis: set 1 of the supplement with the commitment, `k = 450 = 15 · 30`, eight points. -/
theorem staggered_commitment {K : Type} [Field K] [Algebra B K] [Fintype K] (hB : Fintype.card B = 2 ^ 23)
    (hF : finrank B F = 5) (hK : finrank B K = 348) (hn : #Dom = 2 ^ 23) :
    ((commitStaggered 449 (fun _ : Dom → W → B => Subtype.val) id (univ : Finset K)
      (openEnds B 15 30 ({ζ : F | IsGenerator B ζ} : Finset F))
      (fun _ _ _ _ => openRound B 15 30 ({ζ : F | IsGenerator B ζ} : Finset F) 4)
      (2 ^ (-(1704 / 10 : ℝ))) (2 ^ (-(1166 / 10 : ℝ))) (2 ^ (-(1129 / 10 : ℝ)))).bind
      (points 708 (readPart (monomials B 15) 30) (1 / 2 ^ 108) fun x : Fin 8 → Dom => Set.range x)).Knowledge
      (Opens 30) := by
  refine (staggered_compiled (r := 219) (r₀ := 4) (c' := 5) (e' := 75) (fun U => ?_)
    (fun o' => hF ▸ open_gap (mem_filter.1 o'.1.2.2).2) (fun o' => by rw [open_dim, hF])
    (fun _ _ _ _ => open_sound rfl) fun T hT => ?_).1
  · have := row_staggered (K := K) (x := (Subtype.val : Dom → B)) (U := U)
      (staggered_rows_hold _ List.mem_cons_self) hB (by simp [hn]) hK
    simpa using this
  · refine (PolyMultLevels.lastRound_independent 8 _ T hT).trans ?_
    rw [hn]; norm_num
end ProjQuotientTest.Witness
