import ProjectedQuotients.ShortSampleInstances
import PolyMultipliers.CompilerFacts
/-! One honest table and answer, fixed before the statement, open every true claim, and binding fixes that table. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr Proto Outcome IsGenerator LastRound)

section
variable {B W ι Ω Out St Wit Qs : Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] [Fintype Qs] {Dom : Finset B}
  {R : Ω → Type} [∀ o, AddCommGroup (R o)] [∀ o, Module B (R o)] [∀ o, Module B[X] (R o)]
  [∀ o, IsScalarTower B B[X] (R o)] [∀ o, Finite (R o)]
  {R' : Out → Type} [∀ o, AddCommGroup (R' o)] [∀ o, Module B (R' o)] [∀ o, Module B[X] (R' o)]
  [∀ o, IsScalarTower B B[X] (R' o)] [∀ o, Finite (R' o)]
  {d s As : ℕ} {O : Finset W} {ψ : ∀ o, W → R o} {E : Ends W R'} {εγ εq : ℝ≥0} {Rd : Vec B W → Option Wit}
  {pts : Qs → Set Dom}

theorem opening_complete {x : ι → B} {o : Ω} (hg : Gap B (R o) 2) (hg' : ∀ o', Gap B (R' o') 2) {f : W → B[X]}
    (hf : ∀ i, (f i).degree < (d + 1 : ℕ)) (hO : ∀ i ∈ O, (f i).degree < d) (hx : ∀ q, ∀ b ∈ pts q, ∃ p, x p = b)
    (st : St) {π : Proto Out} (hπ : π.Complete fun o' => E.ok o' ∧ ∑ i, f i • E.ψ o' i = E.v o') :
    ((opening d s O x (fun p i => (f i).eval (x p)) ψ E π εγ (∑ i, f i • ψ o i) st).bind
      (points As Rd εq pts)).Complete fun out => out.accept := by
  refine (Proto.complete_bind _ _).2 ((Proto.complete_bind _ _).2 (hπ.mono fun o' h γ => ?_))
  obtain ⟨g, hg⟩ := honest_all (hg.prod (hg' o')) x hf hO (ψ := fun i => (ψ o i, E.ψ o' i))
    (v := (∑ i, f i • ψ o i, E.v o')) (by
      rw [defect_apply, one_smul, sub_eq_zero, ← h.2]
      ext <;> simp [Prod.fst_sum, Prod.snd_sum]) γ
  refine ⟨g, fun q => ⟨h.1, fun b hb => ?_⟩⟩
  obtain ⟨p, hp⟩ := hx q b hb
  exact ⟨p, mem_univ _, mem_filter.2 ⟨mem_univ _, hg p⟩, hp⟩
end

/-- Every challenge exists and every label is below 1. -/
def Small {Out : Type} : Proto Out → Prop
  | .done _ => True
  | .send _ next => ∀ m, Small (next m)
  | @Proto.coin _ ε Ch _ next => ε < 1 ∧ Nonempty Ch ∧ ∀ c, Small (next c)

/-- A run outside the bad sets and an accepted run can be the same run. -/
lemma runs_meet {Out : Type} {g g' : Out → Prop} {π : Proto Out} (h : Small π) (a : π.RBR g) (b : π.Complete g') :
    ∃ o, g o ∧ g' o := by
  induction π with
  | done o => exact ⟨o, a, b⟩
  | send _ _ ih => obtain ⟨m, b⟩ := b; exact ih m (h m) (a m) b
  | coin ε Ch _ ih =>
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨bad, a1, a2⟩ := a
    obtain ⟨c, hc⟩ : ∃ c, ¬ bad c := by
      by_contra k
      rw [PolyMultLevels.Pr_congr (F := fun _ => True) fun a => iff_true_intro (not_not.1 (not_exists.1 k a))] at a1
      simp [Pr] at a1
      exact absurd h1 (not_lt.2 a1)
    exact ih c (h3 c) (a2 c hc) (b c)

variable {B F W Ω Qs : Type} [Field B] [Fintype B] [Field F] [Algebra B F] [Fintype F] [Fintype W] [Fintype Ω]
  [Fintype Qs] {Dom : Finset B}
  {R : Ω → Type} [∀ o, AddCommGroup (R o)] [∀ o, Module B (R o)] [∀ o, Module B[X] (R o)]
  [∀ o, IsScalarTower B B[X] (R o)] [∀ o, Finite (R o)] {ψ : ∀ o, W → R o}
  {d s As r r₀ μ H : ℕ} [NeZero μ] {Zs : Finset F} {εγ εq : ℝ≥0} {pts : Qs → Set Dom}

/-- The rows of an array. -/
noncomputable def rows (μ : ℕ) [NeZero μ] (f : W × Fin μ → B[X]) (i : W) : B[X] := (monomials B μ).asm fun u => f (i, u)

/-- The opening of a claim after the honest table and answer of `f`. -/
noncomputable abbrev honestOpen (H : ℕ) (Zs : Finset F) (d s As r₀ : ℕ) (ψ : ∀ o, W → R o) (εγ εq : ℝ≥0)
    (pts : Qs → Set Dom) (f : W × Fin μ → B[X]) (o : Ω) (st : Claim F W) :=
  (opening d s ∅ Subtype.val (fun (p : Dom) i => (rows μ f i).eval p.1) ψ (openEnds B μ H Zs)
    (openRound B μ H Zs r₀ st) εγ (∑ i, rows μ f i • ψ o i) st).bind (points As (readPart (monomials B μ) H) εq pts)

/-- One table and one answer open every true claim. -/
theorem commit_once (hk : d + 1 = μ * H) (hZ : ∀ ζ ∈ Zs, IsGenerator B ζ) (hF : 2 ≤ finrank B F)
    (hg : ∀ o, Gap B (R o) 2) {f : W × Fin μ → B[X]} (o : Ω) (st : Claim F W) (hf : Opens H st f) :
    (honestOpen H Zs d s As r₀ ψ εγ εq pts f o st).Complete fun out => out.accept := by
  refine (Proto.complete_bind _ _).2 ((Proto.complete_bind _ _).2 ((open_complete hf).mono fun o' h γ => ?_))
  obtain ⟨g, hg⟩ := honest_all (d := d) (O := ∅) (f := rows μ f) ((hg o).prod ((open_gap (hZ _ o'.1.2.2)).mono hF))
    (Subtype.val : Dom → B) (fun i => hk ▸ (monomials B μ).asm_deg fun u => hf.1 _) (by simp)
    (ψ := fun i => (ψ o i, (openEnds B μ H Zs).ψ o' i))
    (v := (∑ i, rows μ f i • ψ o i, (openEnds B μ H Zs).v o')) (by
      rw [defect_apply, one_smul, sub_eq_zero, ← h.2]
      ext <;> simp [Prod.fst_sum, Prod.snd_sum, rows]) γ
  exact ⟨g, fun q => ⟨h.1, fun b _ => ⟨b, mem_univ _, mem_filter.2 ⟨mem_univ _, hg b⟩, rfl⟩⟩⟩

/-- After an honest commitment to `f`, off the bad samples, the one array that binding fixes meets every claim
that `f` meets. -/
theorem bound_is_committed (hk : d + 1 = μ * H) (hZ : ∀ ζ ∈ Zs, IsGenerator B ζ) (hF : 2 ≤ finrank B F)
    (hg : ∀ o, Gap B (R o) 2) {ε₁ : ℝ} {f : W × Fin μ → B[X]}
    (h1 : Names d Subtype.val (fun (p : Dom) i => (rows μ f i).eval p.1) ψ s As r r₀ (finrank B F) ∅ ε₁ εγ)
    (hq : LastRound pts (As - 1) εq) [Nonempty Qs] (hZ0 : H - 1 + r₀ < #Zs) (hγ : εγ < 1) (hq1 : εq < 1) :
    Pr (fun o => ¬ ∃ f', (∀ st, (honestOpen H Zs d s As r₀ ψ εγ εq pts f o st).RBR
      fun out => out.accept → out.extracted = some f' ∧ Opens H st f') ∧
      ∀ st : Claim F W, Opens H st f → Opens H st f') ≤ ε₁ := by
  refine (PolyMultLevels.Pr_mono fun o => mt fun ho => ?_).trans (pcs_binding hk hZ h1 hq)
  obtain ⟨f', h⟩ := ho (∑ i, rows μ f i • ψ o i)
  refine ⟨f', h, fun st hf => ?_⟩
  obtain ⟨out, a, b⟩ := runs_meet (π := honestOpen H Zs d s As r₀ ψ εγ εq pts f o st) (fun _ =>
    ⟨(div_lt_one (by exact_mod_cast (show 0 < #Zs by omega))).2 (by exact_mod_cast hZ0),
      (card_pos.1 (show 0 < #Zs by omega)).to_subtype, fun _ _ => ⟨hγ, ⟨0⟩, fun _ _ => ⟨hq1, ‹_›, fun _ => trivial⟩⟩⟩)
    (h st) (commit_once hk hZ hF hg o st hf)
  exact (a b).2

/-- Binding at the running example, and the bound array is the committed one. -/
theorem example_binding {K : Type} [Field K] [Algebra B K] [Fintype K] (hB : Fintype.card B = 2 ^ 32)
    (hF : finrank B F = 4) (hn : #Dom = 230685) (hK : finrank B K = 4) (𝒮 : Short B K (Fin 211) 73 211)
    (hc : 𝒮.Classes) (hu : 𝒮.Unpacked) (hs : ∀ l, #(𝒮.A l) = 58040098 * 2 ^ 96) (f : Fin 211 × Fin 18 → B[X]) :
    Pr (fun o => ¬ ∃ f', (∀ st, (honestOpen 23 ({ζ : F | IsGenerator B ζ} : Finset F) 413 1 729 3 𝒮.psi (1 / 2 ^ 125)
      (1 / 2 ^ 108) (fun x : Fin 13 → Dom => Set.range x) f o st).RBR
      fun out => out.accept → out.extracted = some f' ∧ Opens 23 st f') ∧
      ∀ st : Claim F (Fin 211), Opens 23 st f → Opens 23 st f') ≤ 1 / 2 ^ 128 := by
  have : Nonempty Dom := (card_pos.1 (by omega)).to_subtype
  have g := gen_card (B := B) (K := F)
  rw [hB, hF] at g
  refine bound_is_committed (r := 174) rfl (fun ζ h => (mem_filter.1 h).2) (by omega)
    (fun o => (𝒮.gap o).mono (by omega)) (hF ▸ (Row.unpacked (Row.sound_all group0_ok _ List.mem_cons_self) hB
      (by simp [hn]) ∅ hK 𝒮 rfl (by norm_num) hc hu
      (by simp only [hs, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, le_refl])
      (by simp only [hs, prod_const, card_univ, Fintype.card_fin, le_refl])).mono (by norm_num [dy]) (by norm_num [dy]))
    (fun T hT => (Row.independent (Row.sound_all group0_ok _ List.mem_cons_self) (t := 13) (hn ▸ rfl) T hT).trans
      (by norm_num [dy])) (show 23 - 1 + 3 < #{ξ : F | IsGenerator B ξ} by omega) (by norm_num) (by norm_num)

end ProjQuotientTest
