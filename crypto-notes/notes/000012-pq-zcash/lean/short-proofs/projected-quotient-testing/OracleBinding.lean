import Statements
/-! Binding for the non-interactive commitment: the table that the list of queries holds under the root,
the sample and the answer fix one array. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr Proto IsGenerator LastRound Query Prog Accepts descent)

variable {B F W Ω Qs : Type} [Field B] [Fintype B] [Field F] [Algebra B F] [Fintype F] [Fintype W] [Fintype Ω]
  [Fintype Qs] {Dom : Finset B}
  {R : Ω → Type} [∀ o, AddCommGroup (R o)] [∀ o, Module B (R o)] [∀ o, Module B[X] (R o)]
  [∀ o, IsScalarTower B B[X] (R o)] [∀ o, Finite (R o)] {ψ : ∀ o, W → R o}
  {d s As r r₀ μ H : ℕ} [NeZero μ] {Zs : Finset F} {ε₁ εγ εq : ℝ≥0} {pts : Qs → Set Dom}

omit [Fintype B] [Fintype F] [NeZero μ] in
/-- An array that meets every claim of `f` meets no other claim. -/
lemma opens_back {f g : W × Fin μ → B[X]} (hf : ∀ j, (f j).degree < H)
    (h : ∀ st : Claim F W, Opens H st f → Opens H st g) {st : Claim F W} (hg : Opens H st g) : Opens H st f := by
  refine ⟨hf, (sum_congr rfl fun i _ => ?_).trans hg.2⟩
  have := (h (Pi.single i 1, st.2.1, aeval st.2.1 (∑ u : Fin μ, X ^ (u : ℕ) * (f (i, u)).comp (X ^ μ)))
    ⟨hf, by simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]⟩).2
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true] at this
  rw [this]

variable (H ψ) in
/-- The claim `st` is met by the array `g`, and it is true of `f` if the table `U` and the answer `v` are those of `f`. -/
def Bound (U : Dom → W → B) {o : Ω} (v : R o) (st : Claim F W) (g : W × Fin μ → B[X]) : Prop :=
  Opens H st g ∧ ∀ f : W × Fin μ → B[X], (∀ j, (f j).degree < H) → (U = fun p i => (rows μ f i).eval p.1) →
    v = ∑ i, rows μ f i • ψ o i → Opens H st f

omit [Fintype F] [Fintype Ω] [∀ o, Finite (R o)] in
/-- One array meets no two claims that differ only in the value. -/
theorem Bound.one_value {U U' : Dom → W → B} {o o' : Ω} {v : R o} {v' : R o'} {y : W → F} {χ z z' : F}
    {g : W × Fin μ → B[X]} (h : Bound ψ H U v (y, χ, z) g) (h' : Bound ψ H U' v' (y, χ, z') g) : z = z' :=
  h.1.2.symm.trans h'.1.2

/-- **Non-interactive binding.** A function `G` of the table, the sample and the answer alone, fixed before the
adversary, meets the claim of every opening that the list of queries holds and the verifier accepts. -/
theorem binding_noninteractive {Lab Ext Str : Type} [Fintype Lab] [Fintype Ext] [Inhabited B] [Nonempty Qs]
    (hk : d + 1 = μ * H) (hZ : ∀ ζ ∈ Zs, IsGenerator B ζ) (hF : 2 ≤ finrank B F) (hg : ∀ o, Gap B (R o) 2)
    (h1 : ∀ U : Dom → W → B, Names d Subtype.val U ψ s As r r₀ (finrank B F) ∅ ε₁ εγ)
    (hq : LastRound pts (As - 1) εq) (hZ0 : H - 1 + r₀ < #Zs) (hγ : εγ < 1) (hq1 : εq < 1) {ε : ℝ}
    (fmt : (clear (R := R) B d s (∅ : Finset W)
      (fun t : Σ t : (Claim F W × degreeLT F H) × Zs, OpenMod B μ t.2.1 => OpenMod B μ t.1.2.1)
      (fun _ _ => openRound B μ H Zs r₀) ε₁ εγ εq Qs).Format Str (Lab × Ext)) (hε : Proto.Ground ε _ fmt) :
    ∃ G : (Dom → W → B) → ∀ o, R o → W × Fin μ → B[X],
      ∀ (path : Dom → List Bool) (Inp : Type) [Fintype Inp] (tag : Inp → Query (W → B) Lab Str) (n : ℕ)
        (adv : Prog Inp (Lab × Ext)), adv.Bound n →
      Pr (fun O : Inp → Lab × Ext =>
        let log := adv.run tag O []
        ∃ root tr, Accepts log ⟨_, fmt⟩ path (fun tr => pts tr.q)
            (fun tr U => (state Subtype.val U ψ (openEnds B μ H Zs) tr.v tr.st tr.γ tr.g).accepts univ (pts tr.q))
            root tr ∧
          ¬ Bound ψ H (descent log path root) tr.v tr.st (G (descent log path root) tr.o tr.v)) ≤
        n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab) := by
  let P (U : Dom → W → B) (o : Ω) (v : R o) (g : W × Fin μ → B[X]) : Prop := ∀ st : Claim F W,
    ((opening d s ∅ Subtype.val U ψ (openEnds B μ H Zs) (openRound B μ H Zs r₀ st) εγ v st).bind
      (points As (readPart (monomials B μ) H) εq pts)).RBR
      fun out => out.accept → out.extracted = some g ∧ Opens H st g
  refine ⟨fun U o v => Classical.epsilon (P U o v), fun path Inp _ tag n adv hn => ?_⟩
  refine PolyMultLevels.oracle_knowledge (start := ⟨_, fmt⟩) (good := fun U tr =>
    Bound ψ H U tr.v tr.st (Classical.epsilon (P U tr.o tr.v))) ?_ hε ?_ ?_ hn
  · obtain ⟨⟨γ, h, -⟩, -⟩ := hε
    exact le_trans (by positivity) h
  · refine fun tr U U' e ha => ⟨ha.1, fun a hx => ?_⟩
    obtain ⟨c, c1, c2, c3⟩ := ha.2 a hx
    obtain rfl : c = a := Subtype.ext c3
    have c4 := (mem_filter.1 c2).2
    refine ⟨c, c1, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
    simpa only [Agrees, word, e c hx] using c4
  · intro U
    refine ⟨_, pcs_binding hk hZ (h1 U) hq, fun o ho m => (Proto.rbr_bind _ _).2 ?_⟩
    have h : P U o m.1 (Classical.epsilon (P U o m.1)) := Classical.epsilon_spec (not_not.1 ho m.1)
    have k := (h m.2).mono (good' := fun out => out.accept → Bound ψ H U m.1 m.2 (Classical.epsilon (P U o m.1)))
      fun out a b => ⟨(a b).2, fun f hf e e' => opens_back hf (fun st hs => by
        obtain ⟨out, a, b⟩ := runs_meet (fun _ =>
          ⟨(div_lt_one (by exact_mod_cast (show 0 < #Zs by omega))).2 (by exact_mod_cast hZ0),
            (card_pos.1 (show 0 < #Zs by omega)).to_subtype,
            fun _ _ => ⟨hγ, ⟨0⟩, fun _ _ => ⟨hq1, ‹_›, fun _ => trivial⟩⟩⟩) (h st)
          (by rw [e, e']; exact commit_once hk hZ hF hg o st hs)
        exact (a b).2) (a b).2⟩
    have := (Proto.rbr_bind (openRound B μ H Zs r₀ m.2) _).1 ((Proto.rbr_bind _ _).1 k)
    exact this
end ProjQuotientTest
