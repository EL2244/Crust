import Model.QL.Defs
import Games.Rational.Lattice
import Games.Rational.Solvers
/-! The terms `advMLWEq` and `succSTMq` of the machine part of note 000001, for the programs of its solvers in the model of note 000005. -/
open Sylvanite Games.Rational Games.Lattice Classical
namespace Games.N000001
open E2E (xaLaw envLaw)
open E2E.QM (advMLWEq succSTMq)
variable {G : E2E.QM.HReg}

theorem univ_ne : univ Y ≠ [] := List.ne_nil_of_mem (mem_univ fun _ => 0)
theorem entry_univ : entry (univ Y) univ_ne = PMF.uniformOfFintype Y := entry_eq _ _ nodup_univ mem_univ

theorem env_mass : envLaw.mass = 1 := by
  have bind {α β : Type} {d : Rational.Dist α} {k : α → Rational.Dist β} (h : d.mass = 1) (hk : ∀ a, (k a).mass = 1) : (d.bind k).mass = 1 :=
    (E_bind ..).trans ((E_congr _ hk).trans h)
  have sb : (unifT Sb).mass = 1 := by unfold E2E.unifT; exact mass_unif (List.ne_nil_of_mem (mem_univ fun _ _ => 0))
  have xa : xaLaw.mass = 1 := by unfold xaLaw; exact prodF_mass _ (fun _ => mat_mass) _
  unfold envLaw; exact bind xa fun _ => map_mass sb _

theorem drawn_alone {E : Type} {d : Rational.Dist E} (h : d.mass = 1) (e₀ : E) (T : E → Mat → List Fq → Note.QP G Bytes Y Bool) (A t) :
    law false (d.bind fun e => (Note.den id (T e A t)).out sysH) true =
      ((law e₀ d).bind fun e => rom (Sylvanite.unif fun _ => Y) (meaning false (T e A t))) true := by
  have one (e) := den_alone _ univ_ne (T e A t)
  rw [entry_univ] at one
  refine (law_true _).trans (Eq.trans ?_ (bind_true e₀ h (fun _ => E_nonneg _ fun _ => ind_nonneg _) fun e => (one e).symm).symm)
  simp only [chance, out, sysH, Rational.Pr, E_map, E_bind, E_pure, id]

theorem mlwe_of (D : Mat → List Fq → Rational.Dist Bool) (D' : Mat × (ℕ → Rq) → PMF Bool) (e : ∀ x, law false (D x.1 (flat x.2)) true = D' x true)
    (A₀ s₀ t₀) : (advMLWE D : ℝ) =
      (lweReal (law A₀ matLaw) (law s₀ (small l)) (law t₀ ((small k).map polysQ)) (fun s A => matVec A (polysQ s)) D' true).toReal -
        (lweIdeal (law A₀ matLaw) (law t₀ wide) D' true).toReal := by
  rw [mlwe_eq _ A₀ s₀ t₀]
  simp only [lweReal, lweIdeal, PMF.bind_apply _ _ true, ← e]

/-- The bit of a distinguisher that draws the tables of ExpandA and SampleInBall. -/
noncomputable def verdict (D : Env → Mat → List Fq → Note.QP G Bytes Y Bool) (E₀ : Env) (x : Mat × (ℕ → Rq)) : PMF Bool :=
  (law E₀ envLaw).bind fun E => rom (Sylvanite.unif fun _ => Y) (meaning false (D E x.1 (flat x.2)))

noncomputable def drawn (D : Env → Mat → List Fq → Note.QP G Bytes Y Bool) (A : Mat) (t : List Fq) : Rational.Dist Bool :=
  envLaw.bind fun E => (Note.den id (D E A t)).out sysH

/-- MLWE. -/
theorem mlweq_eq (D : Env → Mat → List Fq → Note.QP G Bytes Y Bool) (E₀ A₀ s₀ t₀) : (advMLWEq D : ℝ) =
    (lweReal (law A₀ matLaw) (law s₀ (small l)) (law t₀ ((small k).map polysQ)) (fun s A => matVec A (polysQ s)) (verdict D E₀) true).toReal -
      (lweIdeal (law A₀ matLaw) (law t₀ wide) (verdict D E₀) true).toReal := by
  rw [show advMLWEq D = advMLWE (drawn D) from congrArg advMLWE (funext₂ fun _ _ => rfl)]
  refine mlwe_of _ _ (fun x => ?_) A₀ s₀ t₀
  rw [verdict, drawn, drawn_alone env_mass]

/-- SelfTargetMSIS. The solver draws the table of ExpandA. -/
theorem stmq_le (B : Env → Mat → List Fq → Note.QP G Bytes Y Sol) (x₀ a₀ s₀) : ENNReal.ofReal (succSTMq B : ℚ) ≤
    selfTarget' (law a₀ ((unifT Sb).bind fun sb => matLaw.bind fun A => flatT.map ((sb, A), ·))) (PMF.uniformOfFintype Y)
      (fun a t h y (x : Sol) => decide (h = x.μ ++ Sig.Encode.w1Encode x.w1) && decide (x.Ok a.2 t ((⟨fun _ => a.2, a.1⟩ : Env).chal y)))
      (fun a => .sample (law x₀ xaLaw) fun xa => (meaning s₀ (B ⟨xa, a.1.1⟩ a.1.2 a.2)).bind
        fun x => .pure (x.μ ++ Sig.Encode.w1Encode x.w1, x)) true := by
  rw [← entry_univ]
  refine le_of_eq_of_le (congrArg (fun r : ℚ => ENNReal.ofReal r) ?_) (target_drawn _ _ a₀ x₀ s₀ _ xaLaw _
    (fun (a : (Sb × Mat) × _) xa => B ⟨xa, a.1.1⟩ a.1.2 a.2) fun _ x => (x.μ ++ Sig.Encode.w1Encode x.w1, x))
  simp only [succSTMq, succSTM, target, chance, sysH, askH, out, Rational.Pr, E_bind, E_map, E_pure, E_run_bind, E_run_map, run, id,
    decide_true, Bool.true_and]

end Games.N000001
