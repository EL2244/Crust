import Games.Rational.Lattice
import Games.Rational.Solvers
import Games.N000007.Terms
/-! The terms on the right of the quantum bounds of note 000007 (`qred_eq`), for the programs of its solvers in the model of note 000005. -/
open Sylvanite Games.Rational Games.Lattice Classical
namespace Games.N000007
variable {X : Type} {G : Skel.Q.Reg X Y}

theorem entry_univ (hu) : entry (univ Y) hu = PMF.uniformOfFintype Y := entry_eq _ hu nodup_univ mem_univ

/-- MLWE. -/
theorem mlwe_alone (D : Mat → List Fq → Skel.Q.QP G X Y Bool) (A₀ s₀ t₀) :
    let D' := fun x : Mat × (ℕ → Rq) => rom (Sylvanite.unif fun _ => Y) (meaning false (D x.1 (flat x.2)))
    (advMLWE fun M t => alone (D M t) : ℝ) =
      (lweReal (law A₀ matLaw) (law s₀ (small l)) (law t₀ ((small k).map polysQ)) (fun s A => matVec A (polysQ s)) D' true).toReal -
        (lweIdeal (law A₀ matLaw) (law t₀ wide) D' true).toReal := by
  intro D'
  have hu : univ Y ≠ [] := List.ne_nil_of_mem (mem_univ fun _ => 0)
  have e : ∀ x : Mat × (ℕ → Rq), law false (alone (D x.1 (flat x.2))) true = D' x true := fun x => by
    have := den_alone _ hu (D x.1 (flat x.2))
    rw [entry_univ] at this
    refine (law_true _).trans (Eq.trans ?_ this)
    simp only [chance, alone, Rational.Pr, E_map, id]
  rw [mlwe_eq _ A₀ s₀ t₀]
  simp only [lweReal, lweIdeal, PMF.bind_apply _ _ true, ← e]

/-- SelfTargetMSIS with the hash chain of ML-DSA. The solver answers the points outside H from a random oracle of its own. -/
theorem stm_beside (inH : X → Option Bytes) (B : Sb → Mat → List Fq → Skel.Q.QP G X Y Sol) (a₀ s₀) :
    ENNReal.ofReal (succSTM fun sb M t => beside inH (B sb M t) : ℚ) ≤
      selfTarget' (law a₀ ((unifT Sb).bind fun sb => matLaw.bind fun A => flatT.map ((sb, A), ·))) (PMF.uniformOfFintype Y)
      (fun a t h y (x : Sol) => decide (h = x.μ ++ Sig.Encode.w1Encode x.w1) && decide (x.Ok a.2 t ((⟨fun _ => a.2, a.1⟩ : Env).chal y)))
      (fun a => ((meaning s₀ (B a.1.1 a.1.2 a.2)).sim (spared (PMF.uniformOfFintype Y) inH) []).bind
        fun r => .pure (r.1.μ ++ Sig.Encode.w1Encode r.1.w1, r.1)) true := by
  rw [← entry_univ (List.ne_nil_of_mem (mem_univ fun _ => 0))]
  refine le_of_eq_of_le (congrArg (fun r : ℚ => ENNReal.ofReal r) ?_) (target_spare _ _ inH a₀ s₀ _ _ (fun a : (Sb × Mat) × _ => B a.1.1 a.1.2 a.2)
    fun _ x => (x.μ ++ Sig.Encode.w1Encode x.w1, x))
  simp only [succSTM, beside, target, chance, sysH, askH, out, Rational.Pr, E_bind, E_map, E_pure, E_run_bind, E_run_map, run, id,
    decide_true, Bool.true_and]

/-- MSIS, in the form of `msis_eq`. -/
theorem msis_alone (valid) (B : Mat → Skel.Q.QP G X Y (ℕ → ℤ)) (A₀ s₀) : ENNReal.ofReal (search matLaw valid fun M => alone (B M) : ℚ) ≤
    sis (law A₀ matLaw) valid (fun M => rom (Sylvanite.unif fun _ => Y) (meaning s₀ (B M))) true := by
  have := search_quantum _ (List.ne_nil_of_mem (mem_univ (α := Y) fun _ => 0)) A₀ s₀ matLaw valid B
  rwa [entry_univ] at this

end Games.N000007
