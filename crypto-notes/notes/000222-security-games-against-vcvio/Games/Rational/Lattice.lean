import LatticeNames
import Games.Rational.Problems
/-! MLWE and SelfTargetMSIS of note 000007 and of the machine part of note 000001, in the generic forms of `Games/Layer/Lattice.lean`. -/
open Sylvanite Games.Rational Classical
namespace Games.Lattice
local notation "Dist" => Games.Rational.Dist

theorem prodF_append {α : Type} (d : Dist α) (a : α) (u v : List ℕ) (G : (ℕ → α) → ℚ) :
    (prodF (fun _ => d) (fun _ => a) (u ++ v)).E G =
      (prodF (fun _ => d) (fun _ => a) u).E fun s => (prodF (fun _ => d) (fun _ => a) v).E fun e => G fun i => if i ∈ u then s i else e i := by
  induction u generalizing G with
  | nil => simp [prodF]
  | cons j u ih =>
    simp only [List.cons_append, prodF, E_bind, E_map, ih]
    refine E_congr _ fun x => E_congr _ fun s => E_congr _ fun e => congrArg G (funext fun i => ?_)
    by_cases h : i = j <;> simp [setAt, h]

theorem prodF_shift {α : Type} (d : Dist α) (a : α) (n : ℕ) (v : List ℕ) (G : (ℕ → α) → ℚ) :
    (prodF (fun _ => d) (fun _ => a) (v.map (n + ·))).E G =
      (prodF (fun _ => d) (fun _ => a) v).E fun e => G fun i => if i < n then a else e (i - n) := by
  induction v generalizing G with
  | nil => simp [prodF]
  | cons j v ih =>
    simp only [List.map_cons, prodF, E_bind, E_map, ih]
    refine E_congr _ fun x => E_congr _ fun e => congrArg G (funext fun i => ?_)
    simp only [setAt]; split_ifs <;> first | rfl | omega

theorem draws_add {α : Type} (d : Dist α) (a : α) (n m : ℕ) (G : (ℕ → α) → ℚ) :
    (draws d a (n + m)).E G = (draws d a n).E fun s => (draws d a m).E fun e => G fun i => if i < n then s i else e (i - n) := by
  simp only [draws, List.range_add, prodF_append, prodF_shift, List.mem_range]
  refine E_congr _ fun s => E_congr _ fun e => congrArg G (funext fun i => ?_)
  split_ifs <;> rfl

theorem draws_mass {α : Type} {d : Dist α} (h : d.mass = 1) (a : α) (n : ℕ) : (draws d a n).mass = 1 := prodF_mass _ (fun _ => h) _
theorem map_mass {α β : Type} {d : Dist α} (h : d.mass = 1) (f : α → β) : (d.map f).mass = 1 := (E_map ..).trans h
theorem nat_mass {n : ℕ} (h : n ≠ 0) : (unifNat n).mass = 1 := mass_unif (by simpa using h)

/-- `n` polynomials with coefficients uniform in [-η, η], as integers; `k` uniform polynomials; their coefficients in a list. -/
def small (n : ℕ) : Dist (ℕ → ℤ) := draws ((unifNat (2 * η + 1)).map fun x : ℕ => (x : ℤ) - η) 0 (256 * n)
def wide : Dist (ℕ → Rq) := (draws (unifNat q) 0 (256 * k)).map fun v i => .ofCoeffs fun j => nat (v (256 * i + j))
def flat (t : ℕ → Rq) : List Fq := tab (256 * k) fun n => (t (n / 256)).coeff (n % 256)

theorem tab_congr {α : Type} {n m : ℕ} {f g : ℕ → α} (h : n = m) (e : ∀ i, f i = g i) : tab n f = tab m g := by rw [h, funext e]
theorem small_mass (n) : (small n).mass = 1 := draws_mass (map_mass (nat_mass (by decide)) _) ..
theorem mat_mass : matLaw.mass = 1 := map_mass (draws_mass (nat_mass (by decide)) ..) _

/-- The advantage against MLWE is the difference of the two experiments of noisy learning with `t = A s₁ + s₂`. -/
theorem mlwe_eq (D : Mat → List Fq → Dist Bool) (A₀ s₀ t₀) :
    let D' := fun x : Mat × (ℕ → Rq) => law false (D x.1 (flat x.2))
    (advMLWE D : ℝ) =
      (lweReal (law A₀ matLaw) (law s₀ (small l)) (law t₀ ((small k).map polysQ)) (fun s A => matVec A (polysQ s)) D' true).toReal -
        (lweIdeal (law A₀ matLaw) (law t₀ wide) D' true).toReal := by
  have nn : ∀ d : Dist Bool, 0 ≤ d.Pr id := fun d => E_nonneg _ fun _ => ind_nonneg _
  intro D'
  rw [lweReal, lweIdeal,
    bind_true _ mat_mass (fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => nn _) fun A =>
      bind_true _ (small_mass l) (fun _ => E_nonneg _ fun _ => nn _) fun s =>
        bind_true _ (map_mass (small_mass k) _) (fun _ => nn _) fun e => law_true _,
    bind_true _ mat_mass (fun _ => E_nonneg _ fun _ => nn _) fun A =>
      bind_true _ (d := wide) (map_mass (draws_mass (nat_mass (by decide)) ..) _) (fun _ => nn _) fun e => law_true _,
    ENNReal.toReal_ofReal (Rat.cast_nonneg.2 (E_nonneg _ fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => nn _)),
    ENNReal.toReal_ofReal (Rat.cast_nonneg.2 (E_nonneg _ fun _ => E_nonneg _ fun _ => nn _)), ← Rat.cast_sub, advMLWE]
  refine congrArg _ (congrArg₂ _ (E_congr _ fun A => ?_) (E_congr _ fun A => ?_))
  · rw [show keyLaw = draws _ 0 (256 * l + 256 * k) from rfl, draws_add]
    refine E_congr _ fun s => ((E_map ..).trans (E_congr _ fun e => ?_)).symm
    refine congrArg (fun t => (D A t).Pr id) (Eq.symm ?_)
    unfold tOf flat
    refine tab_congr (by decide) fun n => congrArg (Sig.NP.coeff · _) ?_
    show _ = matVec A (polysQ s) _ + polysQ e _
    unfold abar
    refine congrArg₂ (· + ·) ?_ ?_
    · exact Sig.sumTo_congr fun i hi => congrArg _ (ofInts_congr fun j hj => by
        beta_reduce; rw [if_pos (by have : i < l := hi; omega)])
    · exact ofInts_congr fun j hj => by
        show (if 256 * (l + _) + j < _ then _ else e (256 * (l + _) + j - _)) % _ = _
        rw [if_neg (by omega), Nat.mul_add, Nat.add_assoc, Nat.add_sub_cancel_left]
  · rw [flatT, wide, E_map, E_map]
    refine E_congr _ fun v => congrArg (fun t => (D A t).Pr id) ?_
    unfold flat
    refine tab_congr (by decide) fun n => ?_
    rw [Sig.NP.coeff_ofCoeffs _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod]

/-- A solver of SelfTargetMSIS in the note does at least as well in the generic form. The instance holds the table of SampleInBall
beside the matrix. -/
theorem stm_le (B : Sb → Mat → List Fq → Prog Bytes Y Sol) (a₀ o₀) :
    ENNReal.ofReal (succSTM B : ℚ) ≤ selfTarget' (law a₀ ((unifT Sb).bind fun sb => matLaw.bind fun A => flatT.map ((sb, A), ·)))
      (PMF.uniformOfFintype Y)
      (fun a t h y (x : Sol) => decide (h = x.μ ++ Sig.Encode.w1Encode x.w1) && decide (x.Ok a.2 t ((⟨fun _ => a.2, a.1⟩ : Env).chal y)))
      (fun a => dice (toDice (fun _ => id) o₀ ((B a.1.1 a.1.2 a.2).map fun x => (x.μ ++ Sig.Encode.w1Encode x.w1, x)))) true := by
  rw [← entry_eq _ (List.ne_nil_of_mem (mem_univ fun _ => 0)) nodup_univ mem_univ]
  refine le_of_eq_of_le (congrArg (fun r : ℚ => ENNReal.ofReal r) ?_) (target_le _ _ a₀ o₀ _ _ _)
  simp only [succSTM, target, chance, sysH, askH, out, Rational.Pr, E_bind, E_map, E_pure, E_run_bind, E_run_map, run, id,
    decide_true, Bool.true_and]

end Games.Lattice
