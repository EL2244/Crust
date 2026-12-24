import OwnKey.CounterMode.Samples
import OwnKey.Scheme.Requirements

/-! # One coin

We want an instance of the hint problem whose hidden bits are the key, although we do not know which of its two strings
each bit selects. Toss a coin b and ask for a sample (r, E_k(r) ⊕ b kᵢ). At position j it has the bit h ⊕ b kᵢ[j], where
h is the bit of the pad. Write this bit into the string for 0, and its XOR with b into the string for 1:

|              | string for 0 | string for 1 |
|--------------|--------------|--------------|
| if kᵢ[j] = 0 | **h**        | h ⊕ b        |
| if kᵢ[j] = 1 | h ⊕ b        | **h**        |

The key has sorted the two bits for us. The one that it selects is a known function of the whole key and the counter,
and the coin makes the other one uniform. These are Steps 1 and 2 of Lemma 8.2. -/

noncomputable section
namespace OwnKey
open Complexity Cryptography

variable {m n L T Z : ℕ} {E : Key m n → Str n → Str n}

/-- The positions of the bits of a key. -/
abbrev KeyPosition (m n : ℕ) : Type := Fin m × Fin n

/-- An instance takes one sample for each position of the key and each of the L bits of its strings. -/
abbrev HintSlot (m n L : ℕ) : Type := KeyPosition m n × Fin L

/-- The map of the hint problem. Its parameter is a list of counters, and its string for the position (i, j) consists of
the j-th bits of L pads. -/
def padBits (E : Key m n → Str n → Str n) (ρ : HintSlot m n L → Str n) (key : KeyPosition m n → F2)
    (q : KeyPosition m n) : Str L :=
  fun l => E (fun i j => key (i, j)) (ρ (q, l)) q.2

theorem hasCirc_padBits (size : HasCirc (Function.uncurry E) T) :
    HasCirc (Function.uncurry (padBits (L := L) E)) (m * n * (L * T)) := by
  simpa using HasCirc.pi_const (f := Function.uncurry (padBits (L := L) E)) fun q => .pi_const fun l =>
    (IsProj.apply q.2).comp_circ <| size.comp_proj (by fun_prop)
      (f := fun p : (HintSlot m n L → Str n) × (KeyPosition m n → F2) => (fun i j => p.2 (i, j), p.1 (q, l)))

/-- The types of the samples that we ask for, given our coins. -/
def typesOfCoins (coin : KeyPosition m n → Str L) : HintSlot m n L → Fin m × F2 := fun (q, l) => (q.1, coin q l)

/-- The parameter and the strings that we write, given our coins and the samples. -/
def fillStrings (coin : KeyPosition m n → Str L) (samples : HintSlot m n L → Str n × Str n) :
    (HintSlot m n L → Str n) × (KeyPosition m n → F2 → Str L) :=
  (fun t => (samples t).1, fun q side l => (samples (q, l)).2 q.2 + coin q l * side)

/-- **The key sorts the strings.** What we write is distributed exactly as a uniform parameter, together with the
instance whose hidden bits are the key. -/
theorem one_coin (E : Key m n → Str n → Str n) (k : Key m n) :
    ((unif _).bind fun coin => (Law.pi fun t => sample E k (typesOfCoins coin t)).map (fillStrings coin)) =
      (unif (HintSlot m n L → Str n)).bind fun ρ => (hintInstance (padBits E ρ) fun q => k q.1 q.2).map (ρ, ·) := by
  have table : ∀ h b hidden side : F2, h + b * hidden + b * side = if side = hidden then h else h + b := by decide
  simp only [sample, ← law_pi_eq_pi]
  -- The counters are independent of the coins.
  refine (Law.bind_comm (unif (KeyPosition m n → Str L)) (unif (HintSlot m n L → Str n)) fun coin ρ =>
    .pure (fillStrings coin fun t => (ρ t, E k (ρ t) + coin t.1 t.2 • k t.1.1))).trans (Law.bind_congr _ fun ρ => ?_)
  -- The strings that the key does not select are the pads XORed with the coins, and so they are uniform.
  rw [hintInstance, law_map, ← law_comp (law_add_left (padBits E ρ fun q => k q.1 q.2))]
  refine law_congr fun coin => Prod.ext rfl (funext₃ fun q side l => ?_)
  simp only [ite_apply]
  exact table ..

/-- So a solver predicts each bit of the key. -/
theorem exists_predictor_of_solver (solver : HasSolver (padBits (L := L) E) Z) :
    ∃ predictor : Law (SampleAdversary m n (HintSlot m n L)),
      (∀ A ∈ predictor.support, HasCirc A.guess (m * n * (Z + L * (n + 2)))) ∧
      ∀ k i j, 1 / 2 + 1 / Z ≤ (predictor.bind (·.output E k)).pr fun guess => guess i j = k i j := by
  choose solver small solves using solver
  refine ⟨(Law.pi solver).bind fun A => law fun coin => ⟨typesOfCoins coin, fun y i j => A (i, j) (fillStrings coin y)⟩,
    ?_, fun k i j => ?_⟩
  · simp only [Law.mem_support_bind, Law.mem_support_pi, mem_support_law]
    rintro _ ⟨A, possible, coin, rfl⟩
    have fill : IsShift (fillStrings coin) := by unfold fillStrings; fun_prop
    exact ((HasCirc.pi_const fun i => .pi_const fun j => small _ _ (possible (i, j))).comp
      (g := fun Y i j => A (i, j) Y) fill.hasCirc).mono (by simp; linarith)
  · calc 1 / 2 + 1 / (Z : ℝ)
        ≤ (unif _).ex fun ρ => (solver (i, j)).ex fun A =>
            (hintInstance (padBits E ρ) fun q => k q.1 q.2).pr fun Y => A (ρ, Y) = k i j :=
          Law.const_le_ex _ fun ρ => solves (i, j) ρ _
      _ = (solver (i, j)).ex fun A => ((unif _).bind fun coin =>
            (Law.pi fun t => sample E k (typesOfCoins coin t)).map (fillStrings coin)).pr (A · = k i j) := by
          rw [one_coin, Law.ex_comm]
          rfl
      _ = _ := (Law.ex_pi_apply solver (i, j) _).symm

end OwnKey
