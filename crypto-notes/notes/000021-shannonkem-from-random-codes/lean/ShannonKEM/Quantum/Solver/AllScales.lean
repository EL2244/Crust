import ShannonKEM.Quantum.Solver.Bounds
import ShannonKEM.Quantum.Solver.Hybrids
import ShannonKEM.Quantum.Solver.OneStep
import ShannonKEM.Quantum.Solver.Scales
/-!
# From the assumption to the bound for one step

Each scale has a solver (`OneStep`), and together they bound a step (`Scales`). To eliminate `e` columns,
the solver turns them into unit vectors too, and the test ignores the `e` rows of these.
-/
noncomputable section
namespace ShannonKEM.KEM.Solver
open Sum
variable {α β P J B Λ : Type} [Fintype α] [Fintype β] [Fintype P] [Fintype J] [Fintype Λ]

/-- Ignore the rows of the eliminated columns. -/
def ignore : Bits ((α ⊕ P) ⊕ β) →+ Bits (α ⊕ β) := .mk' (· ∘ Sum.map inl id) fun _ _ => rfl

theorem ex_ignore (φ : (J → Bits (α ⊕ β)) → ℝ) :
    (unif (J → Bits ((α ⊕ P) ⊕ β))).ex (fun M => φ fun j => ignore (M j)) = (unif _).ex φ := by
  have kept (x : Bits (α ⊕ β)) (y : Bits P) : ignore ((x ∘ inl ⧺ y) ⧺ x ∘ inr) = x :=
    funext fun i => by cases i <;> rfl
  rw [ex_of_inverse (fun (M : (J → Bits (α ⊕ β)) × (J → Bits P)) j => (M.1 j ∘ inl ⧺ M.2 j) ⧺ M.1 j ∘ inr)
    (fun M => (fun j => ignore (M j), fun j => M j ∘ inl ∘ inr))
    (fun M => Prod.ext (funext fun _ => kept ..) rfl)
    (fun M => by funext j i; rcases i with (_ | _) | _ <;> rfl), ex_unif_pair]
  simp only [kept, Law.ex_const]

theorem syndromeRate_ignore (ψ : (Option J → Bits (α ⊕ β)) → ℝ) (f : Bits ((α ⊕ P) ⊕ J)) :
    syndromeRate (fun M => ψ fun j => ignore (M j)) f = syndromeRate ψ (f ∘ inl ∘ inl ⧺ f ∘ inr) := by
  unfold syndromeRate
  rw [← ex_ignore (α := α) (P := P)]
  refine Law.ex_congr _ fun C => congrArg ψ (funext ?_)
  rintro (_ | j)
  · exact congrArg₂ (· + ·) (show ignore (f ∘ inl ⧺ (0 : Bits β)) = f ∘ inl ∘ inl ⧺ 0 from
      funext fun i => by cases i <;> rfl) (map_combine ignore (f ∘ inr) C)
  · rfl

omit [Fintype α] [Fintype β] [Fintype P] in
theorem Affine.exists_lift {V : (J → Bits (α ⊕ β)) → Bits (α ⊕ β)} (h : Affine V) :
    ∃ V' : (J → Bits ((α ⊕ P) ⊕ β)) → _, Affine V' ∧ ∀ M, V (fun j => ignore (M j)) = ignore (V' M) := by
  obtain ⟨c, z, h⟩ := h
  refine ⟨_, ⟨(c ∘ inl ⧺ 0) ⧺ c ∘ inr, z, fun _ => rfl⟩, fun M => ?_⟩
  rw [h, map_add, map_combine]
  exact congrArg (· + _) (funext fun i => by cases i <;> rfl)

/-- The budget `N` lets the solver of each layer resolve steps of the squared size `cost U / |Φ|`. The
matrix has `k + ℓ` rows, in blocks of `width`. Of the other rows, `e` eliminate columns and `c` are spare. -/
structure PaysFor (p : SD) (k ℓ e c columns most width w : ℕ) (l : Layers) (scales : List (ℕ × ℚ))
    (N U : ℝ) : Prop where
  fits : Fits p (k + e) ℓ c columns most
  blocks : (k + ℓ + e) / width < min w 256 ∧ 0 < w ∧ c ≤ w ∧ w ≤ 2 ^ 10
  pos : 0 < U
  runs : ∀ r ∈ l.scales, ∃ s ∈ scales, s.1 = r.1 ∧ 0 < N / s.2 ∧
    stepSize p (k + e) ℓ c columns most (2 ^ s.1) (N / s.2) ≤ r.2 * U

/-- **The bound for one step.** The test reads the entries `place b` of a matrix. -/
theorem stepBound {p : SD} {k ℓ e c columns least most width w : ℕ} [NeZero width] {l : Layers}
    {scales : List (ℕ × ℚ)} {N U : ℝ} {θ : ℚ} {test : Bits B → ℝ} (mem : ∀ x, 0 ≤ test x ∧ test x ≤ 1)
    (paid : PaysFor p k ℓ e c columns most width w l scales N U) (suit : l.Suit θ)
    (small : U ≤ θ ^ 2 * least) (outputs : Fintype.card Λ ≤ 2 ^ 19) (place : B → Λ × (Fin k ⊕ Fin ℓ))
    (hard : p.IsHardAtScales
      (mixed (fun b => cellOf width (place b).1 (finSumFinEquiv (place b).2)) w test) scales N) :
    StepBound (Fin e) (fun M : Λ → Bits (Fin k ⊕ Fin ℓ) => test fun b => M (place b).1 (place b).2) p.t
      columns least most (fun n => l.k * √(U / n) + l.K * (U / n)) fun n => l.e * (U / n) := by
  intro J Φ _ _ _ f V narrow ⟨many, few⟩ hf affine
  obtain ⟨fits, blocks, U0, runs⟩ := paid
  have family : (0 : ℝ) < Fintype.card Φ := Nat.cast_pos.2 Fintype.card_pos
  have square := Real.sq_sqrt (div_pos U0 family).le
  choose V' affine' lifts using fun l => (affine l).exists_lift (P := Fin e)
  let position : (Fin k ⊕ Fin e) ⊕ Fin ℓ → ℕ := (Fin.val ⧺ (k + ℓ + ·.1)) ⧺ (k + ·.1)
  have same (i : Fin k ⊕ Fin ℓ) : position (i.map inl id) = finSumFinEquiv i := by cases i <;> rfl
  have stays (s) (hs : s ∈ scales) : StaysHard (α := Fin k ⊕ Fin e) p test
      (fun b => ((place b).1, (place b).2.map inl id)) c (2 ^ s.1) (N / s.2) := by
    refine ⟨w, width, ‹_›, position, ?_, fun i => (Nat.div_le_div_right ?_).trans_lt blocks.1, blocks.2,
      by simpa only [same] using hard s hs⟩
    · rintro ((i | i) | i) ((j | j) | j) <;> simp [position, Fin.ext_iff] <;> omega
    · rcases i with (i | i) | i <;> simp only [position, elim_inl, elim_inr] <;> omega
  let ψ (M) := test fun b => V M (place b).1 (place b).2
  have moves := l.moves (μ := unif Φ) (a := (unif _).ex ψ)
    (p := fun φ => syndromeRate ψ ((f φ).1 ∘ inl ∘ inl ⧺ (f φ).1 ∘ inr)) suit
    (Real.sqrt_pos.2 (div_pos U0 family))
  rw [square] at moves
  refine moves ((div_le_iff₀ family).2
    (small.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 many) (sq_nonneg _)))) (fun r hr => ?_)
    (fun _ => ex_mem _ fun _ => mem _) (ex_mem _ fun _ => mem _)
  obtain ⟨s, hs, batch, N0, size⟩ := runs r hr
  have rises (ψ' : _ → ℝ) (negate : Bool) (h : ∀ M, ψ' M = if negate then 1 - ψ M else ψ M) :=
    rises_little (ψ := fun M => ψ' fun j => ignore (M j)) (u := r.2 * (U / Fintype.card Φ)) mem
      (stays s hs) (by simpa only [Fintype.card_sum, Fintype.card_fin] using fits) outputs narrow
      (V := fun M l => V' l M) affine' negate (fun M => by simp only [h, ψ, lifts]; rfl) hf few N0
      (by positivity) (ex_ignore ψ') (by
        rw [mul_left_comm, mul_div_cancel₀ _ family.ne']
        simpa only [Fintype.card_sum, Fintype.card_fin] using size)
  simp only [syndromeRate_ignore, batch] at rises
  -- A fall of the test is a rise of its negation.
  exact ⟨rises ψ false fun _ => rfl, by
    simpa only [syndromeRate, Law.ex_sub, Law.ex_const] using
      rises (1 - ψ ·) true fun _ => rfl⟩

end ShannonKEM.KEM.Solver
