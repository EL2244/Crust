import CipherToDecoding.Programs.Weights
import CipherToDecoding.Reduction.Steps
import CipherToDecoding.Scale.Leak

/-!
# From a sparse kernel vector to a planted system

The cycle gives a matrix that looks uniform although, with constant probability, a few of its columns add up to zero. We
condition on this event and compress the matrix, after which it also withstands the leak of one position
(Corollary 11.2). Then we plant a uniform column as the syndrome.
-/

noncomputable section
namespace CipherToDecoding
open Complexity Filter Fintype Matrix

/-- A pseudorandom value hides any function of a fresh uniform one. -/
theorem Hidden.plant {X Y U : ℕ → Type} [∀ s, Bits (X s)] [∀ s, Bits (Y s)] [∀ s, Bits (U s)] [∀ s, Finite (Y s)]
    [∀ s, AddCommGroup (Y s)] [∀ s, LinearBits (Y s)] [Short Y] [∀ s, Finite (U s)] [∀ s, Nonempty (U s)]
    {μ : ∀ s, Law (X s × Y s)} (h : Hidden μ) (g : ∀ s, U s → Y s) :
    Hidden fun s => (unif (U s)).bind fun u => (μ s).map fun p => (p.1, p.2 + g s u, u) := by
  refine .of_alike_prod (π := fun s => (μ s).map Prod.fst) <| .trans (Alike.bind _
    (g := fun s u => (((μ s).map Prod.fst).prod (unif _)).map fun p => (p.1, p.2 + g s u, u)) fun u _ =>
      h.alike.map (Easy.id.fst.prodMk ((Easy.id.snd.add (.const fun s => g s (u s))).prodMk (.const u))))
    (.of_eq fun s => Law.ext' fun φ => ?_)
  simp only [Law.ex_map, Law.ex_prod, Law.ex_bind, ex_unif_pair]
  refine (Law.ex_comm _ _ _).trans <| Law.ex_congr _ fun p => Eq.trans (Law.ex_congr _ fun u => ?_) (Law.ex_comm _ _ _)
  exact ex_unif_comp (law_add_right (g s u)) fun y => φ (p.1, y, u)

/-- A compressed pseudorandom matrix withstands conditioning and the leak of one position. -/
theorem Alike.compress_given_position {R R' C : ℕ → Type} [∀ s, Fintype (R s)] [∀ s, Fintype (R' s)]
    [∀ s, Fintype (C s)] [Few R] [Few R'] [Few C] {μ ν : ∀ s, Law (Matrix (R' s) (C s) F2)}
    (uniform : μ ≋ fun _ => unif _) (rows : ∀ c : ℕ, ∀ᶠ s in atTop, 2 * card (R s) + c * s ≤ card (R' s))
    (dense : DenseIn ν μ) (share : ∀ s, Matrix (R' s) (C s) F2 → C s → F2)
    (light : ∀ s H, hammingNorm (share s H) ≤ 1) :
    Hidden fun s => (ν s).bind fun H => law fun A : Matrix (R s) (R' s) F2 => (share s H, A * H) := by
  classical
  have bare : Hidden fun s => (μ s).map fun H => ((), H) :=
    .of_alike_prod (π := fun _ => .pure ()) (uniform.map ((Easy.const fun _ => ()).prodMk .id))
  choose place placed using fun s H => Weight.exists_sum_of_units (light s H)
  have compressed := Hidden.compress (R := R) (μ := μ) (x := fun _ _ => ()) (M := fun _ H => H)
    (P := fun s => Option (C s)) (Z := fun s => C s → F2) bare rows dense (fun s H => place s H 0)
    fun s o => o.elim 0 (Pi.single · 1)
  simp only [Fin.sum_univ_one] at placed
  simpa only [Law.bind_map, law_map, placed] using compressed.map_side Easy.id.snd

/-- **Corollary 11.2.** A pseudorandom matrix that often has a sparse kernel vector, on which a fixed linear form is 1,
gives a planted system with fewer rows. -/
theorem Planted.of_kernel {R C : ℕ → Type} [∀ s, Fintype (R s)] [∀ s, Fintype (C s)] [hR : Few R] [Few C]
    {μ : ∀ s, Law (Matrix (R s × Fin (2 ^ s)) (C s) F2)} (uniform : μ ≋ fun _ => unif _) (one : ∀ s, C s → F2)
    {w : ℕ → ℕ} (small_w : Small w)
    (likely : ∀ᶠ s in atTop, 1 / 4 ≤ (μ s).pr fun H => ∃ e, hammingNorm e ≤ w s ∧ e ⬝ᵥ one s = 1 ∧ H *ᵥ e = 0) :
    Nonempty (Planted R) := by
  classical
  let Solves (s) (H : Matrix (R s × Fin (2 ^ s)) (C s) F2) (e : C s → F2) :=
    hammingNorm e ≤ w s ∧ e ⬝ᵥ one s = 1 ∧ H *ᵥ e = 0
  let ν (s) := (μ s).cond fun H => ∃ e, Solves s H e
  let e (s H) := Classical.epsilon (Solves s H)
  let plant (s) (u : R s → F2) : Matrix (R s) (C s) F2 := .of fun r c => u r * one s c
  refine ⟨{
    Col := C
    weight := w
    small_weight := small_w
    joint := fun s => (unif (R s → F2)).bind fun u => (ν s).bind fun H =>
      law fun A : Matrix (R s) (R s × Fin (2 ^ s)) F2 => ((A * H + plant s u, u), e s H)
    solves := likely.mono fun s likely p hp => ?_
    hidden := fun share light => ?_ }⟩
  · obtain ⟨u, -, hp⟩ := Law.mem_support_bind.1 hp
    obtain ⟨H, hH, hp⟩ := Law.mem_support_bind.1 hp
    obtain ⟨A, rfl⟩ := mem_support_law.1 hp
    obtain ⟨light, unit, kernel⟩ : Solves s H (e s H) :=
      Classical.epsilon_spec ((Law.mem_support_cond (lt_of_lt_of_le (by norm_num) likely)).1 hH).2
    refine ⟨?_, light⟩
    dsimp only
    rw [add_mulVec, ← mulVec_mulVec, kernel, mulVec_zero, zero_add]
    funext r
    exact (smul_dotProduct (u r) (one s) (e s H)).trans (by rw [dotProduct_comm, unit, smul_eq_mul, mul_one])
  · have dense : DenseIn ν μ := .cond (.const 4) (likely.mono fun s likely => by
      have : 1 / 4 ≤ (μ s).pr fun H => ∃ e, Solves s H e := likely
      push_cast
      linarith)
    have rows (c : ℕ) : ∀ᶠ s in atTop, 2 * card (R s) + c * s ≤ card (R s × Fin (2 ^ s)) := by
      filter_upwards [Small.le_two_pow (f := fun s => 2 + c * s) (by small)] with s le
      have pos : 0 < card (R s) := card_pos_iff.2 (hR.nonempty s)
      rw [card_prod, card_fin]
      linarith [Nat.mul_le_mul_left (card (R s)) le, Nat.le_mul_of_pos_left (c * s) pos]
    have := (uniform.compress_given_position rows dense (fun s H => share s (e s H)) fun s _ => light s _).plant plant
    simpa only [Law.bind_map, law_map] using this

end CipherToDecoding
