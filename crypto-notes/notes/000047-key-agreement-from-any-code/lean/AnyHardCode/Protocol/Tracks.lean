import AnyHardCode.Protocol.Agreement
import AnyHardCode.Protocol.Communication
import AnyHardCode.Protocol.Distinguisher
import AnyHardCode.Protocol.Parallel.Time
import AnyHardCode.Protocol.Tracks.Attempt

/-! # Running a refutation at linear cost

An attempt on tracks has constant correlation, so `O(l)` attempts bring the error down to `2^(-l)`, however long the
refutation is. -/

noncomputable section
namespace AnyHardCode
open Complexity Cryptography

variable {I : Type} [Coded I] {F : Type} [Field F] [Fintype F] [Coded F] {l t L W : I → ℕ}

theorem Track.efficient_attempt {m : I → ℕ} (hm : PTime enc m) : Attempt.Efficient enc fun x => attempt (m x) := by
  constructor <;> (try dsimp only [attempt]) <;> polytime

/-- The length of a transcript of `32 (l + 1)` attempts. -/
theorem Track.exists_fits : ∃ C : ℕ, ∀ {A : Line F} (d : A ⊢ Line.clear F) (l : ℕ) {L W : ℕ}, d.length ≤ L →
    width A.Data + d.work ≤ W → (Run.conversation (32 * (l + 1)) (Stairs.staircase d) (attempt d.length)).Fits
      (C * ((l + 1) * (W + (L + l + 1) ^ 2))) := by
  obtain ⟨C, fits⟩ := Run.exists_fits (F2 × F2)
  refine ⟨C * 1500, fun {A} d l L W length work o possible => ?_⟩
  grw [fits _ _ (Stairs.fits d) o possible, ← length, ← work]
  simp only [Derivation.work, Finset.sum_range, Finset.sum_add_distrib, Fin.sum_const, smul_eq_mul]
  ring_nf
  omega

/-- **Theorem 14.1.** A refutation of `A` with length `L` and work `W` gives a bit agreement with `O(L)` messages. Eve's
advantage is `O(l)` times her gap on the writings of `A`. The parties send `O(l W)` bits, as in the paper, and another
`O(l (L + l)²)` because they number the rounds and attempts in unary. That does not change the bound of Theorem 12.1. -/
theorem exists_protocol_at_linear_cost {A : I → Line F} {d : ∀ x, A x ⊢ Line.clear F} (hd : Derivation.Efficient enc d)
    (hl : PTime enc l) (ht : PTime enc t) (hL : PTime enc L) (hW : PTime enc W) (length : ∀ x, (d x).length ≤ L x)
    (work : ∀ x, width (A x).Data + (d x).work ≤ W x) :
    ∃ (C : ℕ) (P : I → BitAgreement) (sim : ∀ x, (A x).Data → Law (List Word × F2)), IsUniform P ∧
      PApprox (ext enc fun x => (A x).Data) (fun p => sim p.1 p.2) ∧ ∀ x, (P x).messages ≤ 2 * L x + 4 ∧
        SendsAtMost (P x) (C * ((l x + 1) * (W x + (L x + l x + 1) ^ 2)) : ℕ) ∧
        (P x).error ≤ 1 / 2 ^ (l x + 1) + 1 / 2 ^ t x ∧
        ∀ E : Eve, E.advantage (P x) ≤ 1 / 2 ^ t x + (128 * (l x + 1) + 1 : ℕ) * E.gapOn (A x) (sim x) := by
  obtain ⟨C, fits⟩ := Track.exists_fits (F := F)
  choose P sim uniform simulates messages bits error advantage using
    Attempt.exists_bitAgreement (.const F) hd (Track.efficient_attempt hd.length) (fun _ => Track.hides)
      (fun _ => by norm_num [Track.correlation_eq]) (by polytime) ht (by polytime) fun x => fits (d x) (l x) (length x) (work x)
  refine ⟨4 * C + 9, P, sim, uniform, simulates, fun x =>
    ⟨by linarith [messages x, length x], (bits x).mono (Nat.cast_le.2 ?_), ?_, fun E => (advantage x E).trans_eq ?_⟩⟩
  · grw [length x]
    ring_nf
    omega
  · grw [error, exp_neg_le_one_div_two_pow]
    push_cast [Track.correlation_eq]
    linarith
  · rw [Nat.card_prod, Nat.card_zmod]
    ring_nf

variable {Ω : I → Type} [∀ x, Coded (Ω x)] {setup : ∀ x, Law (Ω x)}

/-- **Running a random refutation.** Alice draws `ω` and sends it, and the parties run the refutation `d ω` of the line `A ω`.
The protocol is secure if, for most `ω`, the writings of `1` and of `0` for that line look alike. -/
theorem exists_protocol_of_random_refutation (hΩ : Bounded enc Ω) (draw : PApprox enc setup) {A : (Σ x, Ω x) → Line F}
    {d : ∀ p, A p ⊢ Line.clear F} (hd : Derivation.Efficient (ext enc Ω) d)
    (hl : PTime enc l) (ht : PTime enc t) (hL : PTime enc L) (hW : PTime enc W) (length : ∀ p, (d p).length ≤ L p.1)
    (work : ∀ p, width (A p).Data + (d p).work ≤ W p.1) (choice : ∀ x (ω : Ω x), codeLength ω ≤ W x) :
    ∃ (C : ℕ) (s : I → ℕ) (P : I → BitAgreement), IsUniform P ∧ PBound enc s ∧ ∀ x, (P x).messages = 2 * L x + 6 ∧
      SendsAtMost (P x) (C * ((l x + 1) * (W x + (L x + l x + 1) ^ 2)) : ℕ) ∧ (P x).error ≤ 1 / 2 ^ l x ∧
      ∀ (E : Eve) (S : ℕ) (ε : ℝ), E.HasSize S → 0 ≤ ε → E.advantage (P x) ≤ 1 / 2 ^ t x + (128 * (l x + 1) + 1 : ℕ) * ε +
        (setup x).pr fun ω => ¬Alike (S + s x) ε ((A ⟨x, ω⟩).write 1) ((A ⟨x, ω⟩).write 0) := by
  -- The protocol for each `ω`, with draws that are accurate to `2^(-τ)`.
  obtain ⟨τ, hτ, accurate⟩ : ∃ τ : I → ℕ, PTime enc τ ∧ ∀ x, t x + (256 * l x + 260) ≤ τ x :=
    ⟨fun x => t x + (256 * l x + 260), by polytime, fun _ => le_rfl⟩
  choose C P sim uniform simulates few short correct secure using exists_protocol_at_linear_cost (I := Σ x, Ω x) hd
    (hl.weaken (ι := Ω)) (hτ.weaken (ι := Ω)) (hL.weaken (ι := Ω)) (hW.weaken (ι := Ω)) length work
  -- Alice's choice of `ω` comes first.
  choose Q wrap uniform' wraps messages bits error advantage using uniform.exists_after_choice (L := fun x => 2 * L x + 4)
    (W := fun x => W x + C * ((l x + 1) * (W x + (L x + l x + 1) ^ 2))) hΩ draw (by polytime) (by polytime) hτ
    (fun x ω => le_add_right (choice x ω)) few fun p => (short p).mono (Nat.cast_le.2 le_add_self)
  -- The distinguisher puts that first message in front of the simulated ones.
  replace simulates : PApprox (ext (ext enc Ω) fun p => (A p).Data) fun q => sim q.1 q.2 := simulates
  obtain ⟨s, hs, alike⟩ := Eve.success_sub_le_of_alike (e := ext enc Ω) (fun p y => (sim p y).map fun o => (wrap p o.1, o.2))
    (by polytime) hd.source.bounded hτ.weaken
  obtain ⟨s', hs', le⟩ := hs.exists_forall_le hΩ
  refine ⟨85 * (C + 5), s', Q, uniform', hs', fun x =>
    ⟨messages x, (bits x).mono (Nat.cast_le.2 (by ring_nf; omega)), ?_, fun E S ε size nonneg => ?_⟩⟩
  · have mean := (setup x).ex_le_const (c := 1 / 2 ^ (l x + 1) + 1 / 2 ^ τ x) fun ω => correct ⟨x, ω⟩
    have draws := mul_accuracy_le 2 (l x + 1) (le_trans (by omega) (accurate x))
    linear_combination error x + mean + draws
  · have mean := (setup x).ex_le_add_pr (φ := fun ω => Eve.advantage (E ∘ wrap ⟨x, ω⟩) (P ⟨x, ω⟩))
      (bad := fun ω => ¬Alike (S + s' x) ε ((A ⟨x, ω⟩).write 1) ((A ⟨x, ω⟩).write 0))
      (c := 1 / 2 ^ τ x + (128 * (l x + 1) + 1 : ℕ) * (ε + 2 * (1 / 2 ^ τ x))) (by positivity) (fun _ => Eve.advantage_le ..)
      fun ω good => (secure ⟨x, ω⟩ _).trans <| by
        gcongr
        exact alike ⟨x, ω⟩ size ((not_not.1 good).mono (Nat.add_le_add_left (le _) S) le_rfl)
    have draws := mul_accuracy_le _ _ (accurate x)
    push_cast at mean draws ⊢
    linear_combination advantage x E + mean + draws

end AnyHardCode
