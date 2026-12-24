import DecodingToLWE.SmallErrors.Sizes
import DecodingToLWE.Tools.Enlarging
import DecodingToLWE.Translation.Stages

/-! # Hard problems at these sizes

"Hard" means hard against every power of `z`, once `z` is large. So a step of the proof may lose a fixed power, and no later step
has to remember which. This file also restates the two hypotheses, on LPN and on sparse subset sum, in these terms. -/

noncomputable section
namespace DecodingToLWE.Lines
open Classical Filter
local prefix:max "#" => Fintype.card

/-- All sizes are at most `K`. These are the bounds with which `poly` estimates the cost of a reduction. -/
structure Sizes.Below (s : Sizes) (K : ℕ) : Prop where
  two : 2 ≤ K
  z : s.z ≤ K
  k : s.k ≤ K
  Q : s.Q ≤ K
  d : s.d ≤ K
  planes : s.planes ≤ K
  listLength : s.listLength ≤ K
  secret : s.z * s.listLength ≤ K
  equations : #s.Equation ≤ K
  rows : #s.Equation + s.k ≤ K

theorem Sizes.below (s : Sizes) {K : ℕ} (rows : #s.Equation + s.k ≤ K) : s.Below K :=
  have k : s.k ≤ K := by omega
  have equations : #s.Equation ≤ K := by omega
  have d : s.d ≤ K := (Nat.le_mul_of_pos_left _ s.Q_pos).trans (s.pencil_le.trans k)
  { k, d, equations, rows
    two := by linarith [s.z_large, s.z_le_k]
    z := s.z_le_k.trans k
    Q := s.Q_le_d.trans d
    planes := (Nat.div_le_self _ _).trans k
    listLength := s.listLength_le.trans equations
    secret := by rw [Sizes.listLength]; linarith [s.room 2, Nat.zero_le (s.k * s.z ^ 2)] }

/-- The claim `C s K` holds for every power `K` of `z` that bounds the sizes, once `z` is large. -/
def Asymptotically (C : Sizes → ℕ → Prop) : Prop :=
  ∀ a : ℕ, ∀ᶠ z in atTop, ∀ s : Sizes, s.z = z → s.Below (z ^ a) → C s (z ^ a)

/-- The problems `P s` are hard. -/
abbrev IsHard [Subroutines] {X : Sizes → Type} [∀ s, Layout (X s)] (P : ∀ s, Decision (X s)) : Prop :=
  Asymptotically fun s => ProgramHard (P s).adv

section
variable {C C' : Sizes → ℕ → Prop}

/-- A step may lose a fixed power `b`. -/
theorem Asymptotically.step (h : Asymptotically C) (b : ℕ) [NeZero b] (step : ∀ s K, s.Below K → C s (K ^ b) → C' s K) :
    Asymptotically C' := fun a => by
  filter_upwards [h (a * b)] with z h s few below
  rw [pow_mul] at h
  exact step s _ below (h s few (s.below (below.rows.trans (Nat.le_self_pow (NeZero.ne b) _))))

theorem Asymptotically.and (h : Asymptotically C) (h' : Asymptotically C') : Asymptotically fun s K => C s K ∧ C' s K :=
  fun a => ((h a).and (h' a)).mono fun _ both s few below => ⟨both.1 s few below, both.2 s few below⟩

/-- The probability 2 ^ (-z) is negligible. -/
theorem below_exponential : Asymptotically fun s K => K ≤ 2 ^ s.z :=
  fun a => (Large.pow_le_two_pow 1 a).mono fun z h s few _ => by simpa only [few, one_mul] using h

end

/-! ## The hypotheses -/

/-- LPN with `z` errors in every `k` equations, which is just too many for Gaussian elimination. -/
abbrev sparseLPN (s : Sizes) := LPN s.Equation (Fin s.k) (ZMod 2) (s.z / s.k)

variable [Subroutines]

theorem sparseLPN_hard (lpn : AllRatesLPNForPrograms) : IsHard sparseLPN := by
  have numbered : IsHard fun s => LPN (Fin #s.Equation) (Fin s.k) (ZMod 2) (s.z / s.k) := fun a => by
    obtain ⟨k₀, lpn⟩ := lpn a a
    refine (eventually_ge_atTop k₀).mono ?_
    rintro _ large s rfl below
    have powers := Nat.pow_le_pow_left s.z_le_k a
    exact (lpn s.k (large.trans s.z_le_k) s.z _ below.k s.two_z_le_k (below.equations.trans powers)).mono
      (Nat.pow_pos s.z_pos) powers
  refine numbered.step 20 fun s K below hard => ?_
  cases below
  exact ProgramHard.equations_mono hard (Fintype.card_fin _).ge le_rfl (by omega) (by poly)

/-- Sparse subset sum is hard with `z` lists, if each is `z` times as long as the number of rows. The type `r` indexes the rows,
and `V` the entries of a list. -/
def SubsetSumIsHard : Prop := Asymptotically fun s K =>
  ∀ (r V : Type) [Fintype r] [Fintype V] [Nonempty V], s.z ≤ #r → #r * s.z ≤ #V → #V ≤ #s.Equation →
    ProgramHard (subsetSumIn (r → ZMod s.Q) (Fin s.z) V).adv K

theorem subsetSum_hard (lists : ShortListsForPrograms) : SubsetSumIsHard := by
  have numbered : Asymptotically fun s K => ∀ (Q u b : ℕ) [NeZero Q] [NeZero b], 2 ^ s.J = Q → s.z ≤ u → u * s.z ≤ b →
      b ≤ #s.Equation → ProgramHard (subsetSumIn (Fin u → ZMod Q) (Fin s.z) (ZMod b)).adv K := fun a => by
    obtain ⟨u₀, lists⟩ := lists a (a + a)
    refine (eventually_ge_atTop u₀).mono ?_
    rintro _ large s rfl below _ u b _ _ rfl rows long short
    have short := short.trans below.equations
    have powers := Nat.pow_le_pow_left rows a
    have level : s.z ^ a ≤ u ^ (a + a) := powers.trans (Nat.pow_le_pow_right (s.z_pos.trans_le rows) (by omega))
    have many : u ≤ s.z ^ a := (Nat.le_mul_of_pos_right _ s.z_pos).trans (by omega)
    refine (lists u (large.trans rows) s.J s.z b (s.power.le.trans (below.Q.trans level)) many ?_ ?_).mono
      (Nat.pow_pos s.z_pos) level
    · exact (Nat.mul_le_mul_left (u ^ a) many).trans ((mul_pow ..).ge.trans (Nat.pow_le_pow_left long a))
    · exact (Nat.mul_le_mul (below.z.trans powers) (by omega)).trans (pow_add u a a).ge
  refine numbered.step 30 fun s K below hard r V _ _ _ rows long short => ?_
  have : NeZero #V := ⟨Fintype.card_ne_zero⟩
  have hV : #V ≤ K := short.trans below.equations
  have hr : #r ≤ K := (Nat.le_mul_of_pos_right _ s.z_pos).trans (long.trans hV)
  cases below
  exact (hard s.Q #r #V s.power rows long short).subsetSum_mono (Fintype.card_fin _).ge le_rfl (ZMod.card _).le (by omega)
    (by poly)

end DecodingToLWE.Lines
