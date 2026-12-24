import BlockCiphers.ShortWitnesses.Summation.CellsSharingsAndGrids
import Foundations.Prob.MapsIn

/-! A dealer (`Dealer`) draws a random word and two generator seeds, and produces keys and two shares per cell. For
a claimed sum d, the keys and the shares selected by bits β are distributed as if the seed with index d + ∑ β were
placed at that word (`law_real`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 2048

namespace Pke.Kdm

/-- A grid, a sharing, and for every literal the bits `B` of a generator together with their encodings. -/
structure Dealer (lam E : ℕ) (D : Type) [Fintype D] : Type 1 where
  g : Grid D
  sh : g.Sharing D
  B : Type
  [finB : Fintype B]
  G : Key lam → (g.Lt × F2) × B → F2
  code : ∀ j, Encoding (fun p : F2 × Key lam => p.1 + G p.2 j) E

attribute [instance] Dealer.finB

namespace Dealer
variable {lam E : ℕ} {D : Type} [Fintype D] (S : Dealer lam E D)

/-- Indices of key bits: pairs of a literal and a place. -/
abbrev J : Type := (S.g.Lt × F2) × S.B
/-- A generator seed together with a select bit and coins for every encoding. -/
abbrev Seed : Type := Key lam × F2 × (S.J → Fin E → F2)
/-- Maps assigning a seed to each word. -/
abbrev Maps : Type := mapsIn S.g.C S.Seed
/-- Shares for every bit of every encoding. -/
abbrev Shares : Type := S.g.Θ × S.g.Fs → S.J × Fin E → S.g.U → F2

/-- The coins. Only the hybrids make use of the string γ. -/
structure Coins : Type where
  X : S.g.Word
  Λ₀ : Key lam
  Λ₁ : Key lam
  χ : F2
  t : S.J → F2 → F2
  key : S.J → F2
  γ : S.J → F2
  r : S.J → Fin E → F2
  a : S.Maps
  σ : S.J × Fin E → S.sh.Coin

instance : Finite S.Coins :=
  .of_injective (fun ω => ((ω.X, ω.Λ₀, ω.Λ₁, ω.χ, ω.t), (ω.key, ω.γ, ω.r, ω.a, ω.σ))) fun ω ω' h => by
    cases ω; cases ω'; simpa [and_assoc] using h
instance : Nonempty S.Coins := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, fun _ => Classical.arbitrary _⟩⟩

variable {S}

/-- The encoding, at the seed y, of the mask that y selects when z satisfies the literal; zero otherwise. -/
def value (v : S.J → F2 → F2) (y : S.Seed) (z : S.g.Word) (i : S.J × Fin E) : F2 :=
  if On z i.1 then (S.code i.1).enc ((v i.1 y.2.1, y.1), y.2.2 i.1) i.2 else 0

/-- Shares of the encodings taken at the seeds given by a. -/
def shares (σ : S.J × Fin E → S.sh.Coin) (a : S.Maps) (v : S.J → F2 → F2) : S.Shares :=
  fun c i => S.sh.deal (σ i) (fun z => value v (a.1 z) z i) c

namespace Coins
variable (ω : S.Coins)

/-- The pair of masks of every bit, given that the generator outputs γ₀ and γ₁ at the two seeds. -/
def masks (γ₀ γ₁ : S.J → F2) : S.J → F2 → F2 :=
  fun j b => if On ω.X j then ω.key j + (if b = ω.χ then γ₀ j else γ₁ j) else ω.t j b

/-- The keys, given that the generator outputs γ₀ at the first seed. -/
def keys (γ₀ : S.J → F2) : S.J → F2 := fun j => if On ω.X j then ω.key j else ω.t j ω.χ + γ₀ j

/-- The seed with number b and encoding coins r. -/
def seed (b : F2) (r : S.J → Fin E → F2) : S.Seed := (if b = 0 then ω.Λ₀ else ω.Λ₁, ω.χ + b, r)

/-- The shares and keys in the case where the seed at X is the one with number b, with uniform coins. -/
def view (b : F2) (γ₀ γ₁ : S.J → F2) : S.Shares × (S.J → F2) :=
  (shares ω.σ (pin S.g.one_mem ω.X (ω.seed b ω.r) ω.a) (ω.masks γ₀ γ₁), ω.keys γ₀)

/-- The masks that the construction uses. -/
def v : S.J → F2 → F2 := ω.masks (S.G ω.Λ₀) (S.G ω.Λ₁)

/-- Coins under which the second seed yields the same encodings. -/
def r₁ : S.J → Fin E → F2 := fun j => (S.code j).swap (ω.v j ω.χ, ω.Λ₀) (ω.v j (ω.χ + 1), ω.Λ₁) (ω.r j)

/-- The family of seeds whose value at X is the first seed. -/
def a₀ : S.Maps := pin S.g.one_mem ω.X (ω.seed 0 ω.r) ω.a

/-- The first seed plus the second seed. -/
def gap : S.Seed := ω.seed 0 ω.r + ω.seed 1 ω.r₁

/-- How much the encodings change when the sum of the two seeds is added to the seeds. -/
def change (i : S.J × Fin E) : S.g.Word → F2 :=
  fun z => value ω.v (ω.a₀.1 z + ω.gap) z i + value ω.v (ω.a₀.1 z) z i

/-- For the claim d, the share with index b of the cell c. -/
def N (d : F2) (c : S.g.Θ × S.g.Fs) (b : F2) (i : S.J × Fin E) : S.g.U → F2 :=
  S.sh.deal (ω.σ i) ((fun z => value ω.v (ω.a₀.1 z) z i) + d • ω.change i) c +
    b • S.sh.corr (S.g.own ω.X) (fun j => S.g.zero ω.X j * ω.change i) c

end Coins

theorem value_mem (v : S.J → F2 → F2) (a : S.Maps) (i : S.J × Fin E) :
    (fun z => value v (a.1 z) z i) ∈ S.g.C ^ 4 := by
  have literal : (fun z : S.g.Word => i.1.1.2 + z i.1.1.1 + 1) ∈ S.g.C := by
    convert add_mem (S.g.coord_mem i.1.1.1) (S.g.C.smul_mem (i.1.1.2 + 1) S.g.one_mem) using 1
    funext z
    simp [add_assoc, add_left_comm]
  have input : IsAffine fun y : S.Seed => ((v i.1 y.2.1, y.1), y.2.2 i.1) :=
    (((IsAffine.of_F2 (v i.1)).comp IsAffine.id.snd.fst).prodMk IsAffine.id.fst).prodMk
      ((IsAffine.apply i.1).comp IsAffine.id.snd.snd)
  have enc := comp_mem_pow S.g.one_mem a.2 (((S.code i.1).deg i.2).comp_affine input)
  rw [pow_succ']
  convert Submodule.mul_mem_mul literal enc using 1
  funext z
  simp only [value, Pi.mul_apply, ← F2.ite_eq, ite_mul, one_mul, zero_mul]

namespace Coins
variable (ω : S.Coins) (d : F2) (β : D → F2)

theorem change_mem (i : S.J × Fin E) : ω.change i ∈ S.g.C ^ 4 := by
  have := add_mem (value_mem ω.v (ω.a₀ + ⟨_, smul_mem_mapsIn S.g.one_mem ω.gap⟩) i) (value_mem ω.v ω.a₀ i)
  convert this using 1
  funext z
  simp [change]

theorem change_self (i : S.J × Fin E) : ω.change i ω.X = 0 := by
  have second : ω.seed 0 ω.r + ω.gap = ω.seed 1 ω.r₁ := add_add_cancel_left ..
  simp only [change, a₀, pin_self S.g.one_mem rfl, second, value]
  split_ifs with h
  · simp only [seed, r₁, one_ne_zero, ite_true, ite_false, add_zero]
    rw [(S.code i.1).enc_swap, CharTwo.add_self_eq_zero]
    simp [v, masks, ite_eq_left_of_eq_true _ _ (eq_true h), add_assoc, CharTwo.add_self_eq_zero]
  · rfl

/-- The indicator of the words at which the seeds get shifted. -/
private def mover : S.g.Word → F2 := d • 1 + ∑ j, β j • S.g.zero ω.X j

private theorem mover_self : ω.mover d β ω.X = d + ∑ j, β j := by simp [mover, S.g.zero_self]

/-- The shift applied to the seeds. -/
private def move : S.Maps := ⟨fun z => ω.mover d β z • ω.gap, smul_mem_mapsIn
  (add_mem (S.g.C.smul_mem d S.g.one_mem) (sum_mem fun j _ => S.g.C.smul_mem _ (S.g.zero_mem ω.X j))) ω.gap⟩

private theorem value_move (i : S.J × Fin E) :
    (fun z => value ω.v (ω.a₀.1 z) z i) + d • ω.change i + ∑ j, β j • (S.g.zero ω.X j * ω.change i) =
      fun z => value ω.v ((ω.a₀ + ω.move d β).1 z) z i := by
  funext z
  have : value ω.v (ω.a₀.1 z) z i + ω.mover d β z * ω.change i z =
      value ω.v (ω.a₀.1 z + ω.mover d β z • ω.gap) z i := by
    rcases F2.eq_zero_or_one (ω.mover d β z) with h | h <;> rw [h]
    · simp
    · rw [one_mul, one_smul, change, add_comm, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  simpa [move, mover, add_mul, add_assoc, Finset.sum_mul, mul_assoc] using this

/-- The coins that the encodings use at the seed with index b. -/
private def coinsAt (b : F2) : S.J → Fin E → F2 := if b = 0 then ω.r else ω.r₁

private theorem pin_move :
    pin S.g.one_mem ω.X (ω.seed (d + ∑ j, β j) (ω.coinsAt (d + ∑ j, β j))) (ω.a + ω.move d β) = ω.a₀ + ω.move d β := by
  have back (b : F2) : b • ω.gap + ω.seed b (ω.coinsAt b) = ω.seed 0 ω.r := by
    rcases F2.eq_zero_or_one b with rfl | rfl
    · simp [coinsAt]
    · simp [coinsAt, gap, add_assoc, LinearBits.add_self]
  refine Subtype.ext (funext fun z => ?_)
  have at_X : (ω.move d β).1 ω.X = (d + ∑ j, β j) • ω.gap := congrArg (· • ω.gap) (ω.mover_self d β)
  simp only [a₀, pin_apply, AddSubgroup.coe_add, Pi.add_apply, Pi.one_apply, one_smul, at_X, add_assoc, back]
  abel

end Coins

/-- Once the bits β are fixed, the seed at X is the one with index d + ∑ β. -/
theorem law_real (d : F2) (β : D → F2) :
    (law fun ω : S.Coins => (fun c => ω.N d c (β (S.g.own ω.X c)), ω.keys (S.G ω.Λ₀))) =
      law fun ω : S.Coins => ω.view (d + ∑ j, β j) (S.G ω.Λ₀) (S.G ω.Λ₁) := by
  have dealing : IsPart (fun ω : S.Coins => ω.σ) fun ω σ => { ω with σ := σ } := {}
  have seeds : IsPart (fun ω : S.Coins => (ω.r, ω.a)) fun ω p => { ω with r := p.1, a := p.2 } := {}
  trans law fun ω : S.Coins => (shares ω.σ (ω.a₀ + ω.move d β) ω.v, ω.keys (S.G ω.Λ₀))
  · refine dealing.law_congr fun ω => ?_
    have := law_pi_congr fun i => S.sh.switch _ ((fun z => value ω.v (ω.a₀.1 z) z i) + d • ω.change i) _
      (fun j => S.g.split ω.X j _ (ω.change_mem i) (ω.change_self i)) β
    simp only [Coins.value_move] at this
    exact law_comp_congr this fun N => (fun c i => N i c, ω.keys (S.G ω.Λ₀))
  · refine seeds.law_congr fun ω => ?_
    let b := d + ∑ j, β j
    have coins : (law fun r => Coins.coinsAt { ω with r := r } b) = unif (S.J → Fin E → F2) := by
      by_cases hb : b = 0
      · simpa only [Coins.coinsAt, hb, ite_true] using law_id
      · simp only [Coins.coinsAt, hb, ite_false]
        exact law_pi_unif (X := fun j => (S.code j).swap (ω.v j ω.χ, ω.Λ₀) (ω.v j (ω.χ + 1), ω.Λ₁)) fun j =>
          law_bijective (Equiv.bijective _)
    have both := law_pair_unif coins fun r => law_add_right (Coins.move { ω with r := r } d β)
    refine Eq.trans ?_ (law_comp both _)
    exact law_congr fun p => congrArg (fun a => (shares ω.σ a ω.v, ω.keys (S.G ω.Λ₀)))
      (Coins.pin_move { ω with r := p.1, a := p.2 } d β).symm

end Dealer

end Pke.Kdm
