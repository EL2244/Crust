import LpnToLwe.Circuits.Rounds
import LpnToLwe.Garbling.Garble
import LpnToLwe.Generator.Definition

/-!
# Counting the cost of instances that are built from one another

Length, noise level and weight obey the same recurrences, so we treat them as one triple. Section 15 fixes a pad
distribution, a generator and a first shared instance. The cost of everything that it builds is a multiple of one unit,
the cost of computing and removing one key, and so a single number, its *price*, describes it.
-/

noncomputable section
namespace LpnToLwe
open Complexity Finset

/-- A length, a noise level and a weight. -/
abbrev Cost : Type := ℕ × ℝ × ℕ∞

variable {Q : ℕ} [NeZero Q] {ι X Y In O : Type} [Fintype ι] [Fintype In] [Fintype O] {S : ℕ} {ε δ : ℝ}
  {pub : Set (Y → F2)} {wire : In → Y → Prop} {out : O → Y → ZMod Q} {gs gs' : List (Gate Y)}

/-- The garbled circuit has at most this length, noise level and weight. -/
structure Garbling.Within (G : Garbling Q ι S δ pub wire out) (c : Cost) : Prop where
  length : Fintype.card G.Col ≤ c.1
  noise : ∀ y, NoiseLevel c.2.1 (G.coins.map (G.error · y))
  weight : ∀ y, ∀ ω ∈ G.coins.support, weight (G.secret ω y) ≤ c.2.2

open Classical in
/-- What a gate with an instance of cost `c` contributes at the input `y`. -/
def Gate.charge (g : Gate Y) (c : Cost) (y : Y) : Cost := (1 + c.1, if g.Active y then (c.2.1, 1 + c.2.2) else 0)

theorem Cost.sum_map (f : X → Cost) (l : List X) : (l.map f).sum =
    ((l.map fun x => (f x).1).sum, (l.map fun x => (f x).2.1).sum, (l.map fun x => (f x).2.2).sum) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, List.sum_cons, ih]; rfl

omit [NeZero Q] [Fintype ι] in
theorem NoiseLevel.sum_map {l : List X} {η : X → ℝ} {e : X → Law (ι → ZMod Q)} (h : ∀ x ∈ l, NoiseLevel (η x) (e x)) :
    NoiseLevel (l.map η).sum (l.map e).sum := by
  induction l with
  | nil => exact .zero
  | cons x l ih =>
    rw [List.forall_mem_cons] at h
    simpa only [List.map_cons, List.sum_cons] using h.1.add (ih h.2)

/-- A gate that is not active has no failing checks, and so adds no noise. -/
theorem SharedInstance.Meets.noise_charge {I : SharedInstance Q ι} {c : Cost} {h j : ℕ} {g : Gate Y}
    (meets : I.Meets S ε h j c.1 c.2.1 c.2.2) (fits : g.Fits h j) (y : Y) :
    NoiseLevel (g.charge c y).2.1 (I.error (I.paired (g.fails y))) := by
  by_cases active : g.Active y
  · simpa only [Gate.charge, active, ite_true] using meets.noise _ ((I.card_paired_le _).trans (fits.2 y))
  · simpa [Gate.charge, active, not_nonempty_iff_eq_empty.1 (not_or.1 active).2, SharedInstance.error, zero_law]
      using NoiseLevel.zero

/-- The cost of a garbled circuit is the sum of the contributions of its gates. -/
theorem garble_within [Inhabited Y] (hε : 0 ≤ ε) (circuit : IsCircuit pub (forms (ZMod Q) (Set.range wire)) gs)
    (hout : ∀ o, out o ∈ extend (forms (ZMod Q) (Set.range wire)) gs) (cost : Gate Y → Cost) {c : Cost}
    (fits : ∀ g ∈ gs, ∃ h j, g.Fits h j ∧ HasInstance Q ι S ε h j (cost g).1 (cost g).2.1 (cost g).2.2)
    (total : ∀ y, (gs.map fun g => g.charge (cost g) y).sum ≤ c) :
    ∃ G : Garbling Q ι S (c.1 * ε) pub wire out, G.Within c := by
  have : Nonempty (SharedInstance Q ι) := ⟨⟨Unit, Unit, 0⟩⟩
  choose! h j fit I meets using fits
  obtain ⟨G, length, error, weight⟩ := garble (S := S) circuit hout I (fun g => (cost g).1 * ε) (fun g => (cost g).2.2)
    fun g hg => ⟨j g, (fit g hg).mono (meets g hg).shares le_rfl, (meets g hg).secure, (meets g hg).weight⟩
  simp only [Cost.sum_map] at total
  have advantage : (gs.map fun g => (cost g).1 * ε).sum ≤ c.1 * ε := by
    have : (gs.map fun g => (cost g).1).sum ≤ c.1 :=
      (List.sum_le_sum fun g _ => Nat.le_add_left _ 1).trans (total default).1
    rw [List.sum_map_mul_right]
    exact mul_le_mul_of_nonneg_right (by simpa [Function.comp_def] using Nat.cast_le (α := ℝ).2 this) hε
  have noise (y) : NoiseLevel c.2.1 (G.coins.map (G.error · y)) := by
    rw [error]
    exact (NoiseLevel.sum_map fun g hg => (meets g hg).noise_charge (fit g hg) y).mono (total y).2.1
  refine ⟨{ G with hides := fun y P => AffIndist.le (G.hides y P) advantage }, ?_, noise, fun y ω hω => ?_⟩
  · exact length.trans_le <|
      (List.sum_le_sum fun g hg => Nat.add_le_add_left (meets g hg).length 1).trans (total default).1
  · refine (weight y ω hω).trans (le_trans (List.sum_le_sum fun g _ => ?_) (total y).2.2)
    by_cases active : g.Active y <;> simp [Gate.charge, active]

variable (Q ι S ε) in
/-- The standing hypotheses of Section 15: a pad distribution, a generator, and the instance that garbles the programs
of the generator. -/
structure Kit where
  {d b outputs space time h j L : ℕ}
  {padNoise η : ℝ}
  {γ : ℕ∞}
  pad : HasPad Q ι S ε d b padNoise
  generator : HasGenerator S ε outputs b space time
  base : HasInstance Q ι S ε h j L η γ
  (ε_nonneg : 0 ≤ ε) (η_nonneg : 0 ≤ η) (padNoise_nonneg : 0 ≤ padNoise)
  (d_pos : 1 ≤ d) (L_pos : 1 ≤ L) (γ_pos : 1 ≤ γ)
  (symbol_le : b ≤ space) (long : 16 ≤ space)

namespace Kit
variable (K : Kit Q ι S ε) {h h' j m n : ℕ} {g : Gate Y}

/-- The unit of cost. -/
def unit : Cost := (K.d * 2 ^ K.b * K.L, K.d * K.η + K.padNoise, K.d * K.γ)

/-- There is a secure `(h, j)`-shared instance of the given price. -/
def Has (h j price : ℕ) : Prop :=
  HasInstance Q ι S ε h j (price • K.unit).1 (price • K.unit).2.1 (price • K.unit).2.2

theorem base_le_unit : (K.L, K.η, K.γ) ≤ K.unit :=
  ⟨Nat.le_mul_of_pos_left _ (Nat.mul_pos K.d_pos (Nat.two_pow_pos _)),
    le_add_of_le_of_nonneg (le_mul_of_one_le_left K.η_nonneg (Nat.one_le_cast.2 K.d_pos)) K.padNoise_nonneg,
    le_mul_of_one_le_left' (Nat.one_le_cast.2 K.d_pos)⟩

theorem wire_le_unit : (1, 0, 1) ≤ K.unit := le_trans ⟨K.L_pos, K.η_nonneg, K.γ_pos⟩ K.base_le_unit

theorem unit_nonneg : 0 ≤ K.unit := le_trans (b := (1, 0, 1)) ⟨zero_le_one, le_rfl, zero_le_one⟩ K.wire_le_unit

theorem has_base : K.Has K.h K.j 1 := by
  rw [Has, one_nsmul]
  exact K.base.mono K.ε_nonneg le_rfl K.base_le_unit.1 K.base_le_unit.2.1 K.base_le_unit.2.2

variable {K} in
theorem Has.mono (has : K.Has h j m) (hh : h ≤ h') (hm : m ≤ n) : K.Has h' j n :=
  have le := nsmul_le_nsmul_left K.unit_nonneg hm
  HasInstance.mono has K.ε_nonneg hh le.1 le.2.1 le.2.2

/-- Some instance of the given price fits the gate. -/
def Garbles (g : Gate Y) (price : ℕ) : Prop := ∃ h j, g.Fits h j ∧ K.Has h j price

/-- The least price of such an instance. -/
def price (g : Gate Y) : ℕ := sInf {n | K.Garbles g n}

variable {K} in
theorem Garbles.price (h : K.Garbles g n) : K.Garbles g (K.price g) ∧ K.price g ≤ n :=
  ⟨Nat.sInf_mem (s := {n | K.Garbles g n}) ⟨n, h⟩, Nat.sInf_le h⟩

/-- A gate costs as much as the cheapest instance that fits it, and two units more. -/
def pricing : Pricing Y where
  Costs gs n := (∀ g ∈ gs, K.Garbles g (K.price g)) ∧ (gs.map (K.price · + 2)).sum ≤ n
  nil := by simp
  append a b :=
    ⟨List.forall_mem_append.2 ⟨a.1, b.1⟩, by rw [List.map_append, List.sum_append]; exact add_le_add a.2 b.2⟩

variable {K}

theorem Has.costs (has : K.Has h j n) (fits : ∀ g ∈ gs, g.Fits h j) : K.pricing.Costs gs (gs.length * (n + 2)) :=
  have each (g) (hg : g ∈ gs) := Garbles.price ⟨h, j, fits g hg, has⟩
  ⟨fun g hg => (each g hg).1, (List.sum_le_sum fun g hg => Nat.add_le_add_right (each g hg).2 2).trans (by simp)⟩

theorem costs_copy (costs : K.pricing.Costs gs n) (π : X → Prop) (σ : X → Y) :
    K.pricing.Costs (gs.map (.copy π σ)) n :=
  have each (g) (hg : g ∈ gs) := Garbles.price (g := g.copy π σ) <|
    let ⟨h, j, fits, has⟩ := costs.1 g hg
    ⟨h, j, fits.copy, has⟩
  ⟨List.forall_mem_map.2 fun g hg => (each g hg).1, by
    rw [List.map_map]; exact (List.sum_le_sum fun g hg => Nat.add_le_add_right (each g hg).2 2).trans costs.2⟩

/-! ## Garbling at a price -/

variable (K) in
open Classical in
/-- The cost of the instance that garbles a gate. We take the first instance if it fits, and else the cheapest. -/
def cost (g : Gate Y) : Cost := if g.Fits K.h K.j then (K.L, K.η, K.γ) else K.price g • K.unit

theorem charge_le (g : Gate Y) (y : Y) : g.charge (K.cost g) y ≤ (K.price g + 2) • K.unit := by
  have le : K.cost g ≤ (K.price g + 1) • K.unit := by
    rw [succ_nsmul, cost]
    split_ifs
    exacts [le_add_of_nonneg_of_le (nsmul_nonneg K.unit_nonneg _) K.base_le_unit, le_add_of_nonneg_right K.unit_nonneg]
  have := (add_le_add K.wire_le_unit le).trans_eq (succ_nsmul' _ _).symm
  by_cases active : g.Active y <;> simp only [Gate.charge, active, ite_true, ite_false]
  exacts [⟨this.1, (zero_add _).ge.trans this.2.1, this.2.2⟩, ⟨this.1, (nsmul_nonneg K.unit_nonneg _).2⟩]

/-- Gates cost no more than their price says. -/
theorem sum_charge_le (costs : K.pricing.Costs gs m) (y : Y) :
    (gs.map fun g => g.charge (K.cost g) y).sum ≤ m • K.unit := by
  refine le_trans ?_ (nsmul_le_nsmul_left K.unit_nonneg costs.2)
  rw [List.sum_smul, List.map_map]
  exact List.sum_le_sum fun g _ => charge_le g y

variable {B : Type} [DecidableEq B] {ρ : Reader (ZMod Q) B}

/-- The rounds that compute a key have `2 ^ b` times as many gates as are active. So the factor `2 ^ b` enters the
length, but not the noise level or the weight. -/
theorem sum_charge_le_of_rounds (rounds : ρ.Rounds K.h K.j (8 * 2 ^ K.b) (K.d * n) gs) (y : Y) :
    (gs.map fun g => g.charge (K.cost g) y).sum ≤ (16 * n * ρ.size) • K.unit := by
  have sum (l : List (Gate Y)) (fits : ∀ g ∈ l, g.Fits K.h K.j) :
      (l.map fun g => g.charge (K.cost g) y).sum = (l.length * (1 + K.L), activeCount l y • (K.η, 1 + K.γ)) := by
    induction l with
    | nil => simp [activeCount, Prod.mk_zero_zero]
    | cons g l ih =>
      rw [List.forall_mem_cons] at fits
      rw [List.map_cons, List.sum_cons, ih fits.2, add_comm]
      by_cases active : g.Active y <;> simp [Gate.charge, cost, fits.1, activeCount, active, add_mul, add_add_add_comm]
  have hη := K.η_nonneg
  have hγ := K.γ_pos
  have active : activeCount gs y * 2 ≤ 16 * n * ρ.size * K.d := by nlinarith only [rounds.active y]
  rw [sum gs rounds.fits]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [unit, Prod.smul_mk] <;> simp only [nsmul_eq_mul, Nat.cast_id]
  · exact (Nat.mul_le_mul rounds.length (Nat.add_le_add_right K.L_pos _)).trans_eq (by ring)
  · calc _ ≤ ((16 * n * ρ.size * K.d : ℕ) : ℝ) * K.η := by gcongr; omega
      _ ≤ _ := by rw [Nat.cast_mul _ K.d, mul_assoc]; gcongr; linarith [K.padNoise_nonneg]
  · calc _ ≤ (activeCount gs y : ℕ∞) * (K.γ + K.γ) := by gcongr
      _ = (activeCount gs y * 2 : ℕ) * K.γ := by push_cast; ring
      _ ≤ (16 * n * ρ.size * K.d : ℕ) * K.γ := by gcongr
      _ = _ := by rw [Nat.cast_mul _ K.d, mul_assoc]

/-- Garble some gates at their prices, and then `n` rounds for each symbol of a key with the first instance. -/
theorem garble [Inhabited Y] (circuit : IsCircuit pub (forms (ZMod Q) (Set.range wire)) (gs ++ gs'))
    (hout : ∀ o, out o ∈ extend (forms (ZMod Q) (Set.range wire)) (gs ++ gs')) (costs : K.pricing.Costs gs m)
    (rounds : ρ.Rounds K.h K.j (8 * 2 ^ K.b) (K.d * n) gs') {total : ℕ} (le : m + 16 * n * ρ.size ≤ total) :
    ∃ G : Garbling Q ι S ((total • K.unit).1 * ε) pub wire out, G.Within (total • K.unit) := by
  refine garble_within K.ε_nonneg circuit hout K.cost (fun g hg => ?_) fun y => ?_
  · by_cases fits : g.Fits K.h K.j <;> simp only [cost, fits, ite_true, ite_false]
    · exact ⟨_, _, fits, K.base⟩
    · exact costs.1 g ((List.mem_append.1 hg).resolve_right (mt (rounds.fits g) fits))
  · refine le_trans ?_ (nsmul_le_nsmul_left K.unit_nonneg le)
    rw [List.map_append, List.sum_append, add_nsmul]
    exact add_le_add (sum_charge_le costs y) (sum_charge_le_of_rounds rounds y)

end Kit
end LpnToLwe
