import Vrf.Symmetric.Keys.Main
import Vrf.Nizk.Proof.Basic
import Vrf.Symmetric.Keys.Witness.Calls
import Vrf.Symmetric.Keys.Witness.Stages
import Vrf.Symmetric.Ideal.Witness.Sums
/-! # The premises of the binding theorems hold together -/
noncomputable section
namespace Vrf.Symmetric.Keys.Witness
open Classical Common Vrf.Core Qrom Fintype _root_.Vrf.Symmetric.Ideal.Witness
open Vrf.Math (F2 Bits)
variable {Q α : Type} {R : Q → Type}

/-- One query on the calls c, and then a or b by its result. -/
def naming (c : Fin 2 → Q) (φ : ∀ i, R (c i) → F2) (a b : α) : Prog Q R α := (fun p => if p then a else b) <$> sums c φ
abbrev Side : Bool → Type := fun _ => Bool
/-- An owner queries the hash for the first map at the seeds 0 and 1, and names one of two public keys. -/
def Owner {Z' : Type} {V' : Z' → Type} {K C A₁ A₂ : Type} {m₁ m₂ : ℕ} {one two} [Fintype C] [Nonempty C]
    (X : Expand ⟨Bits 128, K, C, A₁, A₂, Bits m₁, Bits m₂, one, two⟩ V') (φ : X.D₁ → F2) : Prop :=
  Counted all (Sum.elim Expand.counts fun _ => false) 1 1 1 0
    (show X.Run Side (List (Bits 128 × Bits m₁ × Bits m₂)) from naming (fun i => .inl (.inl (.first fun _ => i))) (fun _ => φ) [(0, 0, 0)] [(1, 0, 0)])
/-- Such owners meet the counts for the self-binding key, with maps from hashes or from the cipher. An owner with one
query on both directions of a 128-bit cipher, or with one classical call, meets the counts of the rows. -/
def OwnersMet : Prop := (∀ f, Owner ((selfBinding f).direct Side) (· 0 0) ∧
    Owner (V' := Two _ Side) (show Expand (selfBinding f) _ from ⟨Bits 256, Bits 256, stream counter rows, stream counter rows⟩) (· 0)) ∧
  let R := Two (fun _ : Bits 128 × Bool × Bits 128 => Bits 128) Side
  Counted all Sum.isLeft 1 1 1 0 (naming (R := R) (fun i => .inl (0, i = 0, 0)) (fun _ y => y 0) true false) ∧
    Law.Calls Sum.isLeft (.ask (.inl (0, true, 0)) fun y => .ret (y 0) : Prog _ R F2) 1
theorem owners_met : OwnersMet :=
  ⟨fun _ => ⟨((sums_holds ..).1 fun _ => rfl).map _, ((sums_holds ..).1 fun _ => rfl).map _⟩,
    ((sums_holds ..).1 fun _ => rfl).map _, le_rfl, fun _ => trivial⟩
abbrev Even128 := {x : Bits 128 // x 0 = 0}
/-- The salt of a position, its block and the neighbouring block. -/
def salt (p : Bits 128 × Even128) : Bits 128 := p.1
def block (p : Bits 128 × Even128) : Bits 128 := p.2.1
def beyond (p : Bits 128 × Even128) : Bits 128 := p.2.1 + Pi.single 0 1
/-- Row (a) at a 128-bit seed beside 128 bits of salt, on neighbouring blocks, with r = 1. -/
def RowAMet : Prop := card (Bits 128 × Even128) ≤ card (Bits 128) ^ 2 ∧ (∀ p, block p ≠ beyond p) ∧
  ∀ a x, {p | salt p = a ∧ (block p = x ∨ beyond p = x)}.ncard ≤ 1
def offsets (_ : Unit) (_ : Bits 127) (_ : Fin 2) : Bits 128 := 0
/-- Keyed calls: the AES mode under seed‖0 and seed‖1, with offsets zero, makes two calls with a crowd of 1 and meets the premise on sizes, and Ascon's
128-bit form makes one call. -/
def KeyedMet : Prop := let M := modeCalls (fun _ => tagged) offsets
  mean (.pure ()) M.crowd ≤ .ofReal 1 ∧ card M.K * card M.S * (card M.K).choose 5 * card (Bits 128) ^ card M.I ≤
    (card (Bits 128)).descFactorial 5 ^ card M.I ∧ card M.I = 2 ∧
  card (asconCalls fun (_ : Unit) (_ : Bits 128) => 0).I = 1
/-- The lift of the key is one to one, a field has 256 elements, and a keyed hash
on 128-bit keys is complete, makes one call and has inputs of share 2^-128. -/
def StagesMet : Prop := Function.Injective lift ∧
  (∃ _ : Fintype (GaloisField 2 8), card (GaloisField 2 8) = 256) ∧
  let S := keyedHash (Bits 128) (Bits 128) (Bits 128)
  S.Complete ∧ (∀ σ x, Law.Calls all (S.eval σ x) 1) ∧ Spread (unif (Bits 128)) (1 / 2 ^ 128)
theorem premises_met : RowAMet ∧ KeyedMet ∧ StagesMet := by
  refine ⟨⟨by rw [Fintype.card_prod, sq]; exact Nat.mul_le_mul_left _ (Fintype.card_subtype_le _), fun p e => by simpa [block, beyond] using congrFun e 0,
      fun _ x => (Set.ncard_le_one (Set.toFinite _)).2 fun p h p' h' => ?_⟩,
    ⟨mean_le _ fun w _ => by simpa using rowC_crowd _ w, five_le _ (by simp only [card_bits, Fintype.card_fin]; decide +kernel), rfl, rfl⟩,
    lift_inj,
    ⟨.ofFinite _, (@Nat.card_eq_fintype_card _ (.ofFinite _)).symm.trans (GaloisField.card 2 8 (by decide))⟩,
    (stagesClaim.2.2.2.2.2.1 ..).1, (stagesClaim.2.2.2.2.2.1 ..).2, fun a => by simp [unif]; norm_num⟩
  have a := p.2.2; have a' := p'.2.2
  refine Prod.ext (h.1.trans h'.1.symm) ?_
  rcases h.2 with e | e <;> rcases h'.2 with e' | e'
  · exact Subtype.ext (e.trans e'.symm)
  · simpa [a, a', block, beyond] using congrFun (e.trans e'.symm) 0
  · simpa [a, a', block, beyond] using congrFun (e.trans e'.symm) 0
  · exact Subtype.ext (add_right_cancel (e.trans e'.symm))
def seedBlock (_ : Unit) (s : Bits 128) : Bits 128 := s
/-- In each row some draw of the primitive and of the side makes a commitment ambiguous. -/
def Ambiguous : Prop := let Draw (κ X Ω : Type) := (κ → Equiv.Perm X) × Ω
  (∃ (u : Draw (Bits 128 × Bits 128) (Bits 128) Unit) (c : (Bits 128 × Even128) × Bits 128 × Bits 128), Twice fun k : Bits 128 =>
    u.1 (Function.Embedding.refl _ (salt c.1, k)) (block c.1) = c.2.1 ∧ u.1 (Function.Embedding.refl _ (salt c.1, k)) (beyond c.1) = c.2.2) ∧
  (∃ (u : Draw _ _ Unit) (c : _), (modeCalls (fun _ => tagged) offsets).amb u.1 u.2 c) ∧ (∃ (u : Draw _ _ Unit) (c : _), sumKey seedBlock u.1 u.2 c) ∧
  (∃ (u : Draw _ _ Unit) (c : Bits 127 × (Fin 2 → Bits 128)),
    modeKey u.1 (fun i => Fin.snoc (α := fun _ => F2) c.1 (i : F2)) (offsets u.2 c.1) c.2) ∧
  ∃ (u : Draw _ _ ((Bits 128 → Ascon.State F2) × Unit)) (c : Bits 128 × Ascon.State F2), asconKey u.1 (u.2.1 c.1) c.2
theorem ambiguous : Ambiguous := by
  obtain ⟨k, k', ne, -⟩ := twice_all (n := 127)
  obtain ⟨P, y, h⟩ := ascon_reached 0
  exact ⟨⟨(1, ()), ((0, ⟨0, rfl⟩), 0, beyond (0, ⟨0, rfl⟩)), k, k', ne, ⟨rfl, rfl⟩, rfl, rfl⟩, ⟨(fun _ => 1, ()), (0, 0), (rowC_amb ..).2 (mode_id ..)⟩,
    ⟨(_, ()), _, sum_reached seedBlock 0⟩, ⟨(_, ()), (0, 0), mode_id ..⟩, (P, 0, ()), (0, y), h⟩
/-- At ε = 1 each key in two stages binds, and each commitment and each key under hashed cipher keys is hard, so the lower bounds on broken keys have a case.
An owner with one query on the cipher's hashed keys and offsets meets the count of those games. -/
def AtOne : Prop := (∀ (Ω Z' : Type) (V' : Z' → Type) (T : Stages) (X : Expand T V') (τ : PMF Ω) tab, X.Binds τ tab 1) ∧
  (∀ (U Ω Z C : Type) (V : Z → Type) (μ : PMF U) (t : U → Table V) (τ : PMF Ω) (amb : U → Ω → C → Prop), Even μ t τ amb 1 1) ∧
  (∀ key, HashedHard key 1 ∧ ∀ H, HashedClassical key H fun _ => 1) ∧
  Counted all (Sum.elim all Sum.isLeft) 1 1 1 0 (naming
    (R := Two (fun _ : Bits 128 × Bool × Bits 128 => Bits 128) (Two (fun _ : Bits 128 × Fin 2 => Bits 128 × Bits 128) Side))
    (fun i => .inr (.inl (0, i))) (fun _ y => y.1 0) ((0, 0) : Bits 128 × (Fin 2 → Bits 128)) (1, 0))
/-- Owners with one query, on both directions of a cipher under a salt and a seed or of a permutation on 320 bits, or on a leaf hash
from 128 to 256 bits, meet the counts of rows (a), (d) and (b). A leaf has a second seed at some table. -/
def RowOwners : Prop :=
  Counted all Sum.isLeft 1 1 1 0 (naming (R := Two (fun _ : (Bits 128 × Bits 128) × Bool × Bits 128 => Bits 128) Side)
    (fun i => .inl (0, i = 0, 0)) (fun _ y => y 0) true false) ∧
  Counted all Sum.isLeft 1 1 1 0 (naming (R := Two (fun _ : Bool × Ascon.State F2 => Ascon.State F2) Side)
    (fun i => .inl (i = 0, 0)) (fun _ y => y 0 0) true false) ∧
  Counted all Sum.isLeft 1 1 1 0 (naming (R := Two (fun _ : Fin 2 × Bits 128 => Bits 256) Side)
    (fun i => .inl (i, 0)) (fun _ y => y 0) true false) ∧
  ∃ (H : Fin 2 × Bits 128 → Bits 256) (c : Fin 2 × Bits 128) (k : _), k ≠ c.2 ∧ H (c.1, k) = H c
theorem rowOwners : RowOwners :=
  ⟨((sums_holds ..).1 fun _ => rfl).map _, ((sums_holds ..).1 fun _ => rfl).map _, ((sums_holds ..).1 fun _ => rfl).map _, 0, 0, 1, one_ne_zero, rfl⟩
theorem one_le_work (a d : ℝ) {n : ℕ} (h : 1 ≤ n) : 1 ≤ work a d n * 1 := by
  have : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast h)
  rw [mul_one, work]; exact one_le_pow₀ (this.trans (le_add_of_nonneg_right (by positivity)))
theorem evenOne (U Ω Z C : Type) (V : Z → Type) (μ : PMF U) (t : U → Table V) (τ : PMF Ω) (amb : U → Ω → C → Prop) : Even μ t τ amb 1 1 :=
  fun _ _ _ tab names m few => by
    intro win
    have i (u y) : ind (win u y) ≤ m := by
      unfold ind; split
      · obtain ⟨c, h, -⟩ : win u y := ‹_›
        exact_mod_cast (Finset.card_pos.2 ⟨c, h⟩).trans_le (few ..)
      · simp
    refine ⟨fun p j q d h _ => ?_, mean_le _ fun _ _ => le_rfl, ⟨Unit, fun _ _ => 1, fun w _ => w, fun w _ => win w⟩, fun w y h => ?_,
      fun _ _ => by simp [Planting.load, ind], fun _ _ => by simp [Planting.load, ind],
      mean_le _ fun u _ => iSup_le fun y => by simpa [Planting.heap] using i u y⟩
    · rcases m with _ | m
      · refine (ENNReal.toReal_le_of_le_ofReal le_rfl (mean_le _ fun u _ => mean_le _ fun y _ => by simpa using i u y)).trans (by unfold work; positivity)
      · exact (ENNReal.toReal_le_of_le_ofReal zero_le_one (mean_le _ fun _ _ => mean_le _ fun _ _ => by unfold ind; split <;> simp)).trans
          (one_le_work _ _ (by omega))
    · exact le_trans (by simp [ind, h]) (ENNReal.le_tsum (w, ()))
theorem atOne : AtOne := by
  have w {Ω Z β : Type} {V : Z → Type} (τ : PMF Ω) (tab : Ω → Table V) (p : Prog Z V β) (win) : wins τ tab p win ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (mean_le _ fun _ _ => mean_le _ fun _ _ => by unfold ind; split <;> simp)
  refine ⟨fun _ _ _ _ X τ tab G RG ρ p m j q d h _ => ?_, evenOne, fun _ => ⟨fun _ _ _ _ _ _ _ _ _ _ _ => (w ..).trans (one_le_work _ _ (by omega)),
    fun _ _ _ _ _ _ _ _ _ _ => w ..⟩, ((sums_holds ..).1 fun _ => rfl).map _⟩
  rcases m with _ | m
  · exact (Nizk.pr_zero _ (Hop.leaves_bind (Hop.leaves_true _) fun _ _ => show Leaves Not (pure False) from not_false)).trans_le (by unfold work; positivity)
  · exact (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one ..)).trans (one_le_work _ _ (by omega))
/-! The theorems apply to these owners and premises. -/
example : True := by
  have := fun f τ tab ρ => Top.theoremA.2 f Unit _ Side τ tab Bool Side ρ _ 1 _ _ _ _ (owners_met.1 f).1
  have := fun f τ tab ρ => Top.theoremACounter f Unit _ Side τ tab Bool Side ρ _ 1 _ _ _ _ (owners_met.1 f).2
  obtain ⟨⟨a, b, c⟩, ⟨d, e, f, g⟩, -, -, l, m, n⟩ := premises_met
  have := (Top.rowA Unit _ _ _ _ _ (.pure ()) (.refl _) salt block beyond 1 le_rfl a b le_rfl c _ _ Side (fun _ => id) (fun _ y => {((0, ⟨0, rfl⟩), 0, if y then 0 else 1)}) 1
    (by simp)).1 _ _ _ _ _ rowOwners.1
  have := ((Top.rowB Unit _ _ _ (.pure ())).2 (by simp) (by simp) _ _ Side (fun _ => id) (fun _ y => {(0, if y then 0 else 1)}) 1 (by simp)).1
    _ _ _ _ _ rowOwners.2.2.1
  have := ((Top.rowD Unit (.pure ())).1.choose_spec _ _ Side (fun _ => id) (fun _ y => {(0, if y then 0 else 1)}) 1 (by simp)).1
    _ _ _ _ _ rowOwners.2.1
  have := ((Top.rowC Unit (.pure ()) offsets).1 _ _ Side (fun _ => id) (fun _ y => {(0, if y then 0 else 1)}) 1 (by simp)).1
    _ _ _ _ _ owners_met.2.1
  have := (Top.sumKey Unit _ (.pure ()) seedBlock).2 _ _ Side (fun _ => id) (fun _ y => (0, 0, fun _ => y)) _ _ (by norm_num) owners_met.2.2
  have := Top.keyedCalls.1 _ _ _ _ _ 1 le_rfl d (by simp only [card_bits, Fintype.card_fin] at e ⊢; exact e)
  have := (Top.keyedCalls.2 _ _ _ _ _).2 f 1 zero_le_one d
  have := (Top.keyedCalls.2 _ _ _ (asconCalls fun (_ : Unit) (_ : Bits 128) => 0) (.pure ())).1 g
  have := Top.twoCalls _ _ _ l 4096
  have := fun g σ y => this.2.2 g σ y _ (1 / 10) _ (by norm_num) (by norm_num) n
  have := Top.modeHashed.1 Unit _ Side (.pure ()) (fun _ => id) _ _ _ _ _ atOne.2.2.2
  trivial
end Vrf.Symmetric.Keys.Witness
