import RandomWiring.Network.Injection
import RandomWiring.Plaintexts.Layout

/-!
# The plaintexts for the upper gadget

Sections 13.2 and 13.3. Each plaintext starts from one of a few *base plaintexts*. At level `L` it adds two words at the
injection wires of one node, and steers the side wires. The values of the upper target on these plaintexts give the
first round key.
-/

noncomputable section
namespace RandomWiring
open Complexity Cryptography Network Finset

/-- For one node of the first round: the words at its inputs, and the two injected words. -/
abbrev Query (F : Type) (a : ℕ) : Type := (Fin a → F) × F × F

/-- A base plaintext is named by a colour and by the words at the inputs of the nodes of that colour. -/
abbrev BaseIndex (F : Type) (a : ℕ) (P : Windows) : Type := Fin (a ^ P.J) × (Fin a → F)

/-- The size of a table that takes a word for each element of `Q`, and returns one word. -/
def tableSize (F Q : Type) [Words F] [Fintype Q] [DecidableEq Q] : ℕ := Fintype.card (Q → F) * (len (Q → F) + 2 * len F)

variable {F : Type} [Words F] {a h : ℕ}

/-- If each word of a state depends on only a few words of the input, then one table for each word computes it. -/
theorem hasCirc_tables {Q ι : Type} [Fintype Q] [DecidableEq Q] [Finite ι] (table : Position a h → (Q → F) → F)
    (reads : Position a h → Q → ι) :
    HasCirc (fun (x : ι → F) u => table u fun q => x (reads u q)) (h * a * tableSize F Q) := by
  have word (u) : HasCirc (fun x : ι → F => table u fun q => x (reads u q)) (tableSize F Q) :=
    (HasCirc.table (table u)).comp_proj (.pi fun _ => .apply _)
  simpa using HasCirc.pi_const word

namespace Layout
variable {μ : ℕ} {N : Network F a h} {P : Windows} {U₁ U₂ : Bottom a h} {reserved : Finset (Position a h)}
  (Y : Layout N.W P U₁ U₂ reserved)

/-- The plaintext with the given words at the inputs of each node of the given colour, and zeros elsewhere. -/
def raw (β : BaseIndex F a P) : State F a h := fun v => if Y.colour (N.W.symm v).1 = β.1 then β.2 (N.W.symm v).2 else 0

/-- Base plaintexts may differ from these at the reserved words. -/
def IsBase (base : BaseIndex F a P → State F a h) : Prop := ∀ β v, v ∉ reserved → base β v = Y.raw β v

def baseIndex (q : Fin h × Query F a) : BaseIndex F a P := (Y.colour q.1, q.2.1)

/-- The two words that are injected at level `L`. -/
def difference (q : Fin h × Query F a) : State F a h :=
  if q.1 ∈ Y.unusable then 0 else Pi.single (Y.injection q.1 false) q.2.2.1 + Pi.single (Y.injection q.1 true) q.2.2.2

section
variable (κ : RoundKeys F a h) (base : BaseIndex F a P → State F a h)

/-- The values `V₂` of the upper target. -/
def upperValues (q : Fin h × Query F a) : F :=
  N.rounds κ P.L (P.ℓ₂ - P.L) (N.encrypt κ P.L (base (Y.baseIndex q)) + Y.difference q) U₂.target

/-- The tables that steer the upper side wires, one for each base plaintext. -/
def upperTables (β : BaseIndex F a P) : U₂.sides → F → F := Y.controls.table κ P.L (N.encrypt κ P.L (base β))

/-- The second family `x₂` of plaintexts. -/
def secondFamily (tables : BaseIndex F a P → U₂.sides → F → F) (fault : Fault F a h μ) (q : Fin h × Query F a) (b : F)
    (p : Str μ) : State F a h :=
  N.inject κ P.L (base (Y.baseIndex q)) (Y.difference q + Y.controls.steer (tables (Y.baseIndex q)) (fault.side b p))

end

/-- The wires whose key words are part of the advice: those below the upper controls, and the inputs of unusable
nodes. -/
def guessedWires : Finset (ℕ × Position a h) :=
  (univ.biUnion fun v => N.W.cone P.L (Y.controls.control v)) ∪
    (Y.unusable ×ˢ (univ : Finset (Fin a))).image fun v => (0, N.W v)

theorem card_guessedWires_le (two_le : 2 ≤ a) :
    Y.guessedWires.card ≤ U₂.wires.card * (2 * a ^ P.L) + Y.unusable.card * a := by
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_image_le.trans (by simp)))
  refine (card_biUnion_le_card_mul _ _ _ fun v _ => N.W.card_cone_le two_le _ _).trans (Nat.mul_le_mul_right _ ?_)
  rw [card_univ, Fintype.card_coe]
  exact card_erase_le

variable {κ κ' : RoundKeys F a h} {base : BaseIndex F a P → State F a h}
  {tables : BaseIndex F a P → U₂.sides → F → F} {fault : Fault F a h μ} {q : Fin h × Query F a} {v : Position a h}

theorem exists_of_difference_ne_zero (ne : Y.difference q v ≠ 0) : q.1 ∉ Y.unusable ∧ ∃ b, v = Y.injection q.1 b := by
  have usable : q.1 ∉ Y.unusable := fun mem => ne (by simp [difference, mem])
  refine ⟨usable, by_contra fun missed => ne ?_⟩
  simp [difference, usable, not_exists.1 missed]

/-- At level `L`, a plaintext differs from its base only at two injection wires and at the upper controls. -/
theorem injection_or_control {table : U₂.sides → F → F} {side : State F a h}
    (ne : (Y.difference q + Y.controls.steer table side) v ≠ 0) :
    (q.1 ∉ Y.unusable ∧ ∃ b, v = Y.injection q.1 b) ∨ ∃ s, Y.controls.control s = v := by
  by_cases zero : Y.difference q v = 0
  · exact .inr (Y.controls.exists_of_steer_ne_zero (tb := table) (Y := side) (by simpa [zero] using ne))
  · exact .inl (Y.exists_of_difference_ne_zero zero)

/-- The second family tests the values of the upper target. -/
theorem secondFamily_tests {r e : ℕ} (mds : IsMDS N.M) (ordered : P.Ordered r) (faults : Faults N r P.ℓ₂ P.H₂ μ e U₂)
    (κ : RoundKeys F a h) (base : BaseIndex F a P → State F a h) :
    Tests e (cipherDepth F a r) (N.encrypt κ r) (fun ψ => N.encrypt (κ + (faults.fault κ).Δ ψ) r)
      (Y.secondFamily κ base (Y.upperTables κ base) (faults.fault κ)) (Y.upperValues κ base) := by
  obtain ⟨-, L_le, J_le, lower_lt, upper_le⟩ := ordered
  refine faults.tests (ℓ₀ := P.L) mds Y.controls (by omega) (by omega)
    (s := fun q => N.encrypt κ P.L (base (Y.baseIndex q))) (fun q v side u below => ?_)
    fun q b p => (encrypt_inject mds).trans (add_assoc _ _ _).symm
  suffices Y.difference q u = 0 by simp [this]
  by_contra ne
  obtain ⟨usable, b, rfl⟩ := Y.exists_of_difference_ne_zero ne
  exact (Y.isInjection _ usable b).1.not_below_side side below

/-- To compute a plaintext, one needs only the key words below its injection wires and below the upper controls. -/
theorem secondFamily_congr (mds : IsMDS N.M) (guessed : AgreeOn Y.guessedWires κ κ')
    (injections : q.1 ∉ Y.unusable → ∀ b, AgreeOn (N.W.cone P.L (Y.injection q.1 b)) κ κ') :
    Y.secondFamily κ base tables fault q = Y.secondFamily κ' base tables fault q := by
  funext b p
  refine inject_congr mds fun v ne => ?_
  obtain ⟨usable, b, rfl⟩ | ⟨s, rfl⟩ := Y.injection_or_control ne
  · exact injections usable b
  · exact agreeOn_biUnion.1 (agreeOn_union.1 guessed).1 s (mem_univ _)

/-- Every plaintext word below an injection wire is a control of the lower target. -/
theorem isControl_of_below (L_pos : 0 < P.L) {ν : Fin h} (usable : ν ∉ Y.unusable) {b : Bool} {u : Position a h}
    (below : N.W.Below P.L u (Y.injection ν b)) : N.W.IsControl P.ℓ₁ U₁.wires u U₁.target :=
  let ⟨_, _, controls⟩ := (Y.isInjection ν usable b).2
  controls u (below.of_same_column L_pos rfl)

/-- Below the lower side wires a plaintext agrees with its base, even if it is computed from wrong key words. -/
theorem secondFamily_apply (mds : IsMDS N.M) (side : v ∈ U₁.sides) {u : Position a h} (below : N.W.Below P.ℓ₁ u v)
    (L_pos : 0 < P.L) (b : F) (p : Str μ) : Y.secondFamily κ base tables fault q b p u = base (Y.baseIndex q) u := by
  refine inject_apply mds fun w ne under => ?_
  obtain ⟨usable, b, rfl⟩ | ⟨s, rfl⟩ := Y.injection_or_control ne
  · exact (Y.isControl_of_below L_pos usable under).not_below_side side below
  · exact Y.controls_clear s u under v (mem_of_mem_erase side) below

/-! ## Decoding the first round key -/

/-- The word of the first round key at `u`. For an input of a usable node, it is read off any round keys that explain
the values of the target for that node. Otherwise it comes from the advice. -/
def keyWord (advice : RoundKeys F a h) (u : Position a h) (values : Query F a → F) : F :=
  if (N.W.symm u).1 ∈ Y.unusable then advice 0 u else
    Classical.epsilon (fun κ : RoundKeys F a h =>
      ∃ base, Y.IsBase base ∧ ∀ q, Y.upperValues κ base ((N.W.symm u).1, q) = values q) 0 u

/-- The decoder `D₂`. -/
def firstKey (advice : RoundKeys F a h) (V : Fin h × Query F a → F) : State F a h :=
  fun u => Y.keyWord advice u fun q => V ((N.W.symm u).1, q)

/-- Each word of the key is looked up in a table of constant size. -/
theorem hasCirc_firstKey (advice : RoundKeys F a h) : HasCirc (Y.firstKey advice) (h * a * tableSize F (Query F a)) :=
  hasCirc_tables (Y.keyWord advice) fun u q => ((N.W.symm u).1, q)

theorem firstKey_congr (guessed : AgreeOn Y.guessedWires κ κ') : Y.firstKey κ = Y.firstKey κ' := by
  funext V u
  by_cases mem : (N.W.symm u).1 ∈ Y.unusable
  · simpa only [firstKey, keyWord, ite_eq_left mem] using
      (agreeOn_union.1 guessed).2 (0, u) (mem_image.2 ⟨N.W.symm u, mem_product.2 ⟨mem, mem_univ _⟩, by simp⟩)
  · simp only [firstKey, keyWord, ite_eq_right mem]

theorem IsBase.isolates {Y : Layout N.W P U₁ U₂ reserved} (isBase : Y.IsBase base) {ν : Fin h}
    (usable : ν ∉ Y.unusable) : N.W.Isolates P.J (Y.wire ν) ν fun z => base (Y.colour ν, z) := fun z v below =>
  (isBase _ v fun mem => Y.wire_clear ν usable v mem below).trans
    (if_congr ⟨Y.alone ν v below, congrArg Y.colour⟩ rfl rfl)

/-- The values of the upper target give the first round key. -/
theorem firstKey_upperValues (adm : Admissible N.S N.M) (isBase : Y.IsBase base) :
    Y.firstKey κ (Y.upperValues κ base) = κ 0 := by
  funext u
  obtain ⟨⟨ν, j⟩, rfl⟩ := N.W.surjective u
  simp only [firstKey, keyWord, Equiv.symm_apply_apply]
  split_ifs with usable
  · rfl
  obtain ⟨base', isBase', same⟩ := Classical.epsilon_spec (p := fun κ' : RoundKeys F a h =>
    ∃ base', Y.IsBase base' ∧ ∀ q, Y.upperValues κ' base' (ν, q) = Y.upperValues κ base (ν, q))
    ⟨κ, base, isBase, fun _ => rfl⟩
  refine (Y.approach ν usable).key_eq adm (isBase'.isolates usable) (isBase.isolates usable)
    (fun z => funext fun δ => ?_) j
  simpa only [upperValues, difference, baseIndex, ite_eq_right usable, response, add_assoc] using same (z, δ)

end Layout
end RandomWiring
