import Vrf.Symmetric.Sets.Proof.Real
import Vrf.Vole.AesHide.Proof.Crowd
import Vrf.Vole.AesHide.Proof.Meet
/-! # Good states, crowds of keys, and meetings of proofs -/
noncomputable section
namespace Vrf.Symmetric.Sets
open Common hiding Agrees
open Classical Nizk Vole Vole.Cipher Gadget Shape Fintype Finset Function
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {F : Sets} {σ : Type} {ν κ r : ℕ}

/-- What the invariant reads of a state. The proofs in pend are not verified yet. -/
structure Core (F : Sets) where
  (ms : List (Item F)) (L : List (F.St × F.Wit)) (salted : List F.St) (asked : Log (V F)) (pend : List (Item F))
def Hi (k : Dg) (z : Z F) : Prop := ∃ x, z = .inr (.inr (k, x))
def Lo (z : Z F) : Prop := ∃ x, z = .inr (.inl x)
abbrev recover (x : Item F) := inSet x.1 ((ops _).recover x.2.1.σ x.2.1.π)
/-- The verifier of x will make the call e. -/
def Covers (x : Item F) (D : Log (V F)) (e : Σ z, V F z) : Prop := ∀ g, Agrees g D →
  g (.inl (.salt x.1 x.2.1.s)) = x.2.1.σ ∧ e ∈ trace g (recover x)
structure Good (c : Core F) (D : Log (V F)) : Prop where
  valid : ∀ m ∈ c.ms, m.2.1.Valid ∧ (m.2.1.s, m.2.1.w) ∈ c.L
  clear : ∀ m ∈ c.ms, ∀ e ∈ D, ¬ Hi m.2.1.h e.1 ∧ ∀ i, e.1 ≠ .inl (.delta m.2.1.h i)
  seen : ∀ m ∈ c.ms, Seen D m.2.1.h ∧ Seen D m.2.1.σ
  beside : c.ms.Pairwise Beside
  apart : ∀ m ∈ c.ms, ∀ m' ∈ c.ms, m.2.1.σ ≠ m'.2.1.h
  asked : ∀ e ∈ D, Lo e.1 ∨ (∃ σ δ, e.1 = .inl (.coins σ δ)) → e ∈ c.asked ∨ ∃ x ∈ c.pend, Covers x D e
  salts : ∀ e ∈ D, ∀ a s, e.1 = .inl (.salt a s) → s ∈ c.salted ∨ ∃ m ∈ c.ms, m.1 = a ∧ m.2.1.s = s
def State.core (u : State F σ) : Core F := ⟨u.ms, u.b.L, u.b.salted, u.asked, []⟩
structure Fine (u : State F σ) (D : Log (V F)) : Prop where
  (good : Good u.core D) (whole : ¬ u.Stuck) (named : ∀ y ∈ u.made, y.2.map (·.1) = univ.toList ∧ ∀ m ∈ y.2.items, m.2.1.s = y.1)
  proved : ∀ s ∈ u.b.proved, ∃ y ∈ u.made, y.1 = s
def users (l : List (Item F)) (k : Blk) : ℕ := l.countP fun m => ∃ j, m.2.1.key j = k
def Crowded (ν : ℕ) (l : List (Item F)) : Prop := ∃ k, ν < users l k

/-! ## More than ν equal keys -/
def ahead (κ ν r c : ℕ) : ℝ≥0∞ := (r.choose (ν + 1 - c) : ℝ≥0∞) * ((κ : ℝ≥0∞) / 2 ^ 128) ^ (ν + 1 - c)
def crowdAhead (κ ν r : ℕ) (l : List (Item F)) : ℝ≥0∞ := ∑ k, ahead κ ν r (users l k)
variable {l : List (Item F)}
theorem one_le_crowdAhead (h : Crowded ν l) : 1 ≤ crowdAhead κ ν r l := by
  obtain ⟨k, hk⟩ := h
  refine le_trans ?_ (le_sum_keys (fun k => ahead κ ν r (users l k)) k)
  simp [ahead, Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt hk)]
theorem crowdAhead_mono {r' : ℕ} (h : r ≤ r') : crowdAhead κ ν r l ≤ crowdAhead κ ν r' l :=
  sum_le_sum fun _ _ => mul_le_mul_left (Nat.cast_le.2 (Nat.choose_le_choose _ h)) _
theorem crowdAhead_nil (n : ℕ) : crowdAhead κ ν n ([] : List (Item F)) ≤ .ofReal (n.choose (ν + 1) * κ ^ (ν + 1) / (2 ^ 128) ^ ν) := by
  have x : (2 ^ 128 : ℝ≥0∞) ≠ 0 := by positivity
  have y : (2 ^ 128 : ℝ≥0∞) ≠ ⊤ := by finiteness
  have e : (2 ^ 128 : ℝ≥0∞) = .ofReal (2 ^ 128) := by rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  simp only [crowdAhead, ahead, users, List.countP_nil, Nat.sub_zero, sum_const, card_univ, card_Blk, nsmul_eq_mul]
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ENNReal.ofReal_pow (by positivity) ν, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ← e, Nat.cast_pow, Nat.cast_ofNat]
  generalize (2 ^ 128 : ℝ≥0∞) = X at x y
  refine le_of_eq ?_
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, ENNReal.inv_pow, pow_succ X⁻¹]
  calc _ = (n.choose (ν + 1) * (κ : ℝ≥0∞) ^ (ν + 1) * X⁻¹ ^ ν) * (X * X⁻¹) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel x y, mul_one]
/-- The same bound after one more proof, whose keys are κ. -/
def crowdPlus {J : Type} (κ ν r : ℕ) (l : List (Item F)) (f : J → Blk) : ℝ≥0∞ :=
  ∑ k, ahead κ ν r (users l k + if ∃ j, f j = k then 1 else 0)
theorem crowdAhead_cons (m : Item F) : crowdAhead κ ν r (m :: l) = crowdPlus κ ν r l m.2.1.key :=
  sum_congr rfl fun k _ => congrArg (ahead κ ν r) (by simp [users, List.countP_cons])
theorem ahead_step {c : ℕ} (h : c ≤ ν) : ahead κ ν r c + κ / 2 ^ 128 * ahead κ ν r (c + 1) = ahead κ ν (r + 1) c := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [ahead, show c + j + 1 - c = j + 1 by omega, show c + j + 1 - (c + 1) = j by omega, Nat.choose_succ_succ, Nat.cast_add]
  ring
theorem upon_crowdPlus {J Z Ω : Type} {V : Z → Type} {μ : PMF Ω} {g : Ω → (z : Z) → V z} {D : Log V} (h : ¬ Crowded ν l)
    (f : Ω → J → Blk) (hκ : ∀ k, upon μ g D (fun ω => ind (∃ j, f ω j = k)) ≤ κ / 2 ^ 128 * upon μ g D fun _ => 1) :
    upon μ g D (fun ω => crowdPlus κ ν r l (f ω)) ≤ crowdAhead κ ν (r + 1) l * upon μ g D fun _ => 1 := by
  simp only [crowdPlus]
  rw [upon_sum, crowdAhead, sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [← ahead_step (not_lt.1 fun c => h ⟨k, c⟩), add_mul, ← upon_const]
  calc _ ≤ upon μ g D fun ω => ahead κ ν r (users l k) + ahead κ ν r (users l k + 1) * ind (∃ j, f ω j = k) :=
        upon_mono fun ω _ => by
          split
          · next e => rw [ind_pos e, mul_one]; exact le_add_self
          · exact le_self_add
    _ ≤ _ := by
      rw [upon_add, upon_mul, mul_comm (_ / _), mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_right (hκ k) _)
omit l
/-- Two proofs share a key with the argument, or with the answer at an inner node. -/
def Meets (m m' : Item F) : Prop :=
  (∃ j j', m.2.1.key j = m'.2.1.key j' ∧ m.2.1.arg j = m'.2.1.arg j') ∨ ∃ p p', m.2.1.key (.inl p) = m'.2.1.key (.inl p') ∧ m.2.1.node p = m'.2.1.node p'
/-- What the users of the key k hold in its slot. -/
def heldAt {β : Type} (l : List (Item F)) (k : Blk) (f : (m : Item F) → Slot (F.P m.1) → β) : List β :=
  l.filterMap fun m => if h : ∃ j, m.2.1.key j = k then some (f m h.choose) else none
theorem length_heldAt {β : Type} (l : List (Item F)) (k : Blk) (f : (m : Item F) → Slot (F.P m.1) → β) : (heldAt l k f).length = users l k := by
  induction l with
  | nil => rfl
  | cons m l ih => by_cases h : ∃ j, m.2.1.key j = k <;> simp_all [heldAt, users]
theorem mem_heldAt {β : Type} {l : List (Item F)} {m} (hm : m ∈ l) (inj : Injective m.2.1.key) (j) (f : (m : Item F) → Slot (F.P m.1) → β) :
    f m j ∈ heldAt l (m.2.1.key j) f :=
  List.mem_filterMap.2 ⟨m, hm, by rw [dif_pos ⟨j, rfl⟩, inj (Exists.choose_spec (⟨j, rfl⟩ : ∃ j', m.2.1.key j' = m.2.1.key j))]⟩
end Vrf.Symmetric.Sets
