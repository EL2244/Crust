import EvaluationWithoutOT.OneOracle.Machines.SelfReference

/-!
# Uniform attacks on uniform protocols

The attacks need advice. The paper's uniform attacker samples it (Proposition 6.12(b)). Ours looks it up in a table that
is part of the oracle. The table has one bit for each length, so to a non-uniform adversary it is just a little more
advice. The advice against a protocol is stored beyond the part of the table that this protocol can read.
-/

noncomputable section
namespace EvaluationWithoutOT
open Complexity Shared

/-- The table `T` as an oracle, whose answer depends only on the length of the query. -/
def tally (T : ℕ → Bool) : Oracle := fun z => T z.length

def firstBits (T : ℕ → Bool) (n : ℕ) : BitString := (List.range n).map T

@[simp] theorem length_firstBits (T : ℕ → Bool) (n : ℕ) : (firstBits T n).length = n := by simp [firstBits]

/-- Where bit `j` is stored, for the protocol `i` at the security parameter `κ`, if it reads `n` bits of the table. -/
def shelf (n i κ j : ℕ) : ℕ := n.pair (i.pair (κ.pair j))

@[ptime] theorem ptime_pair {α : Type} {e : α → Complexity.Tree} {m n : α → ℕ} (hm : PTime e m) (hn : PTime e n) :
    PTime e fun a => (m a).pair (n a) := by
  unfold Nat.pair
  ptime

/-- A table can store strings that depend on its own earlier bits. -/
theorem exists_storing {ι : Type} {number : ι → ℕ} (inj : Function.Injective number)
    (need : ι → ℕ → BitString → BitString) :
    ∃ T : ℕ → Bool, ∀ n i κ j, T (shelf n (number i) κ j) = (need i κ (firstBits T n)).getD j false := by
  classical
  obtain ⟨T, fixed⟩ := exists_fixedPoint id (fun T p =>
      decide (∃ n i κ j, p = shelf n (number i) κ j ∧ (need i κ (firstBits T n)).getD j false = true)) <| by
    refine fun T T' p same => decide_eq_decide.2 <| exists_congr fun n => exists_congr fun i => exists_congr fun κ =>
      exists_congr fun j => and_congr_right fun e => ?_
    have : firstBits T n = firstBits T' n := List.map_congr_left fun k hk =>
      same k ((List.mem_range.1 hk).trans_le (e ▸ n.left_le_pair _))
    rw [this]
  refine ⟨T, fun n i κ j => ?_⟩
  rw [fixed, Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, shelf, Nat.pair_eq_pair, inj.eq_iff]
  exact ⟨by rintro ⟨_, _, _, _, ⟨rfl, rfl, rfl, rfl⟩, h⟩; exact h, fun h => ⟨_, _, _, _, ⟨rfl, rfl, rfl, rfl⟩, h⟩⟩

section
variable {H F : Oracle} {T : ℕ → Bool} {a : ℕ → Complexity.Tree} {s : ℕ → ℕ}

/-- An attacker who is given the advice `a κ` runs the attack with one query. -/
theorem efficient_of_advice (poly : PolyBounded s) (short : ∀ κ, codeLength (a κ) ≤ s κ) :
    Efficient .nonuniform (join H (join (tally T) F)) fun κ (x : ℕ × View) => F (encode (a κ, x)) := by
  have ask := OTime.ask (e := enc) (O := fun _ : ℕ × BitString × ℕ × View => join H (join (tally T) F))
    (q := fun (_, advice, x) => true :: true :: encode ((ofPrefix Complexity.Tree advice).getD .nil, x)) (by polytime)
  exact ⟨s, poly, _, fun κ => encode (a κ), ask.polyTimeWith, fun κ => ⟨short κ, fun x => by simp [join]⟩⟩

/-- A uniform attacker first reads the advice from the table, bit by bit. -/
theorem efficient_of_stored (poly : PolyBounded s) (short : ∀ κ, codeLength (a κ) ≤ s κ) (c i : ℕ)
    (stored : ∀ κ j, T (shelf (κ ^ c + c) i κ j) = (encode (a κ)).getD j false) :
    Efficient .uniform (join H (join (tally T) F)) fun κ (x : ℕ × View) => F (encode (a κ, x)) := by
  obtain ⟨e, he⟩ := poly
  have read : PolyTimeWith (join H (join (tally T) F)) fun x : ℕ × BitString × ℕ × View => a x.1 :=
    polyTimeWith_of_bits (n := fun x => x.1 ^ e + e)
      (q := fun ((κ, _), j) => true :: false :: List.replicate (shelf (κ ^ c + c) i κ j) false)
      (by polytime) (by polytime) (fun _ => (short _).trans (he _)) fun _ _ => by simp [join, tally, stored]
  have ask := read.oTime.bind (fun x advice => join H (join (tally T) F) (true :: true :: encode (advice, x.2.2)))
    (.ask (O := fun _ => join H (join (tally T) F)) (by polytime))
  exact ⟨_, fun _ => [], ask.polyTimeWith, fun _ => ⟨le_rfl, fun _ => rfl⟩⟩

end

/-- With a suitable table, listed attacks are efficient in the model of the protocol that they attack. -/
theorem exists_tally {γ : Type} [Countable γ] {G : γ → Goal} {B : BitString → Oracle} {F : Oracle}
    (listed : ∀ g, (G g).Listed B F) :
    ∃ T, ∀ H O₁, (∀ n, AgreeUpTo n (B (firstBits T n)) O₁) → ∀ g, (G g).Reached O₁ (join H (join (tally T) F)) := by
  choose advice q hq works using listed
  -- There are only countably many goals and uniform protocols, so the table has room for the advice against all.
  obtain ⟨number, inj⟩ := Countable.exists_injective_nat (γ × Machine × Machine × Machine × Machine)
  obtain ⟨T, stored⟩ := exists_storing inj fun i κ τ => encode (advice i.1 (Description.uniform i.2 κ) τ)
  refine ⟨T, fun H O₁ agree g m P hP => ?_⟩
  obtain ⟨d, b, ⟨c, hc⟩, uniform, described⟩ := hP.exists_description
  have poly : PolyBounded fun κ => q g (κ ^ c + c) := (hq g).comp (by fun_prop)
  let a (κ : ℕ) := advice g (d κ) (firstBits T (κ ^ c + c))
  have good (κ : ℕ) : codeLength (a κ) ≤ q g (κ ^ c + c) ∧ (G g).Met (P κ) fun x => F (encode (a κ, x)) := by
    have := works g (d κ) (firstBits T (κ ^ c + c)) O₁
    rw [length_firstBits, (described κ).1] at this
    exact this (agree _) ((described κ).2 _ (hc κ))
  refine ⟨fun κ x => F (encode (a κ, x)), ?_, fun κ => (good κ).2⟩
  cases m with
  | nonuniform => exact efficient_of_advice poly fun κ => (good κ).1
  | uniform =>
    obtain ⟨M, rfl⟩ := uniform rfl
    exact efficient_of_stored poly (fun κ => (good κ).1) c (number (g, M)) fun κ j => stored _ (g, M) κ j

end EvaluationWithoutOT
