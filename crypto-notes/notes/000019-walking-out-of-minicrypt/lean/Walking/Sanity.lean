import Walking.Minicrypt.HeavyQueries.FiniteSums
/-! # A check on the model: Eve has to ask

Both parties ask the same query and output the answer, which is a fair bit. They always agree. -/
namespace Walking.Sanity
open QueryModel

/-- The party who says nothing and outputs the answer to the only query. -/
def asksOnce : Party Unit Bool Unit Bool Unit := ⟨fun _ _ _ => .ret (), fun _ _ _ => .ask () .ret⟩

/-- The two oracles. -/
local instance : Enum (Unit → Bool) where
  elems := [fun _ => false, fun _ => true]
  nodup := by simpa using fun same => nomatch congrFun same ()
  complete H := by cases h : H () <;> simp [← h]

/-- The answer is a fair bit. -/
def fairBit : Randomness Unit Bool Unit Unit where
  coinA _ := 1
  coinB _ := 1
  answer _ _ := 1 / 2
  coinA_nonneg _ := by decide
  coinB_nonneg _ := by decide
  answer_nonneg _ _ := by decide +kernel
  coinA_total := by decide +kernel
  coinB_total := by decide +kernel
  answer_total _ := by decide +kernel

/-- Without a query Eve loses one half, and with one she loses nothing. -/
theorem eve_has_to_ask (γ : Rat) :
    (Broken fairBit ⟨0, asksOnce, asksOnce⟩ 0 γ ↔ 1 / 2 ≤ γ) ∧ Broken fairBit ⟨0, asksOnce, asksOnce⟩ 1 0 := by
  have pr (p : Unit → Unit → (Unit → Bool) → Prop) :
      fairBit.Pr p = 1 / 2 * ind (p () () fun _ => false) + 1 / 2 * ind (p () () fun _ => true) := by
    simp only [Randomness.Pr, total, Enum.elems, lsum, lprod, fairBit]
    grind
  have key (H : Unit → Bool) : Protocol.keyA ⟨0, asksOnce, asksOnce⟩ () () H = H () ∧
      Protocol.keyB ⟨0, asksOnce, asksOnce⟩ () () H = H () ∧
      Protocol.transcript ⟨0, asksOnce, asksOnce⟩ () () H = [] := ⟨rfl, rfl, rfl⟩
  refine ⟨⟨fun ⟨eve, silent, wins⟩ => ?_, fun half => ⟨fun _ => .ret true, fun _ _ => Nat.le_refl _, ?_⟩⟩,
    fun _ => .ask () .ret, fun _ _ => Nat.le_refl _, ?_⟩
  · simp only [pr, key] at wins
    have asks := silent [] fun _ => false
    generalize eve [] = tree at wins asks
    obtain guess | _ := tree
    · cases guess <;> simp [QueryTree.run, ind] at wins <;> grind
    · simp [QueryTree.log] at asks
  · simp [pr, key, QueryTree.run, ind]
    grind
  · simp [pr, key, QueryTree.run, ind]
    grind

end Walking.Sanity
