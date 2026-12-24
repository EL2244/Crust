import ShannonKEM.ClassicalSecurity.HashChain.EveryLinkIsNeeded
/-!
# Tables in memory, and the small circuits of a simulator

A simulator runs the attacker and answers her queries from tables. This file has the parts that the
simulators for the games with and without corruptions share.

Throughout, `x : X` ranges over all that is random. So a wire is a function `X → Bit`, and the memory is
a function `X → Memory`.
-/
noncomputable section
namespace ShannonKEM.Transform
open Classical Sum
set_option maxRecDepth 20000
variable {X A B I J C : Type} {W V : Wires X} {m : X → Memory} {lm : ℕ} [Fintype A] [Fintype B]

/-- The memory named `r` holds the table `tb`, whose addresses have the bits `A` and whose entries have
the bits `B`. -/
def HoldsTable (r : List ℕ) (m : X → Memory) (tb : X → (A → Bit) → B → Bit) : Prop :=
  ∀ x q w, (m x (r, addressOfBits q)).getD ((elements B).idxOf w) 0 = tb x q w

/-- A table stays as long as its memory is not written. -/
theorem HoldsTable.of_unchanged {r : List ℕ} {tb : X → (A → Bit) → B → Bit} {m' : X → Memory} (ht : HoldsTable r m tb)
    (e : ∀ x u, m' x (r, u) = m x (r, u)) : HoldsTable r m' tb :=
  fun x q w => e x _ ▸ ht x q w

namespace Simulator

/-- Count the positions of strings, and compare the costs. -/
scoped macro "count_bits" : tactic => `(tactic| (
  simp only [Nat.card_sum, Finite.card_option, Nat.card_fin, Nat.card_unique (α := Unit)]
  omega))

/-! ## Wires -/

/-- The wires `V` of a later moment include the wires `W`. -/
abbrev Later (W V : Wires X) : Prop := ∀ {g}, Has W g → Has V g

theorem hasV_later {a : X → I → Bit} (has : HasV W a) (later : Later W V) : HasV V a :=
  fun i => later (has i)

theorem hasV_append {a : X → I → Bit} {b : X → J → Bit} (ha : HasV W a) (hb : HasV W b) :
    HasV W fun x => Sum.elim (a x) (b x)
  | inl i => ha i
  | inr j => hb j

theorem hasV_prepend {a : X → Bit} {b : X → J → Bit} (ha : Has W a) (hb : HasV W b) :
    HasV W fun x (o : Option J) => o.elim (a x) (b x)
  | none => ha
  | some j => hb j

/-- One gate for each bit replaces a string by zeros unless a flag is set. -/
theorem masked_cost [Fintype I] {p : X → Prop} {a b : X → I → Bit} (flag : Has W fun x => bit (p x))
    (string : HasV W a) (set : ∀ x, p x → b x = a x) (unset : ∀ x, ¬ p x → b x = fun _ => 0) :
    Cost (Nat.card I * 1) W (vec b) := by
  refine Cost.vec fun i => C1.congr (flag.op (fun u v => if u = 1 then v else 0) (string i)) fun x => ?_
  by_cases h : p x
  · rw [set x h, ite_eq_left (bit_one.2 h)]
  · rw [unset x h, ite_eq_right (mt bit_one.1 h)]

/-! ## Writing a table -/

/-- The memories `m` and `m'` differ only in the one with the given name. -/
def OnlyChanges (name : List ℕ) (m m' : X → Memory) : Prop := ∀ x p, p.1 ≠ name → m' x p = m x p

theorem holds_zeros {name : List ℕ} (empty : ∀ x u, m x (name, u) = []) :
    HoldsTable name m fun _ (_ : A → Bit) (_ : B) => 0 :=
  fun x _ _ => by rw [empty]; rfl

/-- A table that is zero outside a few points is written into an empty memory, one entry after the
other. `Good m c` says that the rest of a program does its job from the memory `m` at the cost `c`. -/
theorem fill_table [Fintype I] (Good : (X → Memory) → ℕ → Prop) {name : List ℕ} {c step : ℕ}
    (point : X → I → A → Bit) (used : I → Prop) (T : X → (A → Bit) → B → Bit)
    (mono : ∀ m a b, Good m a → a ≤ b → Good m b)
    (write : ∀ i, used i → ∀ m tb c, HoldsTable name m tb →
      (∀ m', HoldsTable name m' (fun x => Function.update (tb x) (point x i) (T x (point x i))) →
        OnlyChanges name m m' → Good m' c) → Good m (c + step))
    (zero : ∀ x q, (¬ ∃ i, used i ∧ point x i = q) → T x q = fun _ => 0)
    (empty : ∀ x u, m x (name, u) = [])
    (next : ∀ m', HoldsTable name m' T → OnlyChanges name m m' → Good m' c) :
    Good m (c + Nat.card I * step) := by
  have remaining (l : List I) (m₁ tb) (stored : HoldsTable name m₁ tb) (same : OnlyChanges name m m₁)
      (right : ∀ x q, (∀ i ∈ l, used i → point x i ≠ q) → tb x q = T x q) :
      Good m₁ (c + l.length * step) := by
    induction l generalizing m₁ tb with
    | nil =>
      obtain rfl : tb = T := funext₂ fun x q => right x q nofun
      exact mono _ _ _ (next m₁ stored same) (Nat.le_add_right ..)
    | cons i l ih =>
      rw [List.length_cons, Nat.succ_mul, ← Nat.add_assoc]
      by_cases isUsed : used i
      · refine write i isUsed m₁ tb _ stored fun m₂ stored₂ same₂ =>
          ih m₂ _ stored₂ (fun x p h => (same₂ x p h).trans (same x p h)) fun x q missed => ?_
        by_cases here : q = point x i
        · rw [here, Function.update_self]
        · rw [Function.update_of_ne here]
          exact right x q (List.forall_mem_cons.2 ⟨fun _ => Ne.symm here, missed⟩)
      · refine mono _ _ _ (ih m₁ tb stored same fun x q missed => ?_) (Nat.le_add_right ..)
        exact right x q (List.forall_mem_cons.2 ⟨fun h => absurd h isUsed, missed⟩)
  rw [← length_elements]
  exact remaining (elements I) m _ (holds_zeros empty) (fun _ _ _ => rfl) fun x q missed =>
    (zero x q fun ⟨i, isUsed, here⟩ => missed i (enum_spec.2 i) isUsed here).symm

/-! ## Known values of the hash function -/

/-- For each hash input, a bit that says whether its value is known, and then the value. -/
abbrev KnownValues (lm : ℕ) : Type := (HashInput lm → Bit) → Option (Fin 1088) → Bit

/-- The values of `H₁` at the inputs that satisfy `p`. -/
def fixedValues (p : (HashInput lm → Bit) → Prop) (H₁ : Hash lm) : KnownValues lm :=
  fun q => if p q then fun o => o.elim 1 (H₁ q) else fun _ => 0

/-! ## The log of the attacker's hash queries -/

section
variable {q : X → HashInput lm → Bit} {answer : X → Block} (hq : HasV W q) (hanswer : HasV W answer)
include hq hanswer

/-- A query is filed under its label, its salt and the tag in its answer. This takes no gates. -/
theorem hasV_logAddress : HasV W fun x => Sum.elim (clearSum (q x ∘ inl)) (headerOf (q x ∘ inr) (answer x))
  | inl (inl _) | inr (inl _) => hq _
  | inr (inr _) => hanswer _
  | inl (inr i) => by
    show Has W fun x => if i.1 < 208 then 0 else q x (inl (inr i))
    split
    · exact .const _
    · exact hq _

/-- Nor does its entry: the salt and message, the pre-key, and the claimed sum of the chain. -/
theorem hasV_logEntry :
    HasV W fun x => Sum.elim (entryOfQuery (q x ∘ inr) (first40 (answer x))) (chainField (q x))
  | inl none => .const 1
  | inl (some (inl _)) | inr _ => hq _
  | inl (some (inr _)) => hanswer _

end

/-- The cost of reading or writing an entry of the log. -/
theorem log_access (short : lm ≤ 320) :
    Nat.card (LabelPosition ⊕ HeaderPosition) + Nat.card (Option (SaltAndMessage lm ⊕ Fin 320) ⊕ Fin 256) + 1 ≤ 2818 := by
  count_bits

/-- Compare a ciphertext with the encryption of the message in an entry of the log, and return the
pre-key of that entry if they agree. -/
theorem reply_cost [Fintype C] {entry : X → Option (SaltAndMessage lm ⊕ Fin 320) → Bit}
    {again ct : X → C → Bit} (hentry : HasV W entry) (hagain : HasV W again) (hct : HasV W ct) :
    Cost (2 * Nat.card C + 323) W (vec fun x => replyFromEntry (entry x) (again x = ct x)) := by
  have filled : B1 1 W fun x => entry x none = 1 :=
    C1.un (n := 0) (fun u => bit (u = 1)) (hentry none).c1
  have agree := B1.all (fun i x => again x i = ct x i) fun i =>
    (hagain i).op (fun u v => bit (u = v)) (hct i)
  refine (Cost.bind (B1.op And filled agree) fun V later valid =>
    masked_cost (valid _ rfl) (a := fun x (o : Option (Fin 320)) =>
      o.elim 1 fun i => entry x (some (inr i))) ?_ ?_ ?_).le (by count_bits)
  · exact hasV_prepend (.const 1) fun _ => later (hentry _)
  · exact fun x h => funext fun _ => ite_eq_left ⟨h.1, funext h.2⟩
  · exact fun x h => funext fun _ => ite_eq_right fun h' => h ⟨h'.1, congrFun h'.2⟩

end Simulator
end ShannonKEM.Transform
