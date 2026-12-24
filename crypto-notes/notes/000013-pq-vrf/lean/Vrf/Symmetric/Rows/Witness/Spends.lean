import Vrf.Symmetric.Rows.Proof.Rows
/-! # The budgets count each kind of call, and testers that make all kinds meet them -/
noncomputable section
namespace Vrf.Symmetric.Rows.Witness
open Classical Vrf.Core Vole List
open Common hiding beside right
variable {Q G Z J M N I α : Type} {R : Q → Type}

/-- The calls in l, and then the result a. -/
def calling (a : α) : List Q → Prog Q R α | [] => pure a | c :: l => .ask c fun _ => calling a l
theorem calls_of (o : Q → Bool) (a : α) : ∀ l n, countP o l ≤ n → Law.Calls o (calling (R := R) a l) n
  | [], _, _ => trivial
  | c :: l, n, h => by
    rw [countP_cons] at h
    exact ⟨by cases e : o c <;> simp_all; omega, fun _ => calls_of o a l _ (by cases e : o c <;> simp_all; omega)⟩
theorem calls_iff (ne : ∀ x, Nonempty (R x)) (o : Q → Bool) (a : α) (l n) : Law.Calls o (calling (R := R) a l) n ↔ countP o l ≤ n := by
  refine ⟨fun h => ?_, calls_of o a l n⟩
  induction l generalizing n with
  | nil => exact n.zero_le
  | cons c l ih => have := ih _ (h.2 (ne c).some); have := h.1; rw [countP_cons]; cases e : o c <;> simp_all; omega
theorem ends_of {T : α → Prop} {a} (h : T a) : ∀ l, Ends T (calling (R := R) a l) | [] => h | _ :: l => fun _ => ends_of h l
theorem ends_iff (ne : ∀ x, Nonempty (R x)) (T : α → Prop) (a l) : Ends T (calling (R := R) a l) ↔ T a :=
  ⟨fun h => by induction l with | nil => exact h | cons c l ih => exact ih (h (ne c).some), fun h => ends_of h l⟩

/-- A tester that makes v calls g of the row's hashes, u calls z of the proof's oracles, h calls j of H′, n requests m and l challenges e. -/
def tester {B : ((G ⊕ Z) ⊕ J) ⊕ M ⊕ N → Type} (g : G) (z : Z) (j : J) (m : M) (e : N) (v u h n l : ℕ) (_ : I) : Prog _ B Prop :=
  calling True (replicate v (.inl (.inl (.inl g))) ++ replicate u (.inl (.inl (.inr z))) ++ replicate h (.inl (.inr j)) ++
    replicate n (.inr (.inl m)) ++ replicate l (.inr (.inr e)))
variable {B : ((G ⊕ Z) ⊕ J) ⊕ M ⊕ N → Type} (g : G) (z : Z) (j : J) (m : M) (e : N) (v u h n l : ℕ) (o : G → Bool)
theorem tester_meets : Asks (tester (I := I) (B := B) g z j m e v u h n l) u n ∧ Also (tester (I := I) (B := B) g z j m e v u h n l) o l h v := by
  refine ⟨fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_, ?_⟩⟩ <;> refine calls_of _ _ _ _ ?_ <;>
    simp [countP_replicate, below, onRequest, onChallenge, onOuter]
  by_cases w : o g = true <;> simp [w]
/-- **It meets Asks and Also at its own counts, and at no smaller ones.** A hash that o does not mark is free. -/
theorem asks_pin [Nonempty I] (ne : ∀ x, Nonempty (B x)) (v' u' h' n' l' : ℕ) : let p := tester (I := I) (B := B) g z j m e v u h n l
    (Asks p u' n' ↔ u ≤ u' ∧ n ≤ n') ∧ (Also p o l' h' v' ↔ l ≤ l' ∧ h ≤ h' ∧ (o g → v ≤ v')) := by
  simp only [Asks, Also, tester, calls_iff ne, forall_const]
  cases w : o g <;> simp [countP_replicate, below, onRequest, onChallenge, onOuter, w]
/-- **The same for a player of the listing game,** with a hashes, b requests for values, c early guesses and the list w. -/
theorem budget_pin {O : Type} (C : Keyed Q R O) [Nonempty C.PK] (ne : ∀ x, Nonempty (R x)) (o : Q → Bool) (q : Q) (x : C.In) (y : C.Val)
    (w : List O) (a b c a' b' c' d' : ℕ) :
    Budget (C := C) (fun _ => calling w (replicate a (.inl q) ++ replicate b (.inr (.output x)) ++ replicate c (.inr (.act (.inr (x, y))))))
      o a' b' c' d' ↔ (o q → a ≤ a') ∧ b ≤ b' ∧ c ≤ c' ∧ w.length ≤ d' := by
  have ne' : ∀ x, Nonempty (Two R C.values.guessing.Reply x) := by
    rintro (x | _ | (a | _) | a); exacts [ne x, ⟨none⟩, a.elim, ⟨()⟩, a.elim]
  have : ∀ B : C.values.guessing.Player (List O), Budget B o a' b' c' d' ↔ (∀ pk, Law.Calls (onOracle o) (B pk) a') ∧
      (∀ pk, Law.Calls onValue (B pk) b') ∧ (∀ pk, Law.Calls onGuess (B pk) c') ∧ ∀ pk, Ends (·.length ≤ d') (B pk) :=
    fun B => ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
  simp only [this, calls_iff ne', ends_iff ne', forall_const]
  cases w : o q <;> simp [countP_replicate, onOracle, onValue, onGuess, w]
/-- In the AES-mode row, reading a key takes two hashes and an input one. -/
theorem costs_pin (In : Type) [Nonempty In] (b c : ℕ) : (Aes.aesMode In).Costs (fun _ => true) b c ↔ 2 ≤ b ∧ 1 ≤ c := by
  refine ⟨fun h => ⟨?_, (h.2.2 0 (Classical.arbitrary _)).1⟩, fun h => ⟨⟨2, fun _ _ _ _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩,
    fun _ => ⟨by simp; omega, fun _ => ⟨by simp; omega, fun _ => trivial⟩⟩, fun _ _ => ⟨h.2, fun _ => trivial⟩⟩⟩
  have := ((h.2.1 0).2 (0 : Blk × Blk)).1
  simp at this; omega
end Vrf.Symmetric.Rows.Witness
