import TowerProofs.RunBounds
import TowerProofs.IopToolkit
/-! One party, three oracles. Seen from one oracle the other two are code. -/
open Classical
namespace TowerProofs
inductive P3 (A B C D E F β : Type)
  | ret (x : β)
  | a (q : A) (k : B → P3 A B C D E F β)
  | b (q : C) (k : D → P3 A B C D E F β)
  | c (q : E) (k : F → P3 A B C D E F β)
variable {A B C D E F β γ : Type}
namespace P3
variable (f : A → B) (g : C → D) (h : E → F)
def p1 : P3 A B C D E F β → OP A B β
  | ret x => .ret x | a q k => .ask q fun y => p1 (k y) | b q k => p1 (k (g q)) | c q k => p1 (k (h q))
/-- keeps the log of the first oracle -/
noncomputable def p2 : P3 A B C D E F β → Finset B → OP C D (β × Finset B)
  | ret x, u => .ret (x, u) | a q k, u => p2 (k (f q)) (insert (f q) u) | b q k, u => .ask q fun y => p2 (k y) u | c q k, u => p2 (k (h q)) u
noncomputable def p3 : P3 A B C D E F β → Finset B → Finset D → OP E F ((β × Finset B) × Finset D)
  | ret x, u, v => .ret ((x, u), v) | a q k, u, v => p3 (k (f q)) (insert (f q) u) v | b q k, u, v => p3 (k (g q)) u (insert (g q) v) | c q k, u, v => .ask q fun y => p3 (k y) u v
theorem run2 (I : Ideal A B) (ω) (p : P3 A B C D E F β) : ∀ u, (p.p2 (I.ans ω) h u).run g = ((p.p1 g h).run (I.ans ω), I.log ω (p.p1 g h) u) := by
  induction p with
  | ret => exact fun _ => rfl
  | a _ _ i | b _ _ i | c _ _ i => exact fun _ => i _ _
theorem run3 (I : Ideal C D) (ω) (p : P3 A B C D E F β) : ∀ u v, (p.p3 f (I.ans ω) u v).run h = ((p.p2 f h u).run (I.ans ω), I.log ω (p.p2 f h u) v) := by
  induction p with
  | ret => exact fun _ _ => rfl
  | a _ _ i | b _ _ i | c _ _ i => exact fun _ _ => i _ _ _
end P3
def OP.seq : List (OP A B β) → OP A B Unit
  | [] => .ret ()
  | p :: l => p.bind fun _ => seq l
namespace Ideal
variable (I : Ideal A B) (ω : I.Ω)
theorem log_bind (p : OP A B β) (k : β → OP A B γ) : ∀ u, I.log ω (p.bind k) u = I.log ω (k (p.run (I.ans ω))) (I.log ω p u) := by
  induction p with
  | ret => exact fun _ => rfl
  | ask _ _ i => exact fun _ => i _ _
theorem log_seq : ∀ (l : List (OP A B β)) u, ∀ p ∈ l, ∃ v, I.log ω p v ⊆ I.log ω (.seq l) u
  | p :: l, u => by rw [OP.seq, log_bind]; exact List.forall_mem_cons.2 ⟨⟨u, I.sub_log ..⟩, log_seq l _⟩
  | [], _ => nofun
end Ideal
theorem P3.logs (I : Ideal A B) (J : Ideal C D) (K : Ideal E F) (g h k) (p : P3 A B C D E F β) (r : β → OP A B γ) (s : β → Finset B → OP C D γ) (t : β → Finset B → Finset D → OP E F γ) :
    let x := (p.p1 (J.ans h) (K.ans k)).run (I.ans g); let u := I.log g ((p.p1 (J.ans h) (K.ans k)).bind r) ∅; let v := J.log h ((p.p2 (I.ans g) (K.ans k) ∅).bind fun z => s z.1 (I.log g (r z.1) z.2)) ∅
    (∃ o, I.log g (r x) o = u) ∧ (∃ o, J.log h (s x u) o = v) ∧ ∃ o, K.log k (t x u v) o = K.log k ((p.p3 (I.ans g) (J.ans h) ∅ ∅).bind fun z => let u := I.log g (r z.1.1) z.1.2; t z.1.1 u (J.log h (s z.1.1 u) z.2)) ∅ := by
  simp only [Ideal.log_bind, run2, run3]; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, _, rfl⟩
theorem IOP.Bal.surj [Fintype A] [Fintype B] [Nonempty A] {π : A → B} (h : IOP.Bal 1 π) (y) : ∃ x, π x = y := by_contra fun n => by
  have := h (Finset.univ.erase y)
  rw [Finset.filter_true_of_mem fun x _ => Finset.mem_erase.2 ⟨fun e => n ⟨x, e⟩, Finset.mem_univ _⟩, one_mul, Finset.card_univ, mul_comm, Finset.cast_card_erase_of_mem (Finset.mem_univ y), Finset.card_univ] at this
  have : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 Fintype.card_pos
  nlinarith
end TowerProofs
