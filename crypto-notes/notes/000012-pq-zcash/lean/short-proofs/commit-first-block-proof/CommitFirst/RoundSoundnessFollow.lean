import CommitFirst.BinaryFieldModel
import CommitFirst.RecordChecker
/-! Round-by-round soundness on lanes and coin arrays (HB), and how a Pt tree is followed (Fol). -/
set_option autoImplicit false
set_option linter.deprecated false
namespace CommitFirst.ByteVerifier
open TerminalVerifier (F D4)
open SampledLists SampledLists.Pt UniformProbability
/-- messages, coins, and the terms under each window of four lanes -/
abbrev Tr := Tx × (ℕ → ℕ → Tm)
def At (τ : Tr) (i : ℕ) (m : Ln) (nm : ℕ → Tm) (c : A) : Prop := τ.1.M[i]! = m ∧ τ.2 i = nm ∧ τ.1.C[i]! = c
abbrev Rs.Co (r : Rs) := Fin (8 + r.n) → F
attribute [local irreducible] Pr
variable (ε : ℚ)
def HB : List Rs → ℕ → (Tr → Prop) → Prop
  | [], _, P => ∀ τ, P τ
  | r :: l, i, P => ∀ m nm, Pr (fun x : r.Co => ¬ HB l (i + 1) fun τ => At τ i m nm (.ofFn x) → P τ) ≤ ε * 2 ^ r.g
variable {α β : Type}
/-- rounds l, from number i, follow t; Φ ties the end to the transcript -/
def Fol (l : List Rs) (i : ℕ) (t : Pt α) (Φ : Tr → α → Prop) : Prop :=
  ∀ Q l' (P : Tr → Prop), Holds Q t → (∀ a, Q a → HB ε l' (i + l.length) fun τ => Φ τ a → P τ) → HB ε (l ++ l') i P
variable {ε}
theorem HB.mono : ∀ {l i} {P Q : Tr → Prop}, HB ε l i P → (∀ τ, P τ → Q τ) → HB ε l i Q
  | [], _, _, _, h, f => fun τ => f τ (h τ)
  | _ :: _, _, _, _, h, f => fun m nm => (Pr_mono fun _ n k => n (k.mono fun τ a b => f τ (a b))).trans (h m nm)
theorem HB.triv (e : 0 ≤ ε) : ∀ {l i} {P : Tr → Prop}, (∀ τ, P τ) → HB ε l i P
  | [], _, _, h => h
  | _ :: _, _, _, h => fun _ _ => by rw [Pr_false fun _ n => n (HB.triv e fun τ _ => h τ)]; positivity
theorem inv_bind {Q : β → Prop} {f : α → Pt β} : ∀ {t : Pt α}, Holds Q (t.bind f) → Holds (fun a => Holds Q (f a)) t
  | .ret _, h => .ret h
  | .round .., h => by cases h with | round b p q => exact .round b p fun m c n => inv_bind (q m c n)
/-- d reads a uniform coin -/
def Bal {A C : Type} [Fintype A] [Fintype C] (d : A → C) : Prop := ∀ p : C → Prop, Pr (fun x => p (d x)) ≤ Pr p
namespace Fol
variable {l l2 : List Rs} {i : ℕ} {t : Pt α} {Φ Ψ : Tr → α → Prop}
theorem ret {a} (h : ∀ τ, Φ τ a) : Fol ε [] i (.ret a) Φ := fun _ _ _ q k => by cases q; exact (k a ‹_›).mono fun τ x => x (h τ)
theorem mono (h : Fol ε l i t Φ) (f : ∀ τ a, Φ τ a → Ψ τ a) : Fol ε l i t Ψ := fun Q l' P q k => h Q l' P q fun a x => (k a x).mono fun τ y z => y (f τ a z)
/-- what holds before may be used; Φ = what is known of the transcript so far -/
theorem bind {f : α → Pt β} {Θ : Tr → β → Prop} (h : Fol ε l i t Φ) (g : ∀ a, Fol ε l2 (i + l.length) (f a) fun τ b => Φ τ a → Θ τ b) :
    Fol ε (l ++ l2) i (t.bind f) Θ := fun Q l' P q k => by
  rw [List.append_assoc]
  exact h _ _ P (inv_bind q) fun a x => g a Q l' _ x fun b y => by
    rw [Nat.add_assoc, ← List.length_append]; exact (k b y).mono fun τ u v w => u (v w)
theorem round {r : Rs} {e M C fin k} (em : Ln → (ℕ → Tm) → M) (d : r.Co → C) (b : @Bal _ _ _ fin d) (he : e ≤ ε * 2 ^ r.g)
    (h : ∀ m nm x, Fol ε l (i + 1) (k (em m nm) (d x)) fun τ a => At τ i m nm (.ofFn x) → Φ τ a) : Fol ε (r :: l) i (.round e M C fin k) Φ :=
  fun Q l' P q g m nm => by
    cases q with | round bad p q => ?_
    exact (Pr_mono fun x n => by_contra fun c => n (h m nm x Q l' _ (q _ _ c) fun a y => by
      rw [Nat.add_assoc, Nat.add_comm 1]; exact (g a y).mono fun τ u v w => u (v w))).trans ((b _).trans ((p _).trans he))
/-- a round without coin reads the message of the next round -/
theorem free {r : Rs} {M k} (em : Ln → M) (h : ∀ y, Fol ε (r :: l) i (k y ()) fun τ a => em τ.1.M[i]! = y → Φ τ a) :
    Fol ε (r :: l) i (.round 0 M Unit inferInstance k) Φ := fun Q l' P q g m nm => by
  cases q with | round bad p q => ?_
  have : ¬ bad (em m) () := fun c => (p (em m)).not_gt (by simp [Pr, c])
  exact (Pr_mono fun x n k => n (k.mono fun τ u v => u v (by rw [v.1]))).trans
    (h _ Q l' (fun τ => em τ.1.M[i]! = em m → P τ) (q _ _ this) (fun a y => (g a y).mono fun τ u v w => u (v w)) m nm)
/-- a branch that the checker refuses -/
theorem dead (e : 0 ≤ ε) {a} (h : ∀ τ, Φ τ a) : Fol ε l i (.ret a) Φ := fun Q l' P q g => by
  cases q; have := (g a ‹_›).mono fun τ x => x (h τ)
  clear g; induction l generalizing i P with
  | nil => exact this
  | cons r l ih => intro m nm; rw [Pr_false fun x n => n (ih _ (by rw [Nat.add_assoc, Nat.add_comm 1]; exact this.mono fun _ u _ => u))]; positivity
theorem close {Q} (h : Fol ε l 0 t Φ) (q : Holds Q t) : HB ε l 0 fun τ => ∃ a, Q a ∧ Φ τ a := by
  simpa using h Q [] _ q fun a x τ y => ⟨a, x, y⟩
end Fol
theorem Bal.res {I J Y : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype Y] {q : J → I} (i : q.Injective) : Bal fun (y : I → Y) j => y (q j) := fun p => by
  classical
  let e := (Equiv.piEquivPiSubtypeProd (· ∈ Set.range q) fun _ => Y).trans (.prodCongr (.arrowCongr (Equiv.ofInjective q i).symm (.refl Y)) (.refl _))
  rw [show (fun y : I → Y => p fun j => y (q j)) = fun y => (fun c => p c.1) (e y) from rfl, Pr_equiv e fun c => p c.1]
  exact TerminalLayers.Pr_fst p
theorem Bal.comp {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {f : A → B} {g : B → C} (a : Bal f) (b : Bal g) : Bal fun x => g (f x) := fun p => (a fun y => p (g y)).trans (b p)
theorem Bal.bij {A B : Type} [Fintype A] [Fintype B] {f : A → B} (h : f.Bijective) : Bal f := fun p => (Pr_bij h p).le
theorem Bal.one {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y] (i : I) : Bal fun y : I → Y => y i :=
  Bal.comp (f := fun (y : I → Y) (_ : Unit) => y i) (g := fun y => y ()) (Bal.res (q := fun _ : Unit => i) fun _ _ _ => rfl) (.bij (Equiv.funUnique Unit Y).bijective)
theorem At.c {τ i m nm} {r : Rs} {x : r.Co} (h : At τ i m nm (.ofFn x)) (j) (hj : j < 8 + r.n) : τ.1.c i j = x ⟨j, hj⟩ := by simp [Tx.c, h.2.2, hj]
/-- n rounds of one coin; the value moves by w -/
theorem Fol.iter {M : Type} {r : Rs} {e} (he : e ≤ ε * 2 ^ r.g) (em : Ln → M) : ∀ n i (u : Fin n → F → M → F → F) (w : Fin n → F → M → F) v, (∀ b x m v, u b x m v = v + w b x m) →
    Fol ε (.replicate n r) i (iter e M n u v) fun τ o => (∀ b, o.1 b = τ.1.c (i + b) 0) ∧ o.2 = v + ∑ b, w b (τ.1.c (i + b) 0) (em τ.1.M[i + b]!)
  | 0, _, _, _, _, _ => .ret fun _ => by simp
  | n + 1, i, u, w, v, h => .round (fun m _ => em m) (fun x : r.Co => x ⟨0, by omega⟩) (Bal.one _) he fun m nm x => by
    rw [← List.append_nil (List.replicate n r)]
    refine (Fol.iter he em n (i + 1) _ (Fin.tail w) _ fun _ => h _).bind fun o => .ret fun τ a b => ?_
    have := b.c 0 (by omega)
    simp only [Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, Nat.add_zero, this, b.1, a.1, a.2, h, Fin.tail,
      Nat.add_right_comm i 1, add_assoc, implies_true, true_and, add_comm 1]
end CommitFirst.ByteVerifier
#print axioms CommitFirst.ByteVerifier.Fol.iter
