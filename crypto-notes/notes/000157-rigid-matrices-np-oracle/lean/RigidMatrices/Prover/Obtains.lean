import RigidMatrices.Prover.Certificates
import RigidMatrices.Prover.Rules

/-!
# What the oracle finds

A machine *obtains* an object if, with the help of the oracle, it writes down data from which a verifier reads that
object. It can then decide any NP question about the object, write out its matrices, and obtain a witness or a largest
witness for any NP statement about it.
-/

noncomputable section

namespace RigidMatrices

open Complexity Classical

variable {α α' Γ Δ : Type} [Context Γ] [Context Δ] {e : α → Tree} {e' : α' → Tree} {T : Lang} {x : α → Γ}

/-- With an oracle for `T`, the machine computes a `code` that stores some data `s`, from which a verifier reads the
object `g s`. -/
inductive Obtains (T : Lang) (e : α → Tree) : (α → Γ) → Prop
  | mk {Δ : Type} [Context Δ] {code : α → Tree} {s : α → Δ} {g : Δ → Γ} (computed : WithOracle T e code)
    (stored : Stored code s) (hg : PolyAccessible g) (order : ∀ y, logOrder (g y) = logOrder y) :
    Obtains T e fun a => g (s a)

theorem Stored.obtains (h : Stored e x) : Obtains T e x :=
  .mk (code := e) (g := fun γ => γ) (PTime.oTime PTree.self) h .id fun _ => rfl

/-- Every counter consists of the digits of a number. -/
theorem counter_digits {l : ℕ} (y : Fin l → Bool) : ∃ w < 2 ^ l, (fun i : Fin l => w.testBit i) = y :=
  ⟨Nat.ofBits y, Nat.ofBits_lt_two_pow y, by simp⟩

namespace Obtains

/-- What a verifier reads from the object is obtained too. -/
theorem comp (h : Obtains T e x) (f : Γ → Δ) (hf : PolyAccessible f)
    (same : ∀ γ, logOrder (f γ) = logOrder γ := by exact fun _ => rfl) : Obtains T e fun a => f (x a) := by
  obtain ⟨computed, stored, hg, order⟩ := h
  exact (Obtains.mk computed stored (hf.comp _ hg order) fun y => (same _).trans (order y) :)

/-- The machine may be given any code from which it computes the old one. -/
theorem pull (h : Obtains T e x) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : Obtains T e' fun a => x (φ a) := by
  obtain ⟨computed, stored, hg, order⟩ := h
  exact ⟨OTime.pull computed φ hφ, stored.pull φ .self, hg, order⟩

/-- A property of the object may be recorded as a promise. -/
theorem subtype (h : Obtains T e x) {P : Γ → Prop} (p : ∀ a, P (x a)) :
    Obtains T e fun a => (⟨x a, p a⟩ : Subtype P) := by
  obtain @⟨Δ, _, code, s, g, computed, stored, hg, order⟩ := h
  exact .mk (s := fun a => ⟨s a, p a⟩) (g := fun y : {y // P (g y)} => (⟨g y.1, y.2⟩ : Subtype P)) computed
    ⟨stored.order, stored.small, stored.table⟩ (by checkable) fun y => order y.1

/-- The machine computes a value `f a`, and adds a table that is stored in that value. -/
theorem extend (h : Obtains T e x) {β : α → Type} [∀ a, Coded (β a)] {f : ∀ a, β a} {D : Type} [Data D] {y : α → D}
    (hf : WithOracle T e f) (hy : StoredTable (fun a => enc (f a)) fun a => Data.read (y a)) :
    Obtains T e fun a => (x a, y a) := by
  obtain @⟨Δ, _, code, s, g, computed, stored, hg, order⟩ := h
  exact .mk (code := fun a => .node (code a) (enc (f a))) (g := fun z : Δ × D => (g z.1, z.2)) (OTime.pair computed hf)
    ((stored.pull id PTree.self.fst).extend (hy.pull id PTree.self.snd)) (by checkable) fun z => order z.1

/-- Inside a loop, the machine has the index as well. -/
theorem index (h : Obtains T e x) (n : Γ → ℕ) :
    Obtains T (ext e fun a => Fin (n (x a))) fun z => (⟨x z.1, z.2⟩ : Σ γ, Fin (n γ)) := by
  have value : PTime (ext e fun a => Fin (n (x a))) fun z => z.2.val := PTime.var
  have both := (h.pull Sigma.fst ptree_ext).extend (y := fun z : Σ a, Fin (n (x a)) => z.2.val) value.oTime
    (StoredTable.number (PTime.btime PTree.self))
  exact (both.subtype (P := fun z => z.2 < n z.1) fun z => z.2.2).comp
    (fun z => (⟨z.1.1, z.1.2, z.2⟩ : Σ γ, Fin (n γ))) (by checkable)

variable (hard : HardFor NP T) (h : Obtains T e x)
include hard h

/-- The oracle answers NP questions about the object. -/
theorem decides {P : Γ → Prop} (hP : InNP P) : WithOracle T e fun a => decide (P (x a)) := by
  obtain ⟨computed, stored, hg, order⟩ := h
  exact computed.trans (hard.oTime (stored.pIn (hP.comp _ hg order)))

/-- The oracle finds a small number that a verifier can find. -/
theorem number {n : Γ → ℕ} (hn : PolyAccessible n) (small : PolySize n) : WithOracle T e fun a => n (x a) := by
  obtain @⟨Δ, _, code, s, g, computed, stored, hg, order⟩ := h
  obtain ⟨N, hN, le⟩ := stored.exists_bound (small.comp g order)
  replace hn := hn.comp g hg order
  have threshold := ((stored.pull (e' := withNumber code) Sigma.fst ptree_ext).extend (x := fun z => z.2.val)
    (.number (.val .var))).pIn (P := fun z => z.2 ≤ n (g z.1)) (by checkable)
  have unary := (binary_search hard hN.btime le threshold).apply (fun a w => min w.val (N a))
    (.minBinary (.val .var) hN.weaken)
  exact computed.trans (unary.congr fun a => (min_eq_left (le a)).symm)

variable {F : Type} [Coded F] [Data F] [Word F] [Finite F]

/-- The oracle finds an element of a fixed finite type that a verifier can find. -/
theorem letter {f : Γ → F} (hf : PolyAccessible f) : WithOracle T e fun a => f (x a) := by
  have := Fintype.ofFinite F
  obtain ⟨q, ⟨number⟩⟩ : ∃ q, Nonempty (F ≃ Fin q) := ⟨_, ⟨Fintype.equivFin F⟩⟩
  have found : WithOracle T e fun a => number (f (x a)) := h.number hard
    (.cases (fun y _ => (number y).val) f hf fun _ => .const) ((AtMost.const (k := q)).of_le _ fun _ => Fin.is_le')
  exact (OTime.apply found (fun _ => number.symm) (.of_finite _)).congr (by simp)

/-- The machine writes out a matrix whose entries a verifier can find. -/
theorem matrix {n : Γ → ℕ} {M : ∀ γ, Square (n γ) F} (hn : PolyAccessible n) (small : PolySize n)
    (hM : PolyAccessible M) : WithOracle T e fun a => (⟨n (x a), M (x a)⟩ : Σ n, Square n F) :=
  have order := h.number hard hn small
  have entry := ((h.index n).index fun z => n z.1).letter hard (f := fun z => M z.1.1 z.1.2 z.2) (by checkable)
  OTime.pair order <| order.array (f := fun a u v => M (x a) u v) <|
    WithOracle.array (OTime.pull order Sigma.fst ptree_ext) entry

/-- **Prefix search.** The oracle finds a certificate, which describes a table, which is read as a witness. -/
theorem witness {D : Γ → Type} [∀ γ, Data (D γ)] {R : ∀ γ, D γ → Prop} (hD : Guessable .poly D)
    (hR : InNP fun z : Σ γ, D γ => R z.1 z.2) (solvable : ∀ a, ∃ y, R (x a) y) :
    ∃ y : ∀ a, D (x a), (Obtains T e fun a => (⟨x a, y a⟩ : Σ γ, D γ)) ∧ ∀ a, R (x a) (y a) := by
  obtain @⟨Δ, _, code, s, g, computed, stored, hg, order⟩ := h
  replace hD := hD.comp g hg order
  obtain ⟨⟨pick, hpick, good⟩, b, hb, short⟩ := And.intro (hD.decode fun y => R (g y)) hD.short
  let decode (z : {z : Δ × Table // Nonempty (D (g z.1))}) : Σ γ, D γ := ⟨g z.1.1, pick z.1.1 z.1.2 z.2⟩
  have reads : PolyAccessible decode := by checkable
  have valid : InNP fun z : Δ × Table => ∃ inhabited, R (g z.1) (pick z.1 z.2 inhabited) :=
    .andThen (by checkable [hD.nonempty]) (hR.comp decode reads fun z => order z.1.1)
  obtain ⟨C⟩ := stored.certificates valid hb
  obtain ⟨w, hw, passes⟩ := exists_largest hard C.bound_known C.test.pIn fun a => C.complete a fun B fits =>
    (solvable a).elim fun y r => ⟨⟨Data.read y⟩, short _ B fits y, ⟨y⟩, good _ y r⟩
  have both : Obtains T e fun a => (s a, C.table a (w a)) := .mk (g := fun z => z) (computed.trans hw.keep)
    ((stored.pull id PTree.self.fst).extend (C.table_known.pull (fun a => ⟨a, ⟨w a⟩⟩) .self)) .id fun _ => rfl
  have found (a : α) := C.sound a (w a) (passes a).2.1
  exact ⟨_, (both.subtype fun a => (found a).1).comp decode reads fun z => order z.1.1, fun a => (found a).2⟩

/-- **Binary search** for the largest value of a counter that has a property in NP. -/
theorem largest {l : Γ → ℕ} {R : ∀ γ, (Fin (l γ) → Bool) → Prop} (hl : PolyAccessible l) (small : PolySize l)
    (hR : InNP fun z : Σ γ, Fin (l γ) → Bool => R z.1 z.2) (solvable : ∀ a, ∃ y, R (x a) y) :
    ∃ y : ∀ a, Fin (l (x a)) → Bool, (Obtains T e fun a => (⟨x a, y a⟩ : Σ γ, Fin (l γ) → Bool)) ∧
      ∀ a, R (x a) (y a) ∧ ∀ z, R (x a) z → Nat.ofBits z ≤ Nat.ofBits (y a) := by
  let counter (z : Γ × Table) : Σ γ, Fin (l γ) → Bool := ⟨z.1, fun i => decide (z.2.get i = 1)⟩
  have reads : PolyAccessible counter := by checkable
  have bit (b : Bool) : decide (b.toNat = 1) = b := by cases b <;> rfl
  -- It is enough to find the number that the counter spells.
  suffices ∃ w : α → ℕ, (WithOracle T e fun a => Binary.mk (w a)) ∧ ∀ a, w a ≤ 2 ^ l (x a) - 1 ∧
      (R (x a) fun i => (w a).testBit i) ∧ ∀ v ≤ 2 ^ l (x a) - 1, (R (x a) fun i => v.testBit i) → v ≤ w a by
    obtain ⟨w, hw, best⟩ := this
    refine ⟨fun a i => (w a).testBit i, ?_, fun a => ⟨(best a).2.1, fun z r => ?_⟩⟩
    · simpa only [counter, bit] using
        (h.extend (y := fun a => Table.mk fun k => ((w a).testBit k).toNat) hw (.digits PTree.self)).comp counter reads
    · obtain ⟨v, lt, rfl⟩ := counter_digits z
      rw [Nat.ofBits_testBit, Nat.ofBits_testBit, Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt (by have := (best a).1; omega)]
      exact (best a).2.2 v (by omega) r
  have length := h.number hard hl small
  obtain @⟨Δ, _, code, s, g, computed, stored, hg, order⟩ := h
  let code' (a : α) : Tree := .node (code a) (enc (l (g (s a))))
  have digits := (stored.pull (e' := withNumber code') Sigma.fst PTree.self.fst.fst).extend
    (x := fun z => Table.mk fun k => (z.2.val.testBit k).toNat) (.digits (.val .var))
  have candidates := digits.pIn
    ((hR.comp counter reads).comp (fun z : Δ × Table => (g z.1, z.2)) (by checkable) fun z => order z.1)
  simp only [counter, bit] at candidates
  refine (exists_largest (q := fun a v => R (g (s a)) fun i => v.testBit i) hard
    (((BTime.const 2).powNat (k := fun a => l (g (s a))) (ptime_last_result code _)).subNat (.const 1)) candidates
    fun a => ?_).imp fun w found => ⟨WithOracle.trans (code := code') (OTime.pair computed length) found.1, found.2⟩
  obtain ⟨y, r⟩ := solvable a
  obtain ⟨v, lt, rfl⟩ := counter_digits y
  exact ⟨v, Nat.le_sub_one_of_lt lt, r⟩

end Obtains

end RigidMatrices
