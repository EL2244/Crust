import NoAdvice.Circuits.Layered

/-! # The levels of the weak function, and of a shallow label

A written quadratic circuit is copied onto the wires of a layered circuit. For shallow labels, the circuit of the weak
function is copied once for every call, and two more levels combine the results. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif Classical

variable {α : Type} {e : α → Unif.Tree} {A O Q I N : α → Type} [∀ a, Coded (A a)] [∀ a, Fintype (A a)]
  [∀ a, Coded (O a)] [∀ a, Fintype (O a)] [∀ a, Coded (Q a)] [∀ a, Coded (N a)] [∀ a, Fintype (N a)]
  {inp : ∀ a, N a → I a} {d D S κ π : α → ℕ} {u : ∀ a, (Q a → F2) × (I a → F2) → A a → F2} {pos : ∀ a, A a → N a}

/-- An affine map in front of a quadratic circuit costs nothing (in Lemma 17.1(a) of the paper). -/
theorem UTower.after_affine {X Y : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (Idx (X a))] [∀ a, Bits (Y a)]
    [∀ a, Coded (Idx (Y a))] {f : ∀ a, X a → F2} {g : ∀ a, Y a → X a} (h : UTower e f D S) (hg : UAffine e g)
    (hY : Unif.Listed e fun a => Idx (Y a)) : UTower e (fun a y => f a (g a y)) D S :=
  let ⟨W, coded, finite, base, c, out, hW, hbase, hc, hout, eq⟩ := h
  ⟨W, coded, finite, fun a y => base a (g a y), c, out, hW, hbase.comp hg hY, hc, hout,
    fun a => ⟨(eq a).1, fun _ => (eq a).2 _⟩⟩

/-- A function with a quadratic circuit of depth D is put on the wire top, D + k + 2 levels further up. -/
theorem Reaches.tower {g : ∀ a, (A a → F2) → F2} (h : Reaches e inp d u pos) (hg : UTower e g D S) (top : ∀ a, N a)
    (htop : PTime e top) (hN : Unif.Listed e N) (hd : PTime e d) (hD : PTime e D) (room : ∀ a, S a ≤ Fintype.card (N a))
    (k : ℕ) : Reaches e inp (fun a => d a + 1 + D a + 1 + k) (fun a x (_ : Unit) => g a (u a x)) fun a _ => top a := by
  obtain ⟨W, _, _, base, c, out, hW, hbase, hc, hout, eq⟩ := hg
  obtain ⟨σ, hσ⟩ := hW.exists_embedding hN fun a => by simpa using (eq a).1.trans (room a)
  have wires := h.steps (fun a j x => towerWires (c a) (base a (u a x)) j) (.of_affine hbase h.1.listed)
    ⟨fun j => c j.1 j.2, hc.unlam, fun _ _ _ => rfl⟩ _ (fun a => (σ a).injective) hσ hN hd D
  simp only [← (eq _).2]
  exact wires.step (.of_affine (g := fun a z (_ : Unit) => z (out a)) (by ptime) hW) _ (fun _ _ _ _ => rfl)
    (by ptime) hN (by ptime) k

/-- Shallow functions ψ are computed side by side. Their values, spread out by `name`, are put on the wires out. -/
theorem Reaches.shallow {O' : α → Type} [∀ a, Coded (O' a)] [∀ a, Fintype (O' a)] {f : ∀ a, V (κ a) → V (π a) → F2}
    {ψ : ∀ a, (A a → F2) → O a → F2} (h : Reaches e inp d u pos)
    (hψ : Shallow (ext e O) (fun o => f o.1) fun o z => ψ o.1 z o.2)
    (hf : UTower e (fun a (p : V (κ a) × V (π a)) => f a p.1 p.2) D S) (name : ∀ a, O a → O' a) (out : ∀ a, O' a → N a)
    (inj : ∀ a, Function.Injective (out a)) (hname : PTime e name) (hout : PTime e out) (hN : Unif.Listed e N)
    (hd : PTime e d) (hD : PTime e D) (room : ∀ a, Fintype.card (O a) * 8 * (S a + 3) ≤ Fintype.card (N a)) (k : ℕ) :
    Reaches e inp (fun a => d a + 1 + D a + 1 + 0 + 1 + k) (fun a x => spread (name a) (ψ a (u a x))) out := by
  obtain ⟨W, _, _, base, c, top, hW, hbase, hc, htop, eq⟩ := hf
  obtain ⟨l, arg, hl, harg, sum⟩ := hψ
  have hA := h.1.listed
  have hO := hname.listed
  obtain ⟨σ, hσ⟩ := Unif.Listed.exists_embedding (ι := fun a => (O a × Call) × (W a ⊕ Fin 3)) (by ptime) hN
    fun a => le_trans (by simpa using Nat.mul_le_mul_left (Fintype.card (O a) * 8) (Nat.add_le_add_right (eq a).1 3))
      ((room a).trans Nat.card_eq_fintype_card.ge)
  have := hσ.unlam
  have code : PTree (ext e fun a => (O a × Call) × (W a ⊕ Fin 3))
    fun b => ext (ext e O) (fun _ => Call) ⟨⟨b.1, b.2.1.1⟩, b.2.1.2⟩ := by ptree
  have parts := hl.pull _ code
  have bases := (hbase.pull _ ptree_ext).comp (harg.pull _ code) (by ptime)
  -- Every call of f runs on its own wires, and its three affine parts are carried along.
  have calls := h.steps (fun a j x (b : (O a × Call) × (W a ⊕ Fin 3)) =>
      b.2.elim (towerWires (c a) (base a (arg ⟨a, b.1.1⟩ b.1.2 (u a x))) j) (l ⟨a, b.1.1⟩ b.1.2 (u a x)))
    (.of_affine (g := fun a z (b : (O a × Call) × (W a ⊕ Fin 3)) =>
      b.2.elim (base a (arg ⟨a, b.1.1⟩ b.1.2 z)) (l ⟨a, b.1.1⟩ b.1.2 z)) (by dsimp only at parts bases; ptime) hA)
    (.of_terms (fun j b (p : Option (W j.1) × Option (W j.1)) =>
        b.2.elim (fun w => (c j.1 j.2 w p.1 p.2, p.1.map fun w => (b.1, .inl w), p.2.map fun w => (b.1, .inl w)))
          fun _ => (if p = (none, none) then 1 else 0, some b, none)) (by ptime) (by ptime) (by ptime) (by
      rintro j x ⟨t, w | i⟩
      · exact (Fintype.sum_prod_type' _).symm.trans (Finset.sum_congr rfl (by rintro ⟨_ | _, _ | _⟩ _ <;> rfl))
      · simp))
    _ (fun a => (σ a).injective) hσ hN hd D
  -- The next level multiplies the two factors that select a row.
  have products := calls.step (v := fun a x (b : (O a × Call) × Fin 3) =>
      if b.2 = 0 then l ⟨a, b.1.1⟩ b.1.2 (u a x) 0 * l ⟨a, b.1.1⟩ b.1.2 (u a x) 1
      else if b.2 = 1 then l ⟨a, b.1.1⟩ b.1.2 (u a x) 2
      else f a (arg ⟨a, b.1.1⟩ b.1.2 (u a x)).1 (arg ⟨a, b.1.1⟩ b.1.2 (u a x)).2)
    (.of_terms (fun a b (_ : Unit) => (1, if b.2 = 0 then (some (b.1, .inr 0), some (b.1, .inr 1))
        else (some (b.1, if b.2 = 1 then .inr 2 else .inl (top a)), none))) (by ptime) (.const _) (by ptime)
      fun a x b => by split_ifs <;> simp [(eq a).2])
    (fun a b => σ a (b.1, .inr b.2)) (fun a => (σ a).injective.comp (Function.injective_id.prodMap Sum.inr_injective))
    (by ptime) hN (by ptime) 0
  -- The last level adds up the terms of each function.
  refine products.step (.of_terms (fun a o (t : (O a × Call) × Bool) =>
      (if name a t.1.1 = o then 1 else 0, some (t.1, 0), some (t.1, if t.2 then 1 else 2)))
      (by ptime) (by ptime) (by ptime) fun a x o => ?_)
    out inj hout hN (show PTime e fun a => d a + 1 + D a + 1 by ptime) k
  rw [spread, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases same : name a i = o
  · rw [ite_eq_left same]
    exact (sum ⟨a, i⟩ _).trans (Finset.sum_congr rfl fun t _ => by simp [same, mul_add])
  · simp [same]

end NoAdvice
