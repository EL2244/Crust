import AnyHardCode.Calculus.Logic

/-! # Linear maps of sharings

Bob can scale, copy and regroup the shares that he holds. With the rule for sums, he can apply any linear map that puts
each term on a line which follows from the line of its share. -/

noncomputable section
namespace AnyHardCode
open Complexity

variable {F : Type} [Field F] [Fintype F] [Coded F] {ι κ τ : Type} [Fintype ι] [Coded ι] [Fintype κ] [Coded κ] [Fintype τ]
  [Coded τ]

/-- Regrouping multiples of the shares under two layers of gates. -/
@[efficient] def nest {σ : κ → Type} [∀ k, Fintype (σ k)] [∀ k, Coded (σ k)] (Ξ : Gate F ι) (A : ι → Line F) (Ξ' : Gate F κ)
    (Θ : ∀ k, Gate F (σ k)) (source : ∀ k, σ k → ι) (coef : ∀ k, σ k → F)
    (maps : ∀ s c, Ξ.Shares s c → ∃ c', Ξ'.Shares s c' ∧ ∀ k, (Θ k).Shares (c' k) fun t => coef k t * c (source k t)) :
    gate Ξ A ⊢ gate Ξ' fun k => gate (Θ k) fun t => A (source k t) :=
  .convert _ _ (fun d => (Law.pi fun k => Law.pi fun t => (A (source k t)).rewrite (coef k t) 0 (part d (source k t))).map
    fun r => join Ξ' _ (inClear d) fun k => join (Θ k) (fun t => A (source k t)) 0 (r k)) fun v d h _ mem => by
    obtain ⟨c, shares, holds⟩ := holds_parts h
    obtain ⟨c', outer, inner⟩ := maps _ _ shares
    simp only [Law.mem_support_map, Law.mem_support_pi] at mem
    obtain ⟨r, hr, rfl⟩ := mem
    exact holds_join outer fun k => holds_join ((inner k).congr (sub_zero _) fun _ => rfl) fun t => (holds _).rewrite (hr k t)

/-- **The linear rule.** Each term `t` moves a multiple of the share `source t` to the input `target t`. -/
@[efficient] def linear [DecidableEq κ] (Ξ : Gate F ι) (Ξ' : Gate F κ) {A : ι → Line F} {B : κ → Line F} (source : τ → ι)
    (target : τ → κ) (coef : τ → F) (d : ∀ t, A (source t) ⊢ B (target t))
    (maps : ∀ s c, Ξ.Shares s c → Ξ'.Shares s fun k => ∑ t, if target t = k then coef t * c (source t) else 0) :
    gate Ξ A ⊢ gate Ξ' B :=
  nest Ξ (fun i => A i) Ξ' (fun k => .any F {t // target t = k}) (fun _ t => source t.1) (fun _ t => coef t.1)
    (fun s c h => ⟨_, maps s c h, fun k => by
      rw [Gate.shares_any, ← Finset.sum_filter]
      exact (Finset.sum_subtype _ (by simp) fun t => coef t * c (source t)).symm⟩) ≫
  inGate Ξ' fun k => byCases fun t : {t // target t = k} => (d t.1).cast rfl (congrArg B t.2)

/-- Changing the gate to one with more sharings. -/
@[efficient] def relax (Ξ Ξ' : Gate F ι) (A : ι → Line F) (more : ∀ s c, Ξ.Shares s c → Ξ'.Shares s c) :
    gate Ξ A ⊢ gate Ξ' A :=
  .convert _ _ (fun d => .pure (join Ξ' A (inClear d) fun i => part d i)) fun v d h _ mem => by
    obtain ⟨c, shares, holds⟩ := holds_parts h
    obtain rfl : _ = join Ξ' A (inClear d) fun i => part d i := by simpa using mem
    exact holds_join (more _ _ shares) holds

/-- New inputs that carry the true line may have any shares. -/
@[efficient] def annotate [DecidableEq ι] [DecidableEq κ] (Ξ : Gate F ι) (Ξ' : Gate F (ι ⊕ κ)) (A : ι → Line F)
    (extend : ∀ s c, Ξ.Shares s c → ∃ c', Ξ'.Shares s (Sum.elim c c')) :
    gate Ξ A ⊢ gate Ξ' (Sum.elim A fun _ => .blank F) :=
  nest Ξ (fun i => A i) Ξ' (fun k => .all F {i // Sum.inl i = k}) (fun _ i => i.1) (fun _ _ => 1)
    (fun s c h => (extend s c h).elim fun _ h' => ⟨_, h', fun _ => Gate.shares_all.2 (by rintro ⟨i, rfl⟩; simp)⟩) ≫
  inGate Ξ' fun k =>
    Derivation.onSum (A := fun k : ι ⊕ κ => ⋀ j : {j // Sum.inl j = k}, A j.1) (B := Sum.elim A fun _ => .blank F)
    (fun i => conjunct (fun j : {j // Sum.inl j = (.inl i : ι ⊕ κ)} => A j.1) ⟨i, rfl⟩) (fun _ => toBlank _) k

section
variable {σ : ι → Type} [∀ i, Fintype (σ i)] [∀ i, Coded (σ i)]

/-- The sharings of 1 for this gate are the ways to choose all the shares in two layers of gates, given that the inner
gates have the parts `t` in the clear. -/
@[efficient] def explanations (Ξ : Gate F ι) (Θ : ∀ i, Gate F (σ i)) (t : ι → F) : Gate F (Option ι ⊕ Σ i, σ i) :=
  Ξ.pullback (fun _ w => w (.inl none)) (fun _ w i => w (.inl (some i))) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) ⊓
  ⨅ i, (Θ i).pullback (fun z w => w (.inl (some i)) - z * t i) (fun _ w j => w (.inr ⟨i, j⟩))
    (fun _ _ _ _ _ _ => by ring) fun _ _ _ _ _ _ => rfl

/-- Two layers of gates as one. Bob subtracts one explanation of the parts in the clear. -/
@[efficient] def flatten (Ξ : Gate F ι) (Θ : ∀ i, Gate F (σ i)) (A : ∀ i, σ i → Line F) (Ξ' : Gate F κ) (outer : κ → ι)
    (inner : ∀ k, σ (outer k))
    (maps : ∀ s c (c' : ∀ i, σ i → F), Ξ.Shares s c → (∀ i, (Θ i).Shares (c i) (c' i)) →
      Ξ'.Shares s fun k => c' (outer k) (inner k)) :
    (gate Ξ fun i => gate (Θ i) fun j => A i j) ⊢ gate Ξ' fun k => A (outer k) (inner k) :=
  .convert _ _ (fun d => (Law.pure (explanations Ξ Θ fun i => inClear (part d i)).witness).bind fun w =>
    (Law.pi fun k => (A (outer k) (inner k)).rewrite 1 (-w (.inr ⟨outer k, inner k⟩)) (part (part d (outer k)) (inner k))).map
      fun r => join Ξ' (fun k => A (outer k) (inner k)) (inClear d + w (.inl none)) r) fun v d h _ mem => by
    obtain ⟨c, top, holds⟩ := holds_parts h
    choose c' below leaves using fun i => holds_parts (holds i)
    have explains := Gate.shares_witness (Ξ := explanations Ξ Θ fun i => inClear (part d i)) (s := 1)
      (c := Sum.elim (·.elim (v - inClear d) c) fun p => c' p.1 p.2) (by simpa [explanations] using ⟨top, below⟩) one_ne_zero
    generalize (explanations Ξ Θ fun i => inClear (part d i)).witness = w at explains mem
    simp only [explanations, Gate.shares_inf, Gate.shares_iInf, Gate.shares_pullback] at explains
    simp only [Law.pure_bind, Law.mem_support_map, Law.mem_support_pi] at mem
    obtain ⟨r, hr, rfl⟩ := mem
    have shares := maps _ _ (fun i j => c' i j - w (.inr ⟨i, j⟩)) (top.sub explains.1) fun i =>
      ((below i).sub (explains.2 i)).congr (by ring) fun _ => rfl
    exact holds_join (shares.congr (by ring) fun _ => rfl) fun k => (leaves _ _).rewrite (hr k)

end

end AnyHardCode
