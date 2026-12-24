import HyperbolicNonsofic.Curvature.Combing

/-!
# A group that acts freely has no torsion

This is the usual argument that `ℤ/n` cannot act freely on an acyclic complex of dimension two, written out with
cochains. If `g` has order `n`, label the vertices modulo `n` so that `g` adds 1 to each label. The differences of the
labels form an invariant cocycle modulo `n`. Since `H² = 0`, it lifts to an invariant integer cocycle. Since `H¹ = 0`,
the lift is the coboundary of an integer function, and this is invariant because `g` has finite order. But modulo `n` it
differs from the labels by a constant, so `n = 1`.
-/

namespace HyperbolicNonsofic.TriangleComplex

open Finset

variable {V Γ : Type} [Group Γ] [MulAction Γ V] {Y : TriangleComplex V} {g : Γ} {n : ℕ}

/-- The group acts by automorphisms that preserve the types. -/
structure IsInvariant (Y : TriangleComplex V) (Γ : Type) [Group Γ] [MulAction Γ V] : Prop where
  type_smul : ∀ (g : Γ) v, Y.type (g • v) = Y.type v
  tri_smul : ∀ (g : Γ) {u v w}, Y.Tri u v w → Y.Tri (g • u) (g • v) (g • w)

theorem IsInvariant.arc_smul (h : Y.IsInvariant Γ) (g : Γ) {u v : V} : Y.Arc u v → Y.Arc (g • u) (g • v) :=
  fun ⟨_, tri⟩ => (h.tri_smul g tri).arc₁₂

theorem eq_of_forall_arc (connected : Y.graph.Connected) {α : Type} (f : V → α) (h : ∀ u v, Y.Arc u v → f u = f v)
    (u v : V) : f u = f v :=
  (connected.1 u v).apply_eq fun _ _ adj => adj.elim (h _ _) fun arc => (h _ _ arc).symm

/-- Number each orbit of `g`, starting from a chosen point in it. -/
theorem exists_label (free : ∀ (g : Γ) (v : V), g • v = v → g = 1) (g : Γ) :
    ∃ label : V → ZMod (orderOf g), ∀ v, label (g • v) = label v + 1 := by
  let start (v : V) : V := (⟦v⟧ : MulAction.orbitRel.Quotient (Subgroup.zpowers g) V).out
  have same (v) : start (g • v) = start v :=
    congrArg Quotient.out (Quotient.sound ⟨⟨g, Subgroup.mem_zpowers g⟩, rfl⟩)
  have steps (v) : ∃ k : ℤ, g ^ k • v = start v := by
    obtain ⟨⟨_, k, rfl⟩, h⟩ := Quotient.mk_out (s := MulAction.orbitRel (Subgroup.zpowers g) V) v
    exact ⟨k, h⟩
  choose k hk using steps
  refine ⟨fun v => -k v, fun v => ?_⟩
  have : g ^ (-k v + k (g • v) + 1) = 1 := free _ v <| by
    rw [zpow_add_one, zpow_add, mul_smul, mul_smul, hk, same, ← hk v, zpow_neg, inv_smul_smul]
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (orderOf_dvd_iff_zpow_eq_one.2 this)
  push_cast at this
  linear_combination -this

/-- An invariant 2-cochain is the coboundary of an invariant 1-cochain: solve for one triangle from each orbit, and add
up the translates of the solution. -/
theorem exists_invariant_primitive (hY : Y.SimplyConnected) (curved : Y.NonpositivelyCurved) (acts : Y.IsInvariant Γ)
    [NeZero n] (order : g ^ n = 1) {label : V → ZMod n} (succ : ∀ v, label (g • v) = label v + 1) (φ : V → V → V → ℤ)
    (cyclic : ∀ u v w, φ v w u = φ u v w) (invariant : ∀ u v w, φ (g • u) (g • v) (g • w) = φ u v w) :
    ∃ β : V → V → ℤ, (∀ u v, β (g • u) (g • v) = β u v) ∧ ∀ u v w, Y.Tri u v w → β u v + β v w + β w u = φ u v w := by
  let chosen (v : V) : ℤ := if Y.type v = 0 ∧ label v = 0 then 1 else 0
  have label_pow (k : ℕ) (v) : label (g ^ k • v) = label v + k := by
    induction k <;> simp [pow_succ', mul_smul, add_assoc, *]
  have φ_pow (k : ℕ) (u v w) : φ (g ^ k • u) (g ^ k • v) (g ^ k • w) = φ u v w := by
    induction k with
    | zero => simp
    | succ k ih => simp only [pow_succ', mul_smul, invariant, ih]
  have once (v) : ∑ k ∈ range n, chosen (g ^ k • v) = if Y.type v = 0 then 1 else 0 := by
    rw [sum_eq_single_of_mem (-label v).val (mem_range.2 (ZMod.val_lt _))]
    · simp [chosen, acts.type_smul, label_pow]
    refine fun k hk ne => ite_eq_right fun ⟨_, e⟩ => ne ?_
    rw [neg_eq_of_add_eq_zero_right (label_pow k v ▸ e), ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.1 hk)]
  obtain ⟨β, hβ⟩ := hY.exists_primitive curved
    (fun u v w => Multiplicative.ofAdd ((chosen u + chosen v + chosen w) * φ u v w))
    fun u v w => by rw [cyclic, ← add_rotate]
  refine ⟨fun u v => ∑ k ∈ range n, (β (g ^ k • u) (g ^ k • v)).toAdd, fun u v => ?_, fun u v w h => ?_⟩
  · have := sum_range_succ' (fun k => (β (g ^ k • u) (g ^ k • v)).toAdd) n
    simpa [sum_range_succ, order, pow_succ, mul_smul] using this.symm
  have around (k : ℕ) := congrArg Multiplicative.toAdd (hβ (acts.tri_smul (g ^ k) h))
  simp only [toAdd_mul, toAdd_ofAdd, φ_pow] at around
  simp only [← sum_add_distrib, around]
  rw [← sum_mul, sum_add_distrib, sum_add_distrib, once, once, once]
  have := h.arc₁₂.type_succ
  have := h.arc₂₃.type_succ
  split_ifs <;> omega

/-- An integer cocycle that is invariant under an element of finite order has an invariant potential. -/
theorem exists_invariant_potential (hY : Y.SimplyConnected) (acts : Y.IsInvariant Γ) [NeZero n] (order : g ^ n = 1)
    (c : V → V → ℤ) (invariant : ∀ u v, c (g • u) (g • v) = c u v)
    (cocycle : ∀ u v w, Y.Tri u v w → c u v + c v w + c w u = 0) :
    ∃ f : V → ℤ, (∀ v, f (g • v) = f v) ∧ ∀ u v, Y.Arc u v → f u + c u v = f v := by
  obtain ⟨f, hf⟩ : ∃ f : V → ℤ, ∀ u v, Y.Arc u v → f u + c u v = f v :=
    hY.exists_potential (Γ := Multiplicative ℤ) cocycle
  refine ⟨f, fun v => ?_, hf⟩
  have constant := eq_of_forall_arc hY.connected (fun v => f (g • v) - f v) fun u v arc => by
    rw [← hf u v arc, ← hf _ _ (acts.arc_smul g arc), invariant, add_sub_add_right_eq_sub]
  have steps (k : ℕ) : f (g ^ k • v) - f v = k * (f (g • v) - f v) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_smul]; push_cast; linear_combination ih + constant (g ^ k • v) v
  simpa [order, NeZero.ne n, sub_eq_zero] using steps n

/-- **A group that acts freely on a simply connected complex of nonpositive curvature is torsion-free.** -/
theorem SimplyConnected.torsionFree (hY : Y.SimplyConnected) (curved : Y.NonpositivelyCurved) (acts : Y.IsInvariant Γ)
    (free : ∀ (g : Γ) (v : V), g • v = v → g = 1) : TorsionFree Γ := by
  intro g finite
  obtain ⟨label, succ⟩ := exists_label free g
  have : NeZero (orderOf g) := ⟨finite.orderOf_pos.ne'⟩
  let ω (u v : V) : ℤ := (label v - label u).val
  have ω_invariant (u v) : ω (g • u) (g • v) = ω u v := by simp only [ω, succ, add_sub_add_right_eq_sub]
  have ω_mod (u v) : (ω u v : ZMod (orderOf g)) = label v - label u := by simp [ω]
  have divisible (u v w) : (orderOf g : ℤ) ∣ ω u v + ω v w + ω w u := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast [ω_mod]; ring
  obtain ⟨β, β_invariant, hβ⟩ := exists_invariant_primitive hY curved acts (pow_orderOf_eq_one g) succ
    (fun u v w => (ω u v + ω v w + ω w u) / orderOf g) (fun u v w => by rw [← add_rotate]) (by simp [ω_invariant])
  obtain ⟨f, f_invariant, hf⟩ := exists_invariant_potential hY acts (pow_orderOf_eq_one g)
    (fun u v => ω u v - orderOf g * β u v) (by simp [ω_invariant, β_invariant]) fun u v w h => by
      linear_combination -Int.mul_ediv_cancel' (divisible u v w) - (orderOf g : ℤ) * hβ u v w h
  obtain ⟨o⟩ := hY.connected.nonempty
  have : label (g • o) - f (g • o) = label o - f o :=
    eq_of_forall_arc hY.connected (fun v => label v - f v) (fun u v arc => by simp [← hf u v arc, ω_mod]; ring) _ _
  have one : ((1 : ℕ) : ZMod (orderOf g)) = 0 := by simpa [succ, f_invariant] using this
  simpa using (ZMod.natCast_eq_zero_iff _ _).1 one

end HyperbolicNonsofic.TriangleComplex
