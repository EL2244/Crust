import StatelessSigner.Correctness
/-! The trace property on edges, and free evaluations. -/
open Finset BigOperators
namespace HashSigs
namespace Abs
variable {Ad Sec Val Out : Type} (A : Abs Ad Sec Val Out)
/-- An edge: a chain address at its digit, or an unopened FORS leaf. -/
def edge (V : Ad → Out) (Op : Set Sec) (T : Ad) : Prop :=
  A.chainEdge V T ∨ ∃ s, A.isF s ∧ s ∉ Op ∧ T = A.leaf s
def EdgeAt (V : Ad → Out) (Op : Set Sec) (ev : Ad → List Val → Out → Prop) (T : Ad) (z : Val) : Prop :=
  ∃ o, ev T [z] o ∧ A.hit V T o ∧ A.edge V Op T
theorem desc_cases {V S ev D} (h : A.Desc V S ev D) (Op : Set Sec) :
    A.Inner V S ev ∨ (∃ T z, A.EdgeAt V Op ev T z) ∨ A.sel D ⊆ Op := by
  rcases h with h | ⟨T, z, o, a, b, c⟩ | h
  · exact .inl h
  · exact .inr (.inl ⟨T, z, o, a, b, .inl c⟩)
  · by_cases hc : A.sel D ⊆ Op
    · exact .inr (.inr hc)
    obtain ⟨s, a, b⟩ := Set.not_subset.1 hc
    obtain ⟨z, o, c, d⟩ := h s a
    exact .inr (.inl ⟨_, z, o, c, d, .inr ⟨s, A.sel_F _ _ a, b, rfl⟩⟩)
theorem edge_pub {V Op T} (h : A.edge V Op T) : ¬ A.hid V (.inl T) := by
  rcases h with h | ⟨s, a, _, rfl⟩
  · exact h.1
  · intro h
    obtain ⟨c, h1, _, h3⟩ := A.hid_up _ _ h
    rw [A.leaf_kids s a, List.mem_singleton] at h1; exact h3 s h1 a
/-- Public values decide Inner and the pairs (T, z) of Edge. -/
theorem public_only {V V' : Ad → Out} {S S' : Sec → Val} (hV : ∀ T, ¬ A.hid V (.inl T) → V' T = V T)
    (hS : ∀ s, ¬ A.hid V (.inr s) → S' s = S s) (ev Op) :
    (A.Inner V' S' ev ↔ A.Inner V S ev) ∧ A.EdgeAt V' Op ev = A.EdgeAt V Op ev := by
  have hh := A.hid_congr V V' hV
  constructor
  · unfold Inner; rw [hh]
    refine exists₃_congr fun T M o => and_congr_right fun _ => ?_
    by_cases h : ∀ c ∈ A.kids T, ¬ A.hid V c
    · rw [A.hit_congr V V' T hV fun hT => by obtain ⟨c, a, b, _⟩ := A.hid_up V T hT; exact h c a b,
        A.msg_congr (V := V) (S := S)]
      rintro (c | c) hc
      · exact congrArg A.tr (hV c (h _ hc))
      · exact hS c (h _ hc)
    · simp only [h, false_and, and_false]
  · have he : A.edge V' Op = A.edge V Op := by unfold edge chainEdge; rw [hh]
    funext T z; unfold EdgeAt; rw [he]
    by_cases h : A.edge V Op T
    · rw [A.hit_congr V V' T hV (A.edge_pub h)]
    · simp only [h, and_false]
end Abs
namespace Par
variable {Γ Val Out Y : Type} {π : Par Γ Val Out Y} [Inhabited Γ] [Inhabited Val]
theorem forgery_case_split {P R M : Type} (H : P → Addr Γ → List Val → Out) (H8 : P → R → Out → M → Out)
    (p S m σ) (Op : Set Sec) (hv : π.Vf H H8 (π.vkOf H p S) m σ) :
    let V := π.graph.tab (H p) S
    let E := π.VfT H H8 (π.vkOf H p S) m σ
    (σ.1 ≠ p ∧ ∃ x, E.getLast? = some (π.top, x) ∧ H σ.1 π.top x = π.vkOf H p S) ∨
    σ.1 = p ∧ (π.abs.Inner V S (π.evOf (H p) E) ∨ (∃ T z, π.abs.EdgeAt V Op (π.evOf (H p) E) T z) ∨
      π.sel (H8 p σ.2.1 (π.vkOf H p S) m) ⊆ Op) := by
  by_cases hp : σ.1 = p
  · subst hp; exact .inr ⟨rfl, π.abs.desc_cases (π.descent _ _ _ S _ hv) Op⟩
  · obtain ⟨x, a, _, b⟩ := π.vf_last _ _ _ _ hv; exact .inl ⟨hp, x, a, b⟩

open Classical in
/-- Each evaluation of Vf on a signature gives a public value of the table. -/
theorem free_eval {h V S D b} (hV : ∀ T, V T = h T (π.graph.msg V S T)) (hs : π.signT V S D = some b) :
    ∀ e ∈ π.trace h b.raw D, ¬ π.hid V (.inl e.1) ∧ h e.1 e.2 = V e.1 := by
  unfold signT at hs
  split_ifs at hs with hg
  cases hs
  have cl : ∀ (ad : ℕ → ℕ → Addr Γ) (path x n),
      (∀ j β, π.kids (ad (j + 1) β) = [.inl (ad j (2 * β)), .inl (ad j (2 * β + 1))]) →
      (∀ j β, ¬ π.hid V (.inl (ad j β))) → (∀ j < n, path j = π.tr (V (ad j (sib (x / 2 ^ j))))) →
      ∀ e ∈ π.climbT h ad path x (V (ad 0 x)) n, ¬ π.hid V (.inl e.1) ∧ h e.1 e.2 = V e.1 := by
    intro ad path x n a b c e he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    have := List.mem_range.1 hj
    exact ⟨b _ _, climb_ok hV ad path x (j + 1) a fun i hi => c i (by omega)⟩
  have wk : ∀ l α i p, p ≤ π.dgt V l α i → ∀ e ∈ π.walkT h l α i p (π.graph.cell V S (π.xc l α i p)),
      ¬ π.hid V (.inl e.1) ∧ h e.1 e.2 = V e.1 := by
    intro l α i p
    induction p with
    | zero => intro _ e he; cases he
    | succ p ih =>
      intro hp e he
      have hw : p < π.w := hp.trans (π.dgt_le _ _ _ _)
      have e1 : h (.chain l α i p) [π.graph.cell V S (π.xc l α i (p + 1))] = _ := (hV (.chain l α i p)).symm
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨fun x => absurd x.1 (by omega), e1⟩
      · refine ih (by omega) e ?_
        rw [show π.xc l α i p = .inl (.chain l α i p) from if_pos hw]; rw [e1] at he; exact he
  generalize hσ : Body.raw (π := π) _ = σ
  have f1 : ∀ i < π.k, σ.fs i = S (.fors (π.idx D) i (π.lf D i)) := fun i hi => by simp [← hσ, Body.raw, hi]
  have f2 : ∀ i < π.k, ∀ j < π.a, σ.fp i j = π.tr (V (.fnode (π.idx D) i j (sib (π.lf D i / 2 ^ j)))) :=
    fun i hi j hj => by simp [← hσ, Body.raw, hi, hj]
  have h1 : ∀ l < π.L, π.gs V l (π.al (π.idx D) (l + 1)) = some (σ.ctr l) :=
    fun l hl => by simp [← hσ, Body.raw, hl]
  have h2 : ∀ l < π.L, ∀ i < π.v, σ.xs l i = π.graph.cell V S
      (π.xc l (π.al (π.idx D) (l + 1)) i (π.dgt V l (π.al (π.idx D) (l + 1)) i)) :=
    fun l hl i hi => by simp [← hσ, Body.raw, hl, hi]
  have h3 : ∀ l < π.L, ∀ j < π.hs l,
      σ.path l j = π.tr (V (.node l j (sib (π.al (π.idx D) (l + 1) / 2 ^ j)))) :=
    fun l hl j hj => by simp [← hσ, Body.raw, hl, hj]
  have f3 : ∀ i < π.k, π.fleafO h σ D i = V (.fnode (π.idx D) i 0 (π.lf D i)) := fun i hi => by
    rw [fleafO, f1 i hi]; exact (hV (.fnode (π.idx D) i 0 (π.lf D i))).symm
  have f4 : h (.fkey (π.idx D)) (π.froots h σ D) = V (.fkey (π.idx D)) := by
    rw [hV (.fkey _)]; congr 1
    simp only [froots, Graph.msg, graph, kids, List.map_map]
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    rw [f3 i hi, climb_ok hV (.fnode (π.idx D) i) _ _ _ (fun _ _ => rfl) (f2 i hi),
      Nat.div_eq_of_lt (π.lf_lt D i)]; rfl
  have up : ∀ l ≤ π.L, ∀ e ∈ π.upT h σ l (π.al (π.idx D) l) (V (π.root l (π.al (π.idx D) l))),
      ¬ π.hid V (.inl e.1) ∧ h e.1 e.2 = V e.1 := by
    intro l
    induction l with
    | zero => intro _ e he; cases he
    | succ l ih =>
      intro hl e he
      set α := π.al (π.idx D) (l + 1)
      have hy0 : h (.dg l α (σ.ctr l)) [π.tr (V (π.root (l + 1) α))] = _ := (hV (.dg l α (σ.ctr l))).symm
      have hy : ∀ i, π.digit (π.yv h σ l α (V (π.root (l + 1) α))) i = π.dgt V l α i := fun i => by
        rw [yv, hy0]; simp only [dgt, α, h1 l hl]
      have he' : π.endsV h σ l α (V (π.root (l + 1) α)) = (π.ends l α).map (π.graph.cell V S) := by
        simp only [endsV, ends, List.map_map]
        refine List.map_congr_left fun i hi => ?_
        rw [hy, h2 l hl i (List.mem_range.1 hi)]
        exact walk_ok hV _ _ _ _ (π.dgt_le _ _ _ _)
      have h0 : h (.leaf0 l α) ((π.endsV h σ l α (V (π.root (l + 1) α))).take π.sp) = V (.leaf0 l α) := by
        rw [he', ← List.map_take]; exact (hV (.leaf0 l α)).symm
      have hm : h (.node l 0 α) (π.leafM h σ l α (V (π.root (l + 1) α))) = V (.node l 0 α) := by
        rw [hV (.node l 0 α), leafM, h0, he', ← List.map_drop]; rfl
      rw [upT, layer, layerT, hm, climb_ok hV (.node l) _ _ _ (fun _ _ => rfl) (h3 l hl), al_succ hl] at he
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range] at he
      rcases he with rfl | (⟨i, hi, he⟩ | rfl | rfl | he) | he
      · exact ⟨id, hy0⟩
      · rw [hy, h2 l hl i hi] at he; exact wk _ _ _ _ le_rfl e he
      · exact ⟨id, h0⟩
      · exact ⟨id, hm⟩
      · exact cl (.node l) _ _ _ (fun _ _ => rfl) (fun _ _ => id) (h3 l hl) e he
      · refine ih (by omega) e ?_
        rwa [root, if_pos (show l < π.L from hl)]
  intro e he
  simp only [trace, forsT, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with (⟨i, hi, rfl | he⟩ | rfl) | he
  · exact ⟨id, f3 i hi⟩
  · rw [f3 i hi] at he
    exact cl (.fnode (π.idx D) i) _ _ _ (fun _ _ => rfl) (fun _ _ => id) (f2 i hi) e he
  · exact ⟨id, f4⟩
  · refine up π.L le_rfl e ?_
    rwa [show π.al (π.idx D) π.L = π.idx D by simp [al], root, if_neg (lt_irrefl _), ← f4]
end Par
end HashSigs
