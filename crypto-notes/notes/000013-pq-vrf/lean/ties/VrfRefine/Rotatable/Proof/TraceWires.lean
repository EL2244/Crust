import VrfRefine.Rotatable.Proof.List.Weights
/-! # Kept wires, last uses and free registers -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Finset
open Rust
open Common (Bytes)
attribute [-step] alloc.vec.Vec.index_usize_spec alloc.vec.Vec.index_mut_usize_spec Slice.index_usize_spec Slice.update_spec
  Slice.index_mut_usize_spec Array.index_usize_spec Array.update_spec Array.index_mut_usize_spec Usize.ShiftLeft_spec
open At
variable {c : list.circuit.Circuit} {rows keys top e : ℕ} {x : Built} {t : list.trace.Trace} {V : ℕ → ℕ → K}

/-- The wires that the sumcheck reads: outputs, and operands of deeper gates, but for key bits that are only added. -/
def Kept (x : Built) (n : ℕ) : Prop := n < x.1.length ∧ (n ∈ x.2 ∨ ∃ g < x.1.length, 2 ≤ x.1[g]!.kind ∧
  (x.1[g]!.left = n ∨ x.1[g]!.right = n) ∧ x.1[n]!.depth < x.1[g]!.depth ∧ ¬ (x.1[n]!.kind = 1 ∧ x.1[g]!.kind = 2))
/-- The gate g reads wire n. -/
def Feeds (x : Built) (n g : ℕ) : Prop := g < x.1.length ∧ 2 ≤ x.1[g]!.kind ∧ (x.1[g]!.left = n ∨ x.1[g]!.right = n)

/-! ## Registers -/
/-- The wires below k have the registers T, below the count, and no wire that a gate from k' on reads has a free one. -/
structure Alloc (R : ℕ → ℕ → Prop) (k k' : ℕ) (T : ℕ → U32) (free : List U32) (count : ℕ) : Prop where
  (used : ∀ n < k, (T n).val < count) (spare : ∀ r ∈ free, r.val < count) (nodup : free.Nodup)
  safe : ∀ m < k, ∀ n < m, ∀ g, m < g → R n g → T m ≠ T n
  live : ∀ n < k, ∀ g, k' ≤ g → R n g → T n ∉ free
section
variable {R : ℕ → ℕ → Prop} {k : ℕ} {T : ℕ → U32} {free : List U32} {count : ℕ}
theorem Alloc.release (h : Alloc R k k T free count) (ws : List ℕ) (hn : ws.Nodup)
    (hw : ∀ w ∈ ws, w < k ∧ R w k ∧ ∀ g, k < g → ¬ R w g) : Alloc R k (k + 1) T (free ++ ws.map T) count := by
  have ne {n m g g'} (hn : n < k) (hm : m < k) (a : k ≤ g) (b : k ≤ g') (rn : R n g) (rm : R m g') (e : T n = T m) : n = m := by
    rcases lt_trichotomy n m with c | c | c
    exacts [absurd e.symm (h.safe m hm n c g (by omega) rn), c, absurd e (h.safe n hn m c g' (by omega) rm)]
  refine ⟨h.used, fun r m => ?_, List.nodup_append.2 ⟨h.nodup, hn.map_on fun a ha b hb => ?_, fun a ha b hb e => ?_⟩, h.safe,
    fun n hn g hg r m => ?_⟩
  · rcases List.mem_append.1 m with m | m
    · exact h.spare r m
    · obtain ⟨w, z, rfl⟩ := List.mem_map.1 m; exact h.used w (hw w z).1
  · exact ne (hw a ha).1 (hw b hb).1 le_rfl le_rfl (hw a ha).2.1 (hw b hb).2.1
  · obtain ⟨w, m, rfl⟩ := List.mem_map.1 hb; exact h.live w (hw w m).1 k le_rfl (hw w m).2.1 (e ▸ ha)
  · rcases List.mem_append.1 m with m | m
    · exact h.live n hn g (by omega) r m
    · obtain ⟨w, z, e⟩ := List.mem_map.1 m
      obtain rfl := ne (hw w z).1 hn le_rfl (by omega : k ≤ g) (hw w z).2.1 r e
      exact (hw w z).2.2 g hg r
theorem Alloc.take (h : Alloc R k (k + 1) T free count) {r : U32} {count' : ℕ} {T' : ℕ → U32}
    (hr : free.getLast? = some r ∧ count' = count ∨ free = [] ∧ r.val = count ∧ count' = count + 1)
    (hT : ∀ n ≤ k, T' n = if n = k then r else T n) : Alloc R (k + 1) (k + 1) T' free.dropLast count' := by
  have old (n) (hn : n < k) : T' n = T n := by rw [hT n hn.le, if_neg hn.ne]
  have new : T' k = r := by rw [hT k le_rfl, if_pos rfl]
  have sub {a} (m : a ∈ free.dropLast) : a ∈ free := List.mem_of_mem_dropLast m
  obtain ⟨a, b, d, f⟩ : count ≤ count' ∧ r.val < count' ∧ r ∉ free.dropLast ∧ ∀ n < k, ∀ g, k < g → R n g → r ≠ T n := by
    rcases hr with ⟨e, rfl⟩ | ⟨rfl, e, rfl⟩
    · have m := List.mem_of_getLast? e
      refine ⟨le_rfl, h.spare r m, ?_, fun n hn g hg s e => h.live n hn g hg s (e ▸ m)⟩
      have := h.nodup
      rw [← List.dropLast_append_getLast? r e, List.nodup_append] at this
      exact fun m => this.2.2 r m r (by simp) rfl
    · exact ⟨by omega, by omega, by simp, fun n hn g _ _ z => by have := h.used n hn; rw [← z] at this; omega⟩
  refine ⟨fun n hn => ?_, fun s m => (h.spare s (sub m)).trans_le a, h.nodup.sublist (List.dropLast_sublist _),
    fun m hm n hn g hg s => ?_, fun n hn g hg s m => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hn with c | rfl
    exacts [old n c ▸ (h.used n c).trans_le a, new ▸ b]
  · rw [old n (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with c | rfl
    exacts [old m c ▸ h.safe m c n hn g hg s, new ▸ f n hn g hg s]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hn with c | rfl
    exacts [h.live n c g hg s (sub (old n c ▸ m)), d (new ▸ m)]
end

/-! ## The two passes over the circuit -/
theorem Holds.fields (h : Holds c rows keys top x) {n : ℕ} (hn : n < x.1.length) : c.nodes.val[n]!.kind.val = x.1[n]!.kind ∧
    c.nodes.val[n]!.left.val = x.1[n]!.left ∧ c.nodes.val[n]!.right.val = x.1[n]!.right ∧ c.nodes.val[n]!.depth.val = x.1[n]!.depth := by
  rw [← h.node hn]; exact ⟨rfl, rfl, rfl, rfl⟩
theorem Holds.earlier (h : Holds c rows keys top x) {n : ℕ} (hn : n < x.1.length) (k : 2 ≤ x.1[n]!.kind) :
    x.1[n]!.left < n ∧ x.1[n]!.right < n := by have := h.formed.gate hn (by omega); omega
theorem keep_operand_spec (h : Holds c rows keys top x) (s : Slice Bool) (hs : s.val.length = x.1.length) (g n : Usize)
    (hg : g.val < x.1.length) (hn : n.val < x.1.length) : list.trace.keep_operand c s g n ⦃ r => r.val.length = x.1.length ∧
      (∀ m : ℕ, s.val[m]! = true → r.val[m]! = true) ∧
      (x.1[n.val]!.depth < x.1[g.val]!.depth → ¬ (x.1[n.val]!.kind = 1 ∧ x.1[g.val]!.kind = 2) → r.val[n.val]! = true) ⦄ := by
  have hl := h.length
  obtain ⟨a1, -, -, a2⟩ := h.fields hg
  obtain ⟨b1, -, -, b2⟩ := h.fields hn
  have put : s.update n true ⦃ r => r.val.length = x.1.length ∧ (∀ m : ℕ, s.val[m]! = true → r.val[m]! = true) ∧ r.val[n.val]! = true ⦄ := by
    step as ⟨r, hr⟩
    simp only [hr, set_at (hn.trans_eq hs.symm), List.length_set, hs, true_and, if_true, and_true]
    intro m; split_ifs <;> simp
  simp only [list.trace.keep_operand, global_simps]
  step as ⟨p, hp⟩; step as ⟨q, hq⟩
  rw [← hp] at a1 a2; rw [← hq] at b1 b2
  split_ifs with c1 c2 c3
  · exact (spec_ok _).2 ⟨hs, fun _ => id, fun _ z => absurd ⟨by scalar_tac, by scalar_tac⟩ z⟩
  · exact spec_mono put fun _ z => ⟨z.1, z.2.1, fun _ _ => z.2.2⟩
  · exact spec_mono put fun _ z => ⟨z.1, z.2.1, fun _ _ => z.2.2⟩
  · exact (spec_ok _).2 ⟨hs, fun _ => id, fun z => absurd z (by scalar_tac)⟩
theorem kept_spec (h : Holds c rows keys top x) :
    list.trace.kept c ⦃ k => k.val.length = x.1.length ∧ ∀ n, Kept x n → k.val[n]! = true ⦄ := by
  have hl := h.length
  have lo : c.outputs.val.length = x.2.length := by simp [← h.outputs]
  unfold list.trace.kept
  step with alloc.vec.from_elem_spec as ⟨u, hu, _⟩
  let P (k : ℕ) (u : alloc.vec.Vec Bool) := u.val.length = x.1.length ∧ ∀ i < k, u.val[x.2[i]!]! = true
  refine spec_bind (index_loop _ P (P x.2.length) _ _ _ (by simp) ⟨by simp [hu, hl], by simp⟩ ?_ ?_) ?_
  · rintro i it it' u hi e ⟨h1, h2⟩
    have hi : i.val < c.outputs.val.length := by simpa using hi
    loop_body list.trace.kept_loop0.body e
    step as ⟨o, ho⟩
    have eo : (UScalar.cast .Usize o).val = x.2[i.val]! := by rw [cast32, ho, ← nats_at _ hi, h.outputs]
    have : x.2[i.val]! < x.1.length := h.outs _ (by rw [getElem!_pos x.2 _ (lo ▸ hi)]; exact List.getElem_mem _)
    step as ⟨_, b, _, hb⟩
    refine ⟨_, rfl, by simp [hb, h1], fun j hj => ?_⟩
    rw [hb, eo, set_at (h1 ▸ this)]
    split_ifs with z
    exacts [rfl, h2 j (by by_contra; exact z (by rw [show j = i.val by omega]))]
  · intro it it' u e h
    loop_body list.trace.kept_loop0.body e
    exact ⟨_, rfl, by simpa [lo] using h⟩
  rintro u ⟨u1, u2⟩
  let Q (k : ℕ) (u : alloc.vec.Vec Bool) := u.val.length = x.1.length ∧ ∀ n : ℕ, (n ∈ x.2 ∨ ∃ g < k, 2 ≤ x.1[g]!.kind ∧
    (x.1[g]!.left = n ∨ x.1[g]!.right = n) ∧ x.1[n]!.depth < x.1[g]!.depth ∧ ¬ (x.1[n]!.kind = 1 ∧ x.1[g]!.kind = 2)) → u.val[n]! = true
  refine index_loop _ Q _ _ _ _ (by simp) ⟨u1, fun n m => ?_⟩ ?_ ?_
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (show n ∈ x.2 by simpa using m)
    simpa [hi] using u2 i hi
  · rintro i it it' u hi e ⟨h1, h2⟩
    have hi : i.val < x.1.length := by simpa [hl] using hi
    loop_body list.trace.kept_loop1.body e
    obtain ⟨a1, a2, a3, -⟩ := h.fields hi
    step as ⟨p, hp⟩
    rw [← hp] at a1 a2 a3
    split_ifs with k
    · obtain ⟨l, r⟩ := h.earlier hi (by scalar_tac)
      have e1 := cast32 p.left; have e2 := cast32 p.right
      simp only [alloc.vec.Vec.deref_mut]
      refine spec_bind (keep_operand_spec h _ h1 i _ hi (by omega)) fun s ⟨s1, s2, s3⟩ => ?_
      refine spec_bind (keep_operand_spec h s s1 i _ hi (by omega)) fun v ⟨v1, v2, v3⟩ => ?_
      rw [e1, a2] at s3; rw [e2, a3] at v3
      refine (spec_ok _).2 ⟨_, rfl, v1, fun n m => ?_⟩
      rcases m with m | ⟨g, hg, m1, m2, m3, m4⟩
      · exact v2 _ (s2 _ (h2 n (.inl m)))
      rcases Nat.lt_succ_iff_lt_or_eq.1 hg with z | rfl
      · exact v2 _ (s2 _ (h2 n (.inr ⟨g, z, m1, m2, m3, m4⟩)))
      rcases m2 with rfl | rfl
      exacts [v2 _ (s3 m3 m4), v3 m3 m4]
    · refine (spec_ok _).2 ⟨_, rfl, h1, fun n m => h2 n (m.imp_right fun ⟨g, hg, m1, m⟩ => ⟨g, ?_, m1, m⟩)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hg with z | rfl
      exacts [z, by scalar_tac]
  · rintro it it' u e ⟨h1, h2⟩
    loop_body list.trace.kept_loop1.body e
    exact ⟨_, rfl, h1, fun n m => h2 n (by simpa [hl] using m.2)⟩
theorem last_uses_spec (h : Holds c rows keys top x) :
    list.trace.last_uses c ⦃ l => l.val.length = x.1.length ∧ ∀ n g, Feeds x n g → g ≤ l.val[n]!.val ⦄ := by
  have hl := h.length; have := h.formed.small; have := usize_big
  unfold list.trace.last_uses
  refine index_loop _ (fun k l => l.val.length = k ∧ ∀ n g, g < k → Feeds x n g → g ≤ l.val[n]!.val) _ _ _ _ (by simp)
    ⟨by simp [alloc.vec.Vec.with_capacity], by simp⟩ ?_ ?_
  · rintro i it it' u hi e ⟨h1, h2⟩
    have hi : i.val < x.1.length := by simpa [hl] using hi
    loop_body list.trace.last_uses_loop.body e
    obtain ⟨a1, a2, a3, -⟩ := h.fields hi
    step as ⟨v, hv⟩; step as ⟨p, hp⟩
    rw [← hp] at a1 a2 a3
    have lv : v.val.length = i.val + 1 := by simp [hv, h1]
    have old (n g) (hg : g < i.val) (f : Feeds x n g) : g ≤ v.val[n]!.val := by
      have := h.earlier f.1 f.2.1
      have : n < u.val.length := by rcases f.2.2 with rfl | rfl <;> omega
      rw [hv, push_at _ _ _ this.le, if_neg this.ne]; exact h2 n g hg f
    split_ifs with k
    · obtain ⟨l, r⟩ := h.earlier hi (by scalar_tac)
      have e1 := cast32 p.left; have e2 := cast32 p.right
      step as ⟨_, b1, _, hb1⟩; step as ⟨_, b2, _, hb2⟩
      refine ⟨_, rfl, by simp [hb2, hb1, lv], fun n g hg f => ?_⟩
      rw [hb2, hb1, set_at (by simp; omega), set_at (by omega), e1, e2, a2, a3]
      split_ifs with z1 z2
      · omega
      · omega
      · refine old n g (lt_of_le_of_ne (by omega) ?_) f
        rintro rfl; exact f.2.2.elim (z2 ·.symm) (z1 ·.symm)
    · refine (spec_ok _).2 ⟨_, rfl, lv, fun n g hg f => old n g (lt_of_le_of_ne (by omega) ?_) f⟩
      rintro rfl; have := f.2.1; scalar_tac
  · rintro it it' u e ⟨h1, h2⟩
    loop_body list.trace.last_uses_loop.body e
    exact ⟨_, rfl, by simpa [hl] using h1, fun n g f => h2 n g (by simpa [hl] using f.1) f⟩
end VrfRefine.Rotatable
