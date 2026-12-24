import VrfRefine.Rotatable.Proof.ProverModel
/-! # The loops of the prover's last part -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats)
open Common (Bytes)
open Rust Finset Vrf.Vole.Gadget Vrf.Vole.Shape Classical
variable {cap : ℕ} {g : Table cap} {T R' J W : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists K (Empty ⊕ T) R' J W z}
variable {F : Form cap L}

/-- The counter c meets the proof of work, with a nonzero Δ and a short opening. -/
def Serves (g : Table cap) (h c : ℕ) : Prop := out g (.last h c) 128 128 % 512 = 0 ∧ out g (.last h c) 0 128 % 2 ^ 121 ≠ 0 ∧
  (copath (bits spotNo (out g (.last h c) 0 128))).length ≤ 106
attribute [local irreducible] copath
theorem counter_spec [X : Ext] (hX : Computes X g) (h) : vole.search h ⦃ r => r.elim (∀ c < 2 ^ 32, ¬ Serves g (dig h) c) fun y =>
    Serves g (dig h) y.1.val ∧ y.2.val = out g (.last (dig h) y.1.val) 0 128 ∧ ∀ c < y.1.val, ¬ Serves g (dig h) c ⦄ := by
  refine loop.spec_decr_nat (fun x : U64 => 2 ^ 32 - x.val) (fun x => x.val ≤ 2 ^ 32 ∧ ∀ c < x.val, ¬ Serves g (dig h) c) _ _ _ ?_
    ⟨by simp, by simp⟩
  rintro x ⟨x1, x2⟩
  unfold vole.search_loop.body
  step as ⟨i, hi⟩
  have hi : i.val = 2 ^ 32 := by simp [hi, U64.size, U64.numBits]
  split
  swap
  · exact (WP.spec_ok _).2 fun c hc => x2 c (by scalar_tac)
  have lt : x.val < 2 ^ 32 := by scalar_tac
  have cx : (UScalar.cast .U32 x).val = x.val := (UScalar.cast_val_eq ..).trans (Nat.mod_eq_of_lt lt)
  simp only [Std.lift, bind_tc_ok, hash.last]
  step with hX.last h (UScalar.cast .U32 x) as ⟨la, hla⟩
  have l : la.val = [la.val[0], la.val[1]] :=
    List.ext_getElem (by simp) fun | 0, _, _ => rfl | 1, _, _ => rfl | n + 2, h, _ => by simp at h
  rw [l, cx] at hla
  simp only [nats, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hla
  have more : ¬ Serves g (dig h) x.val → ∀ y : U64, y.val = x.val + 1 →
      y.val ≤ 2 ^ 32 ∧ (∀ c < y.val, ¬ Serves g (dig h) c) ∧ 2 ^ 32 - y.val < 2 ^ 32 - x.val := fun n y e =>
    ⟨by omega, fun c hc => if d : c = x.val then d ▸ n else x2 c (by omega), by omega⟩
  step as ⟨a, ha⟩; step as ⟨b, hb⟩
  rw [ha, hla.2] at hb
  split
  · step as ⟨a', ha'⟩; step as ⟨b', hb'⟩
    rw [ha', hla.1] at hb'
    split
    · step as ⟨a'', ha''⟩
      simp only [Option.elim, cx]
      exact ⟨⟨hb.1 ‹_›, hb'.1 ‹_›⟩, ha'' ▸ hla.1, x2⟩
    · step as ⟨y, hy⟩
      exact more (fun k => ‹¬ b' = true› (hb'.2 k.2)) y hy
  · step as ⟨y, hy⟩
    exact more (fun k => ‹¬ b = true› (hb.2 k.1)) y hy
theorem tried_of {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} {O : Ops R Z V} {g h reveal i c} {A B : Prop}
    [Decidable A] [Decidable B] {o} (h1 : val g (O.C.last h i) = if A then some c else none)
    (h2 : val g (reveal c) = if B then none else some o) {P : Prop} [Decidable P] (e : P ↔ A ∧ c ≠ 0 ∧ ¬ B) :
    tried O g h reveal i = if P then some (i, c, o) else none := by
  by_cases A <;> by_cases B <;> by_cases c = 0 <;> simp_all [tried]
theorem tried_val {co : ℕ → Word 128} {S} (hS : Closed g (co 0) S) {top : Word 128 × Word 128} (ht : S 2 = some top.1 ∧ S 3 = some top.2)
    (δ) (h : ℕ) (i : Fin (2 ^ 39)) : tried (F.ops co) g (h, 0) ((F.ops co).T.reveal (co 0) top δ) i =
      let y := out g (.last h (i / 128)) 0 128
      if Serves g h (i / 128) ∧ y / 2 ^ 121 = i % 128 then
        some (i, bits spotNo y, (tops (bits spotNo y) 1).map fun q => (S q).getD default) else none := by
  refine tried_of (O := F.ops co) (last_val F (h, 0) i) (trees_reveal (T := T) (z := z) hS _ ht δ).1 ?_
  exact ⟨fun ⟨⟨a, b, c⟩, d⟩ => ⟨⟨a, d⟩, (chal_zero _).not.2 b, not_lt.2 c⟩,
    fun ⟨⟨a, d⟩, b, c⟩ => ⟨⟨a, (chal_zero _).not.1 b, not_lt.1 c⟩, d⟩⟩
theorem lines_spec (a b : alloc.vec.Vec U128) {n u t} (ha : a.val.map fe = (List.range n).map u) (hb : b.val.map fe = (List.range n).map t) :
    vole.Prover.finish_loop0 ⟨0#usize, a.len⟩ a b (alloc.vec.Vec.new _) ⦃ r => r.val.length = n ∧ (∀ p ∈ r.val, polyDeg p ≤ 1) ∧
      ∀ τ, ∀ i < n, nth (polyVal τ) r.val i = u i + τ * t i ⦄ := by
  obtain ⟨la, ga⟩ := map_range_get ha; obtain ⟨lb, gb⟩ := map_range_get hb
  have := a.property
  refine WP.spec_mono (append_loop _ (fun p τ => polyVal τ p) (fun i τ => u i + τ * t i) (polyDeg · ≤ 1) _ _ ?_ ?_) fun r ⟨l, e, h, d⟩ => ?_
  · intro i it it' w hi e hl
    have hi : i.val < a.val.length := hi
    simp only [vole.Prover.finish_loop0.body, e, bind_tc_ok]
    step as ⟨x, hx⟩; step as ⟨y, hy⟩; step as ⟨p, p1, p2⟩; step as ⟨w', hw⟩
    refine ⟨_, _, rfl, hw, funext fun τ => ?_, p1.le⟩
    rw [p2, ← ga _ (by omega), ← gb _ (by omega), hx, hy, getElem!_pos a.val _ hi, getElem!_pos b.val _ (by omega)]
  · intro it it' v e; simp [vole.Prover.finish_loop0.body, e]
  · have e : r.val = l := by simpa using e
    rw [show a.len.val = n from la] at h
    refine ⟨e ▸ by simpa using congrArg List.length h, e ▸ d, fun τ i hi => nth_range (f := fun i => u i + τ * t i) ?_ hi⟩
    simpa [e, Function.comp_def] using congrArg (List.map (· τ)) h
theorem reversed_spec (p : vole.ring.Polynomial) : vole.Prover.finish_loop1 ⟨0#usize, 9#usize⟩ p (alloc.vec.Vec.new _)
    ⦃ r => r.val.map fe = (List.range 9).map fun i => fe p.coefficients.val[9 - i]! ⦄ := by
  refine WP.spec_mono (append_loop _ fe (fun i => fe p.coefficients.val[9 - i]!) (fun _ => True) _ _ ?_ ?_) fun r ⟨l, e, h, _⟩ => by
    rw [e]; exact h
  · intro i it it' w hi e hl
    have hi : i.val < 9 := hi
    have := usize_big
    simp only [vole.Prover.finish_loop1.body, e, bind_tc_ok, global_simps]
    step as ⟨j, hj⟩; step as ⟨x, hx⟩; step as ⟨w', hw⟩
    exact ⟨_, _, rfl, hw, by rw [hx, ← show j.val = 9 - i.val by scalar_tac, getElem!_pos]⟩
  · intro it it' v e; simp [vole.Prover.finish_loop1.body, e]
theorem blind_spec (a b : alloc.vec.Vec U128) {n u t} (ha : a.val.map fe = (List.range n).map u) (hb : b.val.map fe = (List.range n).map t)
    (h : vole.proof.Shape) (hn : h.witness_bits.val + 8 ≤ n) (p : alloc.vec.Vec U128) {c} (hp : p.val.map fe = (List.range 9).map c) :
    vole.Prover.finish_loop2 ⟨0#usize, 8#usize⟩ a b h p ⦃ h' r => h' = h ∧ r.val.map fe = (List.range 9).map fun k => c k +
      ∑ m ∈ range 8, ((if m = k then t (h.witness_bits.val + m) else 0) + if m + 1 = k then u (h.witness_bits.val + m) else 0) ⦄ := by
  obtain ⟨la, ga⟩ := map_range_get ha; obtain ⟨lb, gb⟩ := map_range_get hb
  have := a.property
  refine index_loop _ (fun j (r : alloc.vec.Vec U128) => r.val.length = 9 ∧ ∀ k < 9, fe r.val[k]! = c k +
    ∑ m ∈ range j, ((if m = k then t (h.witness_bits.val + m) else 0) + if m + 1 = k then u (h.witness_bits.val + m) else 0))
    _ _ _ _ (by simp) (by simpa using map_range_get hp) ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi : i.val < 8 := hi
    simp only [vole.Prover.finish_loop2.body, e, bind_tc_ok]
    step as ⟨j, hj⟩; step as ⟨x, hx⟩; step as ⟨y, hy⟩; step as ⟨s, hs⟩; step as ⟨_, back, _, hb⟩
    subst hb
    step as ⟨i1, hi1⟩; step as ⟨x', hx'⟩; step as ⟨y', hy'⟩; step as ⟨s', hs'⟩; step as ⟨i2, hi2⟩
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, by simp [hb, h1], fun k hk => ?_⟩
    have e1 : fe s = fe r.val[i.val]! + t (h.witness_bits.val + i.val) := by
      rw [hs, hx, hy, ← hj, ← gb _ (by omega), getElem!_pos r.val _ (by omega), getElem!_pos b.val _ (by omega)]
    have e2 : fe s' = fe r.val[i.val + 1]! + u (h.witness_bits.val + i.val) := by
      rw [hs', hx', hy', ← hj, ← ga _ (by omega), getElem!_pos r.val _ (by omega), getElem!_pos a.val _ (by omega)]; simp [hi1]
    simp only [hb, alloc.vec.Vec.set_val_eq, hi2]
    rw [sum_range_succ, ← add_assoc, ← h2 k hk]
    by_cases d : i.val + 1 = k
    · rw [List.set_getElem!_eq _ _ _ _ (by simp; omega), e2, if_neg (by omega), if_pos d, d, zero_add]
    · rw [List.set_getElem!_ne _ _ _ _ (by omega), if_neg d, add_zero]
      by_cases d : i.val = k
      · rw [List.set_getElem!_eq _ _ _ _ (by omega), e1, if_pos d, d]
      · rw [List.set_getElem!_ne _ _ _ _ (by omega), if_neg d, add_zero]
  · rintro it it' r e ⟨h1, h2⟩
    simp only [vole.Prover.finish_loop2.body, e, bind_tc_ok]
    exact ⟨_, rfl, rfl, map_range_of_get h1 h2⟩
theorem opened_spec (t : alloc.vec.Vec (Option U128)) (ht : t.val.length = 45056) (c : alloc.vec.Vec Usize) (hc : c.val.length ≤ 106)
    (f : ℕ → Word 128) (hf : ∀ q ∈ nats c.val, q < 45056 ∧ seedsOf t.val q = some (f q)) (s : alloc.vec.Vec U128)
    (hs : s.val = .replicate 106 0#u128) : vole.Prover.finish_loop3 ⟨0#usize, c.len⟩ t c s
      ⦃ r => nats r.val = (List.range 106).map (((nats c.val).map fun q => (f q).val).getD · 0) ⦄ := by
  refine index_loop _ (fun j (r : alloc.vec.Vec U128) => r.val.length = 106 ∧ ∀ k < 106, r.val[k]!.val =
    if k < j then (f c.val[k]!.val).val else 0) _ _ _ _ (by simp) ⟨by simp [hs], fun k hk => by rw [hs, replicate_get _ _ _ hk]; rfl⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi : i.val < c.val.length := hi
    simp only [vole.Prover.finish_loop3.body, e, bind_tc_ok]
    step as ⟨q, hq⟩
    obtain ⟨q1, q2⟩ := hf q.val (List.mem_map_of_mem (hq ▸ List.getElem_mem hi))
    step as ⟨o, ho⟩
    rw [seedsOf, getElem!_pos t.val _ (by omega), ← ho] at q2
    obtain ⟨x, rfl, hx⟩ := Option.map_eq_some_iff.1 q2
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, by simp [hb, h1], fun k hk => ?_⟩
    simp only [hb, alloc.vec.Vec.set_val_eq]
    by_cases d : k = i.val
    · rw [List.set_getElem!_eq _ _ _ _ (by omega), if_pos (by omega), d, getElem!_pos c.val _ hi, ← hq, ← hx]; rfl
    · rw [List.set_getElem!_ne _ _ _ _ (by omega), h2 k hk]; exact if_congr (by omega) rfl rfl
  · rintro it it' r e ⟨h1, h2⟩
    simp only [vole.Prover.finish_loop3.body, e, bind_tc_ok]
    refine ⟨_, rfl, map_range_of_get h1 fun k hk => (h2 k hk).trans ?_⟩
    by_cases d : k < c.val.length <;> simp [d, nats, List.getD_eq_getElem?_getD]
theorem hidden_spec (f : vole.proof.First) (hf : f.commitments.val.length = 22528) (c : U128) :
    vole.Prover.finish_loop4 ⟨0#usize, 11#usize⟩ f c (alloc.vec.Vec.new _) ⦃ f' r => f' = f ∧
      r.val.map dig = (List.range 11).map fun i => dig f.commitments.val[2048 * i + hid c.val i]! ⦄ := by
  refine index_loop _ (fun j (r : alloc.vec.Vec (Array U8 32#usize)) =>
    r.val.map dig = (List.range j).map fun i => dig f.commitments.val[2048 * i + hid c.val i]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi e h
    have hi : i.val < 11 := hi
    have := usize_big; have := (map_range_get h).1
    simp only [vole.Prover.finish_loop4.body, e, bind_tc_ok, global_simps]
    step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨j, hj⟩; step as ⟨x, hx⟩; step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_⟩
    rw [hw, List.map_append, h, List.range_succ, List.map_append, hx, ← getElem!_pos f.commitments.val j.val (by omega),
      show j.val = 2048 * i.val + hid c.val i.val by rw [hid]; scalar_tac]; rfl
  · rintro it it' r e h
    simp only [vole.Prover.finish_loop4.body, e, bind_tc_ok]
    exact ⟨_, rfl, rfl, h⟩
end VrfRefine.Rotatable
