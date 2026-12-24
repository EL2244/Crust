import VrfRefine.Rotatable.Proof.List.Prover
/-! # The prover says what the model says -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Finset Function
open Rust
open Common (Bytes)
attribute [-step] alloc.vec.Vec.index_usize_spec alloc.vec.Vec.index_mut_usize_spec Slice.index_usize_spec Slice.update_spec
  Slice.index_mut_usize_spec Array.index_usize_spec Array.update_spec Array.index_mut_usize_spec Usize.ShiftLeft_spec
open At

variable {cap : ℕ} {g : Table cap} {z : Size} {T R J : Type} {L : Lists K (Empty ⊕ T) R J Wire z} {s : L.St}
variable {c : list.circuit.Circuit} {rows keys e : ℕ} {x : Built} {row : ℕ → Option R} {key : ℕ → Option J} {ρ : ℕ → R} {κ : ℕ → J}
theorem padNo_lt (a : z.Pad) : padNo a < pads z := by
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem (z.count.2.2.2.2 a.1)
  have e : z.steps[j]? = some a.1 := e ▸ List.getElem?_eq_getElem hj
  have := off_le (z := z) (j + 1)
  rw [show padNo a = _ from padNo_eq e a.2, off_succ e] at *
  omega
theorem key_elements_spec (k : Slice U64) (n : Usize) (hn : n.val ≤ 64 * k.val.length) :
    list.prover.prove_loop0 ⟨0#usize, n⟩ k (alloc.vec.Vec.with_capacity _ n) ⦃ r => ∃ l, r.val = [] ++ l ∧ l.length = n.val ∧
      ∀ i < n.val, fe l[i]! = bt (num k.val) i ⦄ := by
  refine push_each (fun v : alloc.vec.Vec U128 => v.val) _ (fun i (a : U128) => fe a = bt (num k.val) i) _ _ ?_ (by loop_done list.prover.prove_loop0.body)
  intro i it it' y hi e ly
  simp only [with_capacity_val, List.length_nil] at ly
  loop_body list.prover.prove_loop0.body e
  step as ⟨b, hb⟩; step as ⟨a, ha⟩; step as ⟨y', hy⟩
  exact ⟨_, _, rfl, hy, ha.trans (bt_eq ..)⟩
theorem list_prove_spec [Y : Ext] (hX : Computes Y g) (h : Holds c rows keys z.top x) (G : Good row key ρ κ rows keys z.top x)
    (hC : L.circuit s = circuitOf row key z.top x.1 x.2) {t rw tab} (ht : Planned t x) (hs : Sliced rw e rows tab) (hν : z.ν = 15 + e)
    (B : ℕ → R → K) (hB : ∀ r, ∀ i < rows, B r (ρ i) = algebraMap F2 K (tab r i)) (hB' : ∀ p < 2 ^ z.ν, B (rowOf p) = L.table s (vtx _ p))
    (k : Slice U64) (lk : keys ≤ 64 * k.val.length) (w : Bits T) {kv} (hkv : kv = fun j => L.key j fun i => algebraMap F2 K (Sum.elim 0 w i))
    (hk : ∀ i < keys, kv (κ i) = bt (num k.val) i) (acc : ∀ i, (L.circuit s).Accepts kv fun j => algebraMap F2 K (L.rows s i j))
    (s₀ : vole.channel.Sender) (h0 : s₀.sent.val = []) (h1 : s₀.pads.val.length = pads z) (u : ℕ → K) (hu : ∀ i < pads z, fv s₀.pads.val i = u i) :
    list.prover.prove c t rw k s₀ ⦃ t' r => t' = { t with values := t'.values } ∧ Says g (L.say s (Sum.elim 0 w)) (dig s₀.transcript) u (r.sent.val.map fe) ⦄ := by
  obtain ⟨m, hm⟩ : ∃ m, Honest g L s kv m s₀ := exists_said g _ _
  have hR := G.runs B kv hB hk
  have lo : x.2.length = z.outs := by rw [← L.outs s, hC]; exact (List.length_map _).symm
  have lo' : c.outputs.val.length = z.outs := by rw [← lo, ← h.outputs, nats_length]
  have hl : rw.log_len.val = z.ν := hs.log.trans hν.symm
  have := h.keyBits
  unfold list.prover.prove
  simp only [list.rows.Rows.impl.log_len, bind_tc_ok]
  refine spec_bind (trace_evaluate_spec h ht hs k _ h.keyBits lk hR) fun t' ⟨et, ht'⟩ => ?_
  refine spec_bind (key_elements_spec k _ (by omega)) fun ke ⟨l, k1, k2, k3⟩ => ?_
  have t0 : Told g z m s₀ s₀ 0 := ⟨rfl, h1, by simp [h0, off], rfl, by simp⟩
  refine spec_bind (sender_challenges_spec hX t0 _ fun k hk => ⟨_, by simpa using left_start.1 ⟨k, hl ▸ hk⟩, rfl⟩) fun ⟨p, r1⟩ ⟨lp, hp, t1⟩ => ?_
  rw [zero_add, hl] at t1
  step as ⟨z0, hz⟩
  refine spec_bind (sender_challenges_spec hX t1 _ fun k hk => ⟨_, left_start.2.1 ⟨k, by simpa [lo'] using hk⟩, rfl⟩)
    fun ⟨q, r2⟩ ⟨lq, hq, t2⟩ => ?_
  simp only [vec_len_val, lo', hl, zero_add] at lp hp lq hq t2 ⊢
  refine spec_bind (on_outputs_spec h _ (by simp [lq, lo])) fun v ⟨lv, hv⟩ => ?_
  have n0 := st_weight g L s (fun a => fv s₀.pads.val (padNo a)) (dig s₀.transcript) m x.2 (by rw [hC]; rfl) z.outs le_rfl
  have hV (n) (_ : n < x.1.length) (p) (hp : p < 2 ^ z.ν) : (circuitOf row key z.top x.1 x.2).val kv (B (rowOf p)) (wr n) =
    (L.circuit s).val kv (L.table s (vtx z.ν p)) (wr n) := by rw [hC, hB' p hp]
  refine spec_bind (depths_spec hX hm h G hC hV hR hs hν ht' ke (by simp [k1, k2, this]) (fun i hi => by
    rw [k1]; exact k3 i (this ▸ hi)) (r2, p, z0, v, _) ⟨_, left_start.2.2, t2, ?_⟩) fun r hr => (spec_ok _).2 ⟨et, ?_⟩
  · have out (i) (hi : i < z.outs) : x.2[i]! ∈ x.2 := by simp [lo, hi]
    rw [said, n0]
    refine ⟨⟨lp, fun k => hp k k.2⟩, hz, lv, by rw [hv, lo]; exact sum_congr rfl fun i hi => by rw [deref_val, hq i (mem_range.1 hi)],
      .sum _ fun i hi => G.single ⟨h.outs _ (out i (mem_range.1 hi)), .inl (out i (mem_range.1 hi))⟩ _,
      ⟨fun n _ _ => L.top s ▸ (L.circuit s).depth_le n, fun _ _ => rfl⟩, ?_, fun _ _ => rfl⟩
    simp only [sum_dotProduct, single_dotProduct]
    refine (sum_eq_zero fun i hi => mul_eq_zero_of_right _ (sum_eq_zero fun y _ => mul_eq_zero_of_right _ (acc _ _ ?_))).symm
    rw [hC]; exact List.mem_map.2 ⟨_, out i (mem_range.1 hi), rfl⟩
  have : msgAt z (r.sent.val.map fe) = m := by
    funext j i
    cases e : z.steps[j]? with
    | none =>
      obtain ⟨c, l, e', n⟩ := talk_snd g (z := z) (h := dig s₀.transcript) (m := m) j
      rw [hm j, Lists.sent, List.length_map, e', List.length_cons, n, Nat.add_sub_cancel, e, msgAt, e]; rfl
    | some a =>
      rw [msgAt_eq e]; split_ifs with c
      · exact (congrFun (nth_fe _) _).trans (hr.sent j (List.getElem?_eq_some_iff.1 e).1 a e i c)
      · rw [(hm.step e).1, Pi.add_apply, pads_eq e, if_neg c, add_zero]
        cases a <;> fin_cases i <;> first | rfl | simp [Size.Step.size] at c
  refine ⟨by rw [List.length_map, hr.length, off, List.take_length]; rfl, fun j _ => ?_⟩
  rw [this, hm j, hkv, show (fun a => fv s₀.pads.val (padNo a)) = fun a => u (padNo a) from funext fun a => hu _ (padNo_lt a)]; rfl
end VrfRefine.Rotatable
