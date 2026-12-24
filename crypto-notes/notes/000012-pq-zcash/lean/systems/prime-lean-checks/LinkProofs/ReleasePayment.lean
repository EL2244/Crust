import LinkProofs.EitherKindSlots
import LinkTest.RelationPrograms
/-! The payment inside a release. -/
namespace PrimeDesign.CircuitLink.FundsRows
variable {X : Ctx} {y : Tab} {E : Env} {C : Ev → Prop} {base : Base}
attribute [local irreducible] swap Dv.w Dv.val ev
theorem netR_ok (o : X.Ok y) {s i j t} : Sp (netR X s i j t) fun _ => (nt y s + (nt y i + 2 ^ 64 * nt y j)) % 2 ^ 72 = nt y t % 2 ^ 72 :=
  (alu_ok o bit0).bind fun a h1 => (eq1_ok o).bind fun _ e1 => (alu_ok o h1.1).bind fun b h2 => (band_ok o).bind fun c h3 => (eq1_ok o).mono fun _ e2 => by
    have a1 := h1.2; have a2 := h2.2; have a3 := congrArg BitVec.toNat h3
    rw [e1, ev_nil] at a1; rw [ev_nil] at a2; rw [e2, ev_k o, and255, ev_nil] at a3
    have : (0 : K).toNat = 0 := rfl
    unfold nt; omega
theorem rel_net {a b n u M : Nat} (h : (M + a + n) % 2 ^ 72 = (u + b) % 2 ^ 72) : ((BitVec.ofNat 72 n + net2 a b).toNat + M) % 2 ^ 72 = u % 2 ^ 72 := by
  have := sub72 (.ofNat 72 a) b
  rw [BitVec.toNat_add, net2]; generalize (BitVec.ofNat 72 a + -BitVec.ofNat 72 b).toNat = x at *
  simp only [BitVec.toNat_ofNat] at *; omega
theorem payG_ok (w : Wd X y E C) {l : HF} {q t i j live sp} (hq : Anc y E C q t) (ha : sp = true → Der E C base (.liveHd (l.c.w y) (nt y l.i) (l.b.w y))) :
    Sp (payG X l q i j live sp) fun d => ∀ A p, (live = true ∧ p = [] ∧ ev y i = 0 ∧ ev y j = 0 ∨
      p.length = 1 ∧ Der E C base (.loose (.act (t.w y) (.ofNat 72 (nt y i + 2 ^ 64 * nt y j)) A) p)) →
      ∃ ws, ws.length ≤ 5 ∧ (nz (d.map (·.w y))).Perm ws ∧ Der E C base (.loose (.bun (t.w y) 0 0) (p ++ ws.map .word)) := by
  have k := w.toOk
  have g : ∀ k, min (k - 2) 1 < 2 := fun _ => by omega
  have mx : nt y (X.k MX) = MAX := by rw [nt, ev_k k]; rfl
  have := max52
  refine (slots_ok (base := base) w hq (by
    simp only [List.forall_mem_cons]
    exact ⟨by cases sp; exacts [fun _ => .inl (g _), fun _ => .inr (ha rfl)], fun _ => .inl (g _), fun _ => .inl (g _), fun _ => .inl (g _), fun _ h => by cases h⟩)
    (by exact Nat.le_refl 4) (by rw [mx]; simp; omega) (by rw [nt_nil]; simp)).bind fun s ⟨s1, s2, s3, a, b, s4, s5, s6⟩ =>
    (feeG_ok w).bind fun f ⟨z, f1, f2, _, _, _, _, _, _, _, _, _, hf⟩ => (plus_ok k).bind fun u e1 => (plus_ok k).bind fun v e2 => (netR_ok k).bind fun _ hn => Sp.pure fun A p d => ?_
  have e1 : nt y u = nt y f.2.2 + nt y f.2.1 := add_nat e1 (by show nt y f.2.2 + nt y f.2.1 < _; omega)
  have e2 : nt y v = nt y u + nt y s.2.2 := add_nat e2 (by show nt y u + nt y s.2.2 < _; omega)
  rw [s4, mx, e2, e1, s5, nt_nil, Nat.zero_add] at hn
  have l1 : (nz (s.1.map (·.w y))).length ≤ 4 := Nat.le_trans (List.length_filter_le ..) (by rw [List.length_map, s1]; rfl)
  have lp : p.length ≤ 1 := d.elim (fun h => by rw [h.2.1]; simp) fun h => Nat.le_of_eq h.1
  obtain ⟨_, d⟩ := (Opt.add (n := .ofNat 72 (nt y i + 2 ^ 64 * nt y j)) (d.imp (fun h => ⟨h.2.1, by rw [nt, nt, h.2.2.1, h.2.2.2]; rfl⟩) fun h => ⟨A, h.2⟩) s6
    (by rw [List.length_map]; omega)).der fun e => d.elim (fun h => s2 _ rfl h.1 (List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp e).2))
      fun h => by rw [(List.append_eq_nil_iff.mp e).1] at h; cases h.1
  refine ⟨nz (s.1.map (·.w y)) ++ [f.1.w y], by rw [List.length_append]; exact Nat.succ_le_succ l1, .of_eq ?_, ?_⟩
  · rw [List.map_append, nz_append, List.map_singleton, nz_self (l := [f.1.w y]) fun m => z (List.mem_singleton.mp m).symm]
  · rw [List.map_append, ← List.append_assoc]; exact der_fee d (hf _ (rel_net hn))
end PrimeDesign.CircuitLink.FundsRows
