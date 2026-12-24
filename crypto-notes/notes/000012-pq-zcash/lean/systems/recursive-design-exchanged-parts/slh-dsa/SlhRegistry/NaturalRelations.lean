import RecursiveNode.LaidOutNatural
import SlhRegistry.MaskRows
/-! The relations gR and rlR are natural and give the steps of the recursive node. -/
namespace LedgerRules.RecursiveRows.RecursiveSoundness.RowPred
open LedgerRules.ChainCircuits CompiledCircuits List
section
variable {W N B W' N' B' : Type} {f : Fn W N B W' N' B'} {A : Alg W N B} {A' : Alg W' N' B'} (h : Hom f A A') (P : Par) (v : Vars W N B) {d : Nat} {alg : U}
include h
theorem rows_hom : ∀ os n l, rowsA A' (after f v) d alg os (f.n n) (f.n l) = Prod.map (mapC f) (Prod.map f.n f.n) (rowsA A v d alg os n l)
  | [], _, _ => rfl
  | o :: r, n, l => by
    have p : (pth (after f v) (o + 4) d).map (·.1) = ((pth v (o + 4) d).map (·.1)).map f.b := by simp only [pth, map_map]; rfl
    have q : ((range (2 ^ d)).map fun j => (after f v).b (o + 4 + d + j)) = ((range (2 ^ d)).map fun j => v.b (o + 4 + d + j)).map f.b := by simp only [map_map]; rfl
    simp only [rowsA, show (after f v).b o = f.b (v.b o) from rfl, p, q, hot_hom h, zip_map]
    generalize (hot A (v.b o) _).zip _ = z
    have e := rows_hom r (A.sub n (A.bits [v.b o])) (A.selN (v.b o) (A.bits (z.map fun x => A.or x.2 x.1)) l)
    simp only [h.sub, h.selN, h.bits, map_cons, map_nil, map_map, Function.comp_def, h.or] at e
    by_cases b : d ≤ 6 <;> simp only [b, ite_true, ite_false, map_map, Function.comp_def, Prod.map, e, mapC, cons_append, map_cons, map_append, map_nil, Chk.map, h.tt, h.H, h.climb, h.le, h.cN, h.cB, h.bits, h.not, pth_hom, pol_hom h] <;> rfl
theorem run_hom (os) : runA A' (after f v) d alg os = Prod.map (mapC f) (Prod.map f.n f.n) (runA A v d alg os) := by simp only [runA, ← rows_hom h, h.selN, h.cN]; rfl
theorem core_hom (x os) : coreK A' (after f v) d alg (f.w x) os = mapC f (coreK A v d alg x os) := by
  simp only [coreK, run_hom h, Prod.map, mapC, map_cons, map_nil, Chk.map, h.H, h.n2, h.not, h.le, h.cN, pol_hom h]; rfl
theorem lf_hom (i) : lfK A' P (after f v) d alg i = mapC f (lfK A P v d alg i) := by
  have e := s_nat P box_nat h (sv P v d i); have r := run_hom (d := d) (alg := alg) h (sh v (P.lgE + 43)) [8]
  simp only [lfK, mapC, map_cons, Chk.map, h.cN, show ∀ k, sh (after f v) k = after f (sh v k) from fun _ => rfl, show sv P (after f v) d i = after f (sv P v d i) from rfl, e.1, e.2.2, r]; rfl
end
theorem g_nat (d alg k os) : (gR d alg k os).Natural := fun {_ _ _ _ _ _ f _ _} h v => by
  refine ⟨?_, rfl, ?_⟩
  · show _ = mapC f _
    cases k <;> simp only [gR, gK, mapC, map_append] <;> refine congr (congrArg _ ?_) ?_
    · exact h.z ▸ core_hom h v _ os
    · rfl
    · exact core_hom h v _ os
    · simp only [ite_true, map_cons, map_nil, Chk.map, h.H]; rfl
  · cases k <;> simp only [gR, gP, run_hom h, Prod.map, ite_true, ite_false, Bool.false_eq_true, map_cons, map_append, map_nil, map_map, h.z, h.H, h.n2, h.cN, h.sel, h.selN] <;> rfl
theorem rl_nat (P d alg n) : (rlR P d alg n).Natural := fun {_ _ _ _ _ _ f A A'} h v => by
  have j : jn P (after f v) d n = (jn P v d n).map f.b := by simp only [jn, map_map]; rfl
  refine ⟨?_, rfl, ?_⟩
  · show _ = mapC f _
    have c := core_hom (d := d) (alg := alg) h (sh v (P.lgE + 43)) (v.w (P.lgE + 9)) [8]
    simp only [mapC, Chk.map] at c
    simp only [rlR, rlK, kid_hom P h, slot_hom h, funext (lf_hom h P v), mapC, map_append, map_flatMap, map_cons, Chk.map, h.tt, ← tree_hom h, j, map_map, ← c]; rfl
  · simp only [rlR, map_cons, map_nil, h.H, ← tree_hom h, j, map_map, funext (out_hom h P v)]; rfl
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (v : Vars W U Bool) (d : Nat) {alg : U} {sg lk rr : W → W → Bool} {Hs : Hist}
variable {o P v d}
theorem rowsA_ok : ∀ os n l, Ok (rowsA (val o) v d alg os n l).1 → ((∀ i ∈ os, sg (v.w i) (v.w (i + 2))) → rows o sg d (v.w 6) (v.w 4) (os.map (rowW v d)) n l = some (rowsA (val o) v d alg os n l).2) ∧
    ∀ i ∈ os, v.w (i + 3) = o.H 1033 [v.w i, v.w (i + 2)] ∧ (v.b i → v.w 5 = polA (val o) v d alg)
  | [], _, _, _ => ⟨fun _ => rfl, nofun⟩
  | i :: r, n, l, h => by
    simp only [Ok, rowsA, cons_append, forall_mem_cons, forall_mem_append, forall_mem_map, Chk.ok] at h ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h⟩ := h
    have ih := rowsA_ok r _ _ h
    refine ⟨fun s => ?_, ⟨eq_of_beq h1, fun e => eq_of_beq (by rwa [e] at h6)⟩, ih.2⟩
    rw [← ih.1 s.2, map_cons, rowW, rows]
    revert h2 h3 h4 h5 h7; cases v.b i <;> intro h2 h3 h4 h5 h7
    · rw [ite_eq_left]
      · exact congrFun (congrArg _ (UInt64.sub_zero n).symm) l
      · exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨by simp [Row.shape, pth], s.1⟩, rfl⟩
    by_cases b : d ≤ 6
    · rw [ite_eq_left b] at h5
      have m := mask_ok (o := o) (s := (pth v (i + 4) d).map (·.1)) (by simp [pth]) b rfl h7
      cases eq_of_beq h5
      rw [ite_eq_left]
      · exact congrArg _ (congrArg UInt64.ofNat m.2.2.symm)
      · refine Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨by simp [Row.shape, pth], s.1⟩, Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨h2, h3⟩, ?_⟩, Bool.and_eq_true_iff.2 ⟨decide_eq_true m.1, congrArg (!·) m.2.1⟩⟩⟩
        revert h4; simp [Alg.le, val, -UInt64.lt_one_iff]
    · rw [ite_eq_right b] at h5; cases h5
theorem coreK_ok {k x os} (h : Ok (coreK (val o) v d alg x os)) : ((∀ i ∈ os, sg (v.w i) (v.w (i + 2))) → core o sg d alg (gw v d k x os) = some (runA (val o) v d alg os).2) ∧ ∀ i ∈ os, v.w (i + 3) = o.H 1033 [v.w i, v.w (i + 2)] := by
  simp only [Ok, coreK, forall_mem_cons, Chk.ok] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have r := rowsA_ok (sg := sg) _ _ _ h4
  refine ⟨fun s => (ite_eq_left ?_).trans (r.1 s), fun i m => (r.2 i m).1⟩
  refine Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨h1, by revert h2; simp only [gw]; cases v.b 0 <;> simp [Alg.le, val, -UInt64.lt_one_iff]; exact decide_eq_true⟩, ?_⟩
  cases e : (os.map (rowW v d)).any (·.1)
  · simpa [gw, e, val, hc, polC, polA, auOf] using h3
  · obtain ⟨_, a, b⟩ := any_eq_true.1 e; obtain ⟨i, u, rfl⟩ := mem_map.1 a; exact Bool.or_eq_true_iff.2 (.inr (beq_iff_eq.2 ((r.2 i u).2 b)))
theorem g_ok {k os y q kn} (h : (gR d alg k os).Holds o v y q) (m : k → v.w 1 ∈ kn) : let s := StStep.g (gw v d k (if k then v.w 2 else zero o) os) (runA (val o) v d alg os).2
    ((∀ i ∈ os, sg (v.w i) (v.w (i + 2))) → s.ok o P Hs sg d alg lk rr kn) ∧ q = s.root o :: [v.w 1].take k.toNat ++ os.map fun i => o.H 1033 [v.w i, v.w (i + 2)] := by
  obtain ⟨h, -, rfl⟩ := h
  have h := forall_mem_append.1 h; have c := coreK_ok (sg := sg) (k := k) h.1
  refine ⟨fun s => Bool.and_eq_true_iff.2 ⟨?_, beq_iff_eq.2 (c.1 s)⟩, congr (congrArg _ ?_) (map_congr_left c.2)⟩
  · cases k
    · exact beq_self_eq_true _
    · have a := h.2 _ (.head _); have b := h.2 _ (.tail _ (.head _)); revert a b; simp only [gw, Chk.ok, contains_iff_mem.2 (m rfl)]; cases v.b 0 <;> cases v.b 2 <;> simp +contextual [val]
  · cases k <;> cases e : v.b 2 <;> simp only [StStep.root, gTop, gw, e] <;> rfl
theorem rl_ok {n y q} (h : (rlR P d alg n).Holds o v y q) : let k := o.H DomainTagNumber.it [v.w 5, v.w 6]; let z := (runA (val o) (sh v (P.lgE + 43)) d alg [8]).2; let a := v.w (P.lgE + 51); let m := v.w (P.lgE + 53)
    (sg a m → (rlW P v d n).ok o P Hs sg d alg k z) ∧ q = [(StStep.r k (rlW P v d n) z).root o, k, o.H 1033 [v.w (P.lgE + 51), m]] := by
  obtain ⟨h, -, rfl⟩ := h
  simp only [rlR, rlK, cons_append, forall_mem_cons, forall_mem_append, forall_mem_flatMap] at h
  obtain ⟨h0, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have c := coreK_ok (sg := sg) (k := true) h4
  refine ⟨fun s => ?_, ?_⟩
  · simp only [Rl.ok, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨?_, beq_self_eq_true _⟩, sl_ok h2⟩, sl_ok h3⟩, beq_self_eq_true _⟩, beq_iff_eq.2 (c.1 (forall_mem_singleton.2 s))⟩, ?_⟩, all_eq_true.2 (forall_mem_map.2 fun i m => ?_)⟩
    · exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨rfl, Bool.and_eq_true_iff.2 ⟨kid_ok h1 rfl rfl, rfl⟩⟩, rfl⟩
    · simp only [Rl.inn, rlW, length_map, length_range, map_map, ← tree_val]; exact h0
    · have k := h5 i m
      simp only [lfK, forall_mem_cons, Chk.ok] at k
      refine Bool.and_eq_true_iff.2 ⟨Option.isSome_iff_exists.2 ⟨_, (R_s P _).trans (ite_eq_left (Bool.and_eq_true_iff.2 ⟨(SIn.shape_iff P box _).2 (Tr.sin.unit_ofVars _ _), (live_ok P).1 k.2.2.2⟩))⟩, ?_⟩
      obtain ⟨a, b, c, -⟩ := k
      cases e : v.b (lf P d i) <;> rw [e] at a b c <;> simp only [lfW, e]
      · rfl
      · exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨a, b⟩, c⟩
  · simp only [rlR, StStep.root, Rl.out, rlW, length_map, length_range, map_map, ← tree_val]
    rw [show v.w (P.lgE + 54) = _ from c.2 8 (.head _), show outA (val o) P v d = (fun x => Lf.out o x) ∘ lfW P v d from funext fun i => by cases i <;> rfl]; rfl
end LedgerRules.RecursiveRows.RecursiveSoundness.RowPred
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.RowPred.g_nat
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.RowPred.rl_nat
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.RowPred.g_ok
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.RowPred.rl_ok
