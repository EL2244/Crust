import VrfRefine.AsconRingHash.Proof.Orders
/-! # The premises hold together: all tables are computed by some calls, and every ring is loaded by some value -/
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math
open VrfRefine.AsconRingHash
open VrfRefine.Primitives (el)
namespace Witness

theorem number_onto (k : ℕ) (f : ℕ → ZMod 2) : ∃ n < 2 ^ k, ∀ t < k, bit n t = f t :=
  ⟨Nat.ofBits fun t : Fin k => decide (f t = 1), Nat.ofBits_lt_two_pow _, fun t h => by
    rw [bit, Nat.testBit_ofBits_lt _ _ h]; generalize f t = c; revert c; decide⟩
theorem scalar_onto (ty : UScalarTy) {n} (h : n < 2 ^ ty.numBits) : ∃ a : UScalar ty, a.val = n := ⟨⟨.ofNatLT n h⟩, rfl⟩
theorem array_onto {α : Type} [Inhabited α] (N : Usize) {P : ℕ → α → Prop} (h : ∀ i < N.val, ∃ a, P i a) :
    ∃ a : Array α N, ∀ i < N.val, P i a.val[i]! := by
  choose f hf using h
  exact ⟨.from (List.ofFn fun i : Fin N.val => f i i.2) (by simp), fun i hi => by simpa [hi] using hf i hi⟩
theorem words_onto (N : Usize) (f : ℕ → ZMod 2) : ∃ a : Array U64 N, ∀ t < 64 * N.val, bit (words a.val) t = f t := by
  obtain ⟨a, h⟩ := array_onto N (P := fun i (x : U64) => ∀ t < 64, bit x.val t = f (64 * i + t)) fun i _ => by
    obtain ⟨n, hn, h⟩ := number_onto 64 fun t => f (64 * i + t)
    obtain ⟨x, rfl⟩ := scalar_onto .U64 hn
    exact ⟨x, h⟩
  exact ⟨a, fun t ht => by rw [bit, testBit_words, ← bit, h _ (by omega) _ (by omega), Nat.div_add_mod]⟩
theorem state_onto (v : Block) : ∃ a, state a = v := by
  obtain ⟨a, h⟩ := words_onto 5#usize fun t => v (.ofNat 5 (t / 64)) t
  refine ⟨a, funext₂ fun i j => (h _ (by have := j.val_lt; have := i.2; simp; omega)).trans ?_⟩
  have := j.val_lt; have := i.2
  congr 1
  · ext; simp only [Fin.val_ofNat]; omega
  · exact ZMod.val_injective 64 (by rw [ZMod.val_natCast]; omega)
theorem digest_onto (d : BitVec 256) : ∃ a, digest a = d := by
  obtain ⟨a, h⟩ := words_onto 4#usize (bit d.toNat)
  refine ⟨a, BitVec.eq_of_getLsbD_eq fun t ht => ?_⟩
  have := h t ht
  rw [digest, word, BitVec.getLsbD_ofNat, Nat.shiftRight_zero, decide_eq_true ht, Bool.true_and, ← BitVec.testBit_toNat]
  revert this; unfold bit; cases (words a.val).testBit t <;> cases d.toNat.testBit t <;> simp
theorem tape_onto (i) (x : W.S.Tape i) : ∃ l, tape l i = x := by
  let p : Wire c10 ⊕ W.S.Mask × Fin 11 → ℕ := Sum.elim wire fun y => 1195 + 11 * mask y.1 + y.2
  have hp : Function.Injective p := by
    rintro (a | ⟨m, t⟩) (b | ⟨m', t'⟩) h <;> simp only [p, Sum.elim_inl, Sum.elim_inr] at h
    · rw [wire_inj h]
    · have := wire_lt a; omega
    · have := wire_lt b; omega
    · have := radix (a := mask m) (a' := mask m') t.2 t'.2 (by omega)
      rw [mask_inj this.1, Fin.ext this.2]
  obtain ⟨a, h⟩ := words_onto 22#usize (Function.extend p (Sum.elim x.2.1 fun y => x.2.2 y.1 y.2) 0)
  obtain ⟨c, hc⟩ := digest_onto x.1
  refine ⟨⟨c, a⟩, Prod.ext hc (Prod.ext (funext fun w => ?_) (funext₂ fun m t => ?_))⟩
  · exact (h _ ((wire_lt w).trans (by decide))).trans (hp.extend_apply _ _ (.inl w))
  · have := mask_lt m; have : t.val < 11 := t.2
    exact (h _ (show _ < 64 * 22 by omega)).trans (hp.extend_apply _ _ (.inr (m, t)))
theorem pair_onto (y : BitVec 128 × BitVec 128) : ∃ o : Array U128 2#usize, (o.val[0]!.bv, o.val[1]!.bv) = y :=
  let ⟨o, h⟩ := array_onto 2#usize (P := fun i (x : U128) => x.bv = if i = 0 then y.1 else y.2) fun _ _ => ⟨⟨_⟩, rfl⟩
  ⟨o, Prod.ext (h 0 (by decide)) (h 1 (by decide))⟩
theorem elements_onto {ι : Type} {p : ι → ℕ} (hp : Function.Injective p) (N : Usize) (h : ∀ i, p i < N.val) (y : ι → Gf 128) :
    ∃ v : alloc.vec.Vec U128, v.val.length = N.val ∧ ∀ i, el v.val[p i]! = y i := by
  obtain ⟨a, ha⟩ := array_onto N (P := fun n (x : U128) => el x = Function.extend p y 0 n) fun n _ => ⟨⟨_⟩, rfl⟩
  exact ⟨⟨a.to_slice⟩, by simp, fun i => by rw [vec_mk_val, to_slice_val, ha _ (h i), hp.extend_apply]⟩
theorem labels_onto (y : G.E → Vrf.Vole.Bits W.S.Mask) :
    ∃ o : Array U64 312#usize, (∀ a ∈ o.val, a.val < 2 ^ 12) ∧ ∀ e m, bit o.val[Crt.index e]!.val (mask m) = y e m := by
  obtain ⟨o, h⟩ := array_onto 312#usize (P := fun n (x : U64) => x.val < 2 ^ 12 ∧
      ∀ m, bit x.val (mask m) = Function.extend Crt.index y 0 n m) fun n _ => by
    obtain ⟨k, hk, h⟩ := number_onto 12 (Function.extend mask (Function.extend Crt.index y 0 n) 0)
    obtain ⟨x, rfl⟩ := scalar_onto .U64 (hk.trans (by decide))
    exact ⟨x, hk, fun m => (h _ (mask_lt m)).trans (mask_inj.extend_apply ..)⟩
  refine ⟨o, fun a ha => ?_, fun e m => by rw [(h _ (index_lt e)).2, index_inj.extend_apply]⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  exact getElem!_pos o.val i hi ▸ (h i (o.property ▸ hi)).1
theorem grind_onto (c : G.Chal) (g : Fin (2 ^ 16)) :
    ∃ y : U128 × U64, chal y.1.val 0 = c ∧ y.1.val / 2 ^ 121 + 128 * (y.2.val % 512) = g.val := by
  obtain ⟨n, hn, h⟩ := number_onto 121 fun t => c ⟨⟨Fin.ofNat 11 (t / 11), Fin.ofNat 11 t⟩, trivial⟩
  have := g.2
  obtain ⟨b, hb⟩ := scalar_onto .U128 (show 2 ^ 121 * (g.val % 128) + n < 2 ^ 128 by omega)
  obtain ⟨w, hw⟩ := scalar_onto .U64 (show g.val / 128 < 2 ^ 64 by omega)
  refine ⟨(b, w), funext fun ⟨⟨i, t⟩, _⟩ => ?_, by
    rw [hb, hw, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hn]; omega⟩
  have : i.val < 11 := i.2
  have : t.val < 11 := t.2
  show bit b.val (0 + 11 * i.val + t.val) = _
  rw [hb, bit, Nat.testBit_two_pow_mul_add _ hn, if_pos (show 0 + 11 * i.val + t.val < 121 by omega), ← bit, h _ (by omega),
    show Fin.ofNat 11 ((0 + 11 * i.val + t.val) / 11) = i from Fin.ext (by simp only [Fin.val_ofNat]; omega),
    show Fin.ofNat 11 (0 + 11 * i.val + t.val) = t from Fin.ext (by simp only [Fin.val_ofNat]; omega)]
end Witness
open Witness

/-- In each suite, all tables are computed by some calls. -/
theorem computes_met (u : params.Suite) (T : Tables) : ∃ X, Computes X u T := by
  choose S hS using state_onto
  choose D hD using digest_onto
  choose L hL using labels_onto
  choose M hM using fun h => elements_onto (p := fun x : Fin 4 × _ => 1203 * x.1.val + column x.2)
    (fun a b e => have := radix (column_lt _) (column_lt _) e; Prod.ext (Fin.ext this.1) (column_inj this.2)) 4812#usize
    (fun x => by have := column_lt x.2; have := x.1.2; simp; omega) fun x => (T.g (.one (digest h))).1 x.1 x.2
  choose C hC using fun h => elements_onto check_inj 2544#usize check_lt (T.g (.chi (digest h)))
  choose N hN using fun h (p : Array U64 8#usize) (s : Array U128 8#usize) => array_onto 8#usize (P := fun i (o : Array U128 2#usize) =>
    (o.val[0]!.bv, o.val[1]!.bv) = T.g (.node (digest h) p.val[i]!.val s.val[i]!.bv)) fun _ _ => pair_onto _
  choose F hF using fun h (p : Array U64 8#usize) (s : Array U128 8#usize) => array_onto 8#usize (P := fun i o =>
    let x := leafAt p.val[i]!.val; tape o x.1 = T.g (.leaf (digest h) x.1 x.2 s.val[i]!.bv)) fun _ _ => tape_onto ..
  choose Y hY using grind_onto
  let y := fun h (c : Fin (2 ^ 32)) => Y (T.g (.delta (digest h) c)) (T.g (.grind (digest h) c))
  choose B hB using fun h (f : U64) => array_onto 8#usize (P := fun i b => b = (y h (.ofNat _ (f.val + i))).1) fun _ _ => ⟨_, rfl⟩
  choose A hA using fun h (f : U64) => array_onto 8#usize (P := fun i b => b = (y h (.ofNat _ (f.val + i))).2) fun _ _ => ⟨_, rfl⟩
  refine ⟨{
    oracle_key_point := ok (S (T.H none))
    oracle_input_point x := ok (S (T.H (some (input x))))
    oracle_output x v := ok (arr 32#usize (T.out (input x) (state v)))
    oracle_ring _ := ok (D 0)
    oracle_statement s v r := ok (D (T.g (.salt (T.st (fun i => state s.ring.keys.val[i.val]!) (input s.input)
      (bytes s.message.val) (state v)) r.bv)))
    oracle_nodes _ h p s := ok (N h p s)
    oracle_leaves _ h p s := ok (F h p s)
    oracle_labels h l := ok (L fun e => T.g (.label (digest h) none e (label l.val[Crt.index e]!)))
    oracle_first_message h c b := ok (D (T.g (.first none (digest h)
      (commitments c.val, Code.fix (bnum b.val) 0, garbled (bnum b.val) (8 * 1644)) ())))
    oracle_line_matrix _ h := ok (M h)
    oracle_second_message h α β := ok (D (T.g (.second (digest h) (elements α.val) (elements β.val) ())))
    oracle_constraint_weights _ h := ok (C h)
    oracle_third_message h a c := ok (D (T.g (.third (digest h) (fun k => elements a.val (Fin.rev k)) (el c))))
    oracle_grinding h f := ok (B h f, A h f) },
    (spec_ok _).2 (hS _), fun _ => (spec_ok _).2 (hS _), fun _ _ => (spec_ok _).2 (fixed_arr 32#usize _),
    fun _ _ => (spec_ok _).2 trivial, fun _ _ _ _ _ h => (spec_ok _).2 (funext h.keys ▸ hD _), fun h p s _ => (spec_ok _).2 (hN h p s),
    fun h p s x e => (spec_ok _).2 fun i => ?_, fun _ _ _ _ => (spec_ok _).2 (hL _), fun _ _ _ _ _ => (spec_ok _).2 (hD _),
    fun h => (spec_ok _).2 ⟨(hM h).1, fun r k => (hM h).2 (r, k)⟩, fun _ _ _ => (spec_ok _).2 (hD _), fun h => (spec_ok _).2 (hC h),
    fun _ _ _ => (spec_ok _).2 (hD _), fun h f _ => (spec_ok _).2 fun i hi c e => ?_⟩
  · have := hF h p s i i.2
    rwa [e, leafAt_spotOf] at this
  · rw [hB h f i hi, hA h f i hi, ← e, Fin.ofNat_val_eq_self]
    exact hY ..
/-- Every ring is loaded by some value. -/
theorem loaded_met {X u T} (h : Computes X u T) (R : Fin 1024 → Block) : ∃ r, Loaded X r R := by
  obtain ⟨a, ha⟩ := array_onto 1024#usize (P := fun i k => state k = R (.ofNat _ i)) fun _ _ => state_onto _
  obtain ⟨d, hd, -⟩ := spec_imp_exists (h.ring a.to_slice (by simp))
  exact ⟨⟨⟨a.to_slice⟩, d⟩, by simp, fun i => by rw [vec_mk_val, to_slice_val, ha i i.2, Fin.ofNat_val_eq_self], hd⟩
end VrfRefine.AsconRing
