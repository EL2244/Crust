import LayoutCheckers.CubicGlueRows
/-! tabOf's relation is LayoutChecks.Rel. -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace LayoutChecks
open TowerField RowChecker CompiledCircuits SampledLists SampledLists.BuiltInstances SampledLists.MaskedFront SampledLists.FlatSoundness Module Finset Polynomial
variable {E Pp : Type} [Field E] [Fintype E] [Algebra Z2 E] [Fintype Pp] [DecidableEq Pp] {sel : Bool} {hc : ℕ}
  {b : ByteArray} {d : Dp} (a : Aux E Pp sel d.NI hc) {Cn : ℕ}
  (x : ℕ → K) (β : Cube hc × Fin d.RD → Fin 64 → Z2) (pad : Pp → E)
lemma cube_all : ∀ {k} (N : Nu k) (P : ℕ → Prop), (∀ c, P (N c)) ↔ ∀ I < 2 ^ k, P I := fun N P =>
  ⟨fun h I e => by simpa using h (N.symm ⟨I, e⟩), fun h c => h _ (N c).2⟩
lemma Gl4 {G R Z I : Type} [Fintype G] [DecidableEq G] [Fintype R] [DecidableEq R] [Fintype Z] [DecidableEq Z] [Fintype I] {l}
    (τ : Tab E G R Z Pp I l hc) (β pad c j) : let f := fun i => AdjoinRoot.mk (X ^ 3 + X + 1) ((τ.T i).gl (τ.om β pad) c (τ.bw β i c) j)
    AdjoinRoot.mk _ (τ.Gl β pad 4 c j) = f 0 + f 1 + f 2 + f 3 := by
  simp only [Tab.Gl, Pi.zero_apply, zero_add, map_add]
variable (w : wf d Cn sel = true) (g : gw1 b d = true)
include w
lemma lo : ∀ k s I, lcv (ext b d sel Cn (cells d a Cn β)) (G d k s I) = lcv (cells d a Cn β) (G d k s I) := fun k s I => by
  obtain ⟨-, w2, w3, w4, -, -, -, -, -, w5⟩ := of_decide_eq_true w
  have w5 := fun q m => of_decide_eq_true (List.all_eq_true.1 w5 q m)
  exact lcv_congr _ fun e m => if_pos (by
    obtain ⟨q, mq, n⟩ := List.mem_flatMap.1 m
    rw [atF] at n
    obtain ⟨z, m', rfl⟩ := List.mem_map.1 (List.mem_ite_nil_right.1 n).2
    have := (of_decide_eq_true (List.all_eq_true.1 (w5 q mq).2.2.2 z m')).1
    have := Nat.div_mul_le_self z.1 (2 ^ d.kb)
    have := Nat.mod_lt I (Nat.two_pow_pos d.kb)
    have : 0 < Cn → 2 ^ d.kb ≤ Cn := fun h => Nat.le_of_dvd h (Nat.dvd_of_mod_eq_zero w4)
    dsimp only; split <;> omega)
lemma pb : ∀ i, io a.th (lcv (cells d a Cn β) (G d 3 i 0)).c0 = io a.th (x i) ↔ lcv (cells d a Cn β) (G d 3 i 0) = kT (x i) := fun i => by
  obtain ⟨-, w2, w3, w4, -, -, -, -, -, w5⟩ := of_decide_eq_true w
  have w5 := fun q m => of_decide_eq_true (List.all_eq_true.1 w5 q m)
  have : G d 3 i 0 = kl ((G d 3 i 0).map fun e => (e.1, e.2.c0)) := by
    rw [kl, List.map_map]
    refine ((List.map_congr_left fun e m => ?_).trans (List.map_id _)).symm
    obtain ⟨q, mq, n⟩ := List.mem_flatMap.1 m
    rw [atF, List.mem_ite_nil_right] at n
    obtain ⟨z, m', rfl⟩ := List.mem_map.1 n.2
    have := (w5 q mq).2.1
    rw [if_neg (by omega)] at this
    have := of_decide_eq_true (List.all_eq_true.1 this.2.2.2.2 z m')
    have k : ∀ n, z.2.2.2.getD (n + 1) 0 = [0, 0].getD n 0 := fun n => by rw [← this]; simp
    exact Prod.ext rfl (T.ext rfl (congrArg (BitVec.ofNat 64) (k 0).symm) (congrArg (BitVec.ofNat 64) (k 1).symm))
  exact ⟨fun h => by rw [← io_inj a h, this, ← kl_kT], fun h => by rw [h]; rfl⟩
include g
lemma gl : (∀ c j, X ^ 3 + X + 1 ∣ (tabOf b d a Cn x).Gl β pad 4 c j) ↔ ∀ I < 2 ^ d.NI, ∀ r ∈ instF (G d) I,
    dotv (ext b d sel Cn (cells d a Cn β)) r.ps = lcv (ext b d sel Cn (cells d a Cn β)) r.c := by
  have M := bw_ok (a := a) g w x β
  rw [← cube_all a.nI]
  refine forall_congr' fun c => ?_
  refine Iff.trans (forall_congr' fun j => AdjoinRoot.mk_eq_zero.symm.trans (Eq.congr_left ?_)) ((cube_all a.n6 _).trans (inst_iff a _ _ _).symm)
  have e := fun l => gl_eq (b := b) (Cn := Cn) a x β pad l c ((tabOf b d a Cn x).bw β l c) j
  refine Eq.trans (Gl4 _ _ _ _ _) ((congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (e 0) (e 1)) (e 2)) (e 3)).trans ?_)
  simp only [lo a β w, if_true, Nat.reduceEqDiff, if_false, add_zero, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat]
  rw [← add_assoc, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine congrArg (· + _) (sum_congr rfl fun t m => ?_)
  have := mem_range.1 m
  split_ifs; swap; · simp
  simp only [← add_mul, ← map_add, ← sum_add_distrib, ← mul_add]
  rw [io', io_eq, ext, OV, if_neg (by omega), show (2 ^ 40 + 8 * (a.nI c).1 + t - 2 ^ 40) / 8 = a.nI c by omega,
    show (2 ^ 40 + 8 * (a.nI c).1 + t - 2 ^ 40) % 8 = t by omega]
  refine congrArg (fun s => AdjoinRoot.of _ s * _) (sum_congr rfl fun z m => congrArg (fun s => _ * algebraMap Z2 E s) ?_)
  have zl := mem_range.1 m
  have o : ∀ l < 4, ∀ p < 4096, pr sel p ((layOf b d a Cn x l).ev ((tabOf b d a Cn x).bw β l c)) = _ := fun l h p e => (M c (l + 1) h).pr e
  have op : OP t (z / 4) < 4096 := by unfold OP PP; split <;> omega
  rw [out, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  simp only [List.getD, List.getElem?_map, List.getElem?_range zl, Option.map_some, Option.getD_some, tz_xor, tz_xr, tz_dec, od,
    LinearMap.add_apply, if_true, Nat.reduceEqDiff, if_false, add_zero, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, LinearMap.sum_apply]
  rw [← add_assoc]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun i m => ?_)
  · rw [← o (z % 4) (by omega) _ op]
    have : z % 4 < 4 := by omega
    generalize z % 4 = k at *
    interval_cases k <;> simp
  · have := mem_range.1 m
    split_ifs; exacts [o 3 (by omega) _ (by omega), rfl]
lemma je : ∀ c h i, (tabOf b d a Cn x).je h i ((tabOf b d a Cn x).bw β 4 c) = 0 ↔ let p := 64 * (a.n6 h).1 + i.1
    (p < 3968 → ¬ isO p → ¬ (3520 ≤ p ∧ p < 3552) → low b d sel (Wv d Cn (cells d a Cn β) (a.nI c)) 4 p = false) := fun c h i => by
  have := bw_ok (a := a) g w x β c 4 le_rfl
  generalize (tabOf b d a Cn x).bw β 4 c = v at *
  dsimp only [tabOf]
  split_ifs with k
  · rw [this.pr (by omega), tz0]; exact ⟨fun e _ _ _ => e, fun e => e k.1 k.2.1 k.2.2⟩
  · exact iff_of_true rfl fun p q r => absurd ⟨p, q, r⟩ k
lemma ck : ∀ l < 3, ∀ c u, (layOf b d a Cn x (l + 1)).ck u ((tabOf b d a Cn x).bw β (l + 1) c) = 0 ↔ ((a.n10 u).1 < 384 →
    ¬ isO (3584 + a.n10 u) → 1 < dg b d l 5 (3584 + a.n10 u) → low b d sel (Wv d Cn (cells d a Cn β) (a.nI c)) (l + 1) (3584 + a.n10 u) = false) := fun l h c u => by
  have := bw_ok (a := a) g w x β c (l + 1) (by omega)
  generalize (tabOf b d a Cn x).bw β (l + 1) c = v at *
  dsimp only [layOf]
  rw [Nat.add_sub_cancel]
  split_ifs with k
  · rw [this.pr (by omega), tz0]; exact ⟨fun e _ _ _ => e, fun e => e k.2.1 k.2.2.1 k.2.2.2⟩
  · exact iff_of_true rfl fun p q r => absurd ⟨l.succ_pos, p, q, r⟩ k
theorem rel_iff : (tabOf b d a Cn x).Rel β pad ↔ Rel b d sel Cn (cells d a Cn β) x := by
  have gl := gl a x β pad w g; have je := je a x β w g; have ck := ck a x β w g; have pb := pb a x β w
  refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨if_pos rfl, (cube_all a.nI _).1 fun c => ⟨fun p e => ?_, fun l h p e k k' => ?_⟩, gl.1 h2, (cube_all a.n2 _).1 fun j => (pb _).1
      ((fm_ok a x β pad 0 _).symm.trans ((h3 3 (by omega)).2 j))⟩,
    fun R => ⟨⟨fun c h i => (je c h i).2 ((R.gates _ (a.nI c).2).1 _), gl.2 R.glue⟩, fun l h => ⟨fun c u => ?_, fun j => ?_⟩⟩⟩
  · have := (je c _ _).1 (h1 c (a.n6.symm ⟨p / 64, by omega⟩) ⟨p % 64, by omega⟩)
    simp only [Equiv.apply_symm_apply, Nat.div_add_mod] at this
    exact this e
  · have r := (gw g (by omega) e).2 k'
    have := (ck l h c _).1 ((h3 (l + 1) (by omega)).1 c (a.n10.symm ⟨p - 3584, by omega⟩))
    simp only [Equiv.apply_symm_apply, Nat.add_sub_cancel' r.1] at this
    exact this (by omega) k k'
  · cases l with
    | zero => rfl
    | succ l => exact (ck l (by omega) c u).2 fun e => (R.gates _ (a.nI c).2).2 l (by omega) _ (by omega)
  · by_cases k : l = 3
    · subst k; exact (fm_ok a x β pad 0 _).trans ((pb _).2 (R.pub _ (a.n2 j).2))
    · dsimp only [tabOf, layOf]; rw [if_neg k, if_neg k]; rfl
end LayoutChecks
#print axioms LayoutChecks.rel_iff
