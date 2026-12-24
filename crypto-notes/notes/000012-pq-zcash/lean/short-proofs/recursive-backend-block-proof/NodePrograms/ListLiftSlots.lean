import NodePrograms.SubprogramClient
import NodePrograms.SingleClientGrid
import MonomialLookupsMultiset
/-! The list: lift = true and the parity rows put every listed cell in a slot of some client, lifted from an anchor of the table. -/
set_option linter.deprecated false
namespace NodeLayerPrograms
open TowerProofs.Q Leaf Finset SampledLists.MonomialLookup SampledLists.BuiltInstances Module
open TowerProofs (Q)
noncomputable def eQ : Basis (Fin 128) Z2 Q := .mk indX fun x _ => by
  rw [← apl_id x, apl_sum, Finset.sum_range]
  exact Submodule.sum_mem _ fun b _ => by rw [mul_comm, ← Algebra.smul_def]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
theorem bitQ (k : Fin 128) (x : Q) : SampledLists.MonomialLookup.bit eQ k x = algebraMap Z2 Q (zb (x.bit k)) := by
  have : x = ∑ b : Fin 128, zb (x.bit b) • eQ b := by
    conv_lhs => rw [← apl_id x, apl_sum, Finset.sum_range]
    exact sum_congr rfl fun b _ => by rw [eQ, Basis.mk_apply, mul_comm, Algebra.smul_def]
  rw [SampledLists.MonomialLookup.bit]; conv_lhs => rw [this, eQ.repr_sum_self]
theorem powQ : ∀ b < 128, of (2 ^ b) = (of 2 : Q) ^ b
  | 0, _ => by rw [pow_zero, pow_zero]; rfl
  | b + 1, e => by rw [pow_succ (of 2), ← powQ b (by omega)]; exact (by decide +kernel : ∀ b < 127, of (2 ^ (b + 1)) = of (2 ^ b) * (of 2 : Q)) b (by omega)
def bb (bv : Nat → Nat) (x : Q) (b : Nat) : Q := if bv b = 0 then 0 else if x.bit b then 1 else 0
theorem bbQ {bv} {k : Fin 128} (e : bv k ≠ 0) (x : Q) : SampledLists.MonomialLookup.bit eQ k x = bb bv x k := by rw [bitQ, bb, if_neg e]; cases x.bit k <;> simp [zb]
variable {U V : Pg} {h : Hs} {nt c1 n la lb nl : Nat} {h0 h1 bv xw fr A} (k : lift U h nt c1 n la lb nl h0 h1 bv xw fr A = true) (F : Fill U V nt)
variable (bv xw) in
def cel (W : Nat → Q) (i t : Nat) : Cell Q := ⟨bb bv (W (xw i 0)) (i % 8 * 16 + 15), fun j => bb bv (W (xw i t)) (i % 8 * 16 + j), fun j => bb bv (W (xw i t)) (i % 8 * 16 + 7 + j)⟩
theorem cel_bits (W i t) : (cel bv xw W i t).Bits := by
  have : ∀ x b, IsBit (bb bv x b) := fun x b => by unfold bb IsBit; split_ifs <;> simp
  exact ⟨this .., fun _ => this .., fun _ => this ..⟩
variable (V) in
/-- word g of entry j of the table in views t.., w words an entry -/
def tbl (t w j g : Nat) : Q := (V.vw[t + w * (j / 128) + g]!)[j % 128]!
include k F
theorem lift1 {W Lg} (S : Sat V W Lg) : (∀ i < n, ∃ d : Fin 4 → Q, ∃ a : Fin 2 → Q, (∃ z, Lg 0 0x0a00000040#64 (dg h0 h1) (dg (d 0) (d 1)) (dg (a 0) (a 1))
      (dg (W (nl + 1 + 4 * i)) (W (nl + 1 + 4 * i + 1))) z) ∧ d 2 = W (nl + 1 + 4 * i + 2) ∧ d 3 = W (nl + 1 + 4 * i + 3) ∧
      (∀ g, (cel bv xw W i 1).live * d g = look eQ (of 2) 7 lb nl (cel bv xw W i 1) (tbl V (1 + 2 * 2 ^ la) 4 · g)) ∧
      ∀ g, (cel bv xw W i 0).live * a g = look eQ (of 2) 7 la (2 ^ la) (cel bv xw W i 0) (tbl V 1 2 · g)) ∧
    ∀ j : Fin 128, j.1 < nl → ∑ i : Fin n, SampledLists.MonomialLookup.bit eQ j (mono (of 2) (cel bv xw W i 1).live (cel bv xw W i 1).hi lb) * mono (of 2) 1 (cel bv xw W i 1).lo 7 = W (j + 1) := by
  simp only [lift, Bool.and_eq_true, decide_eq_true_eq] at k
  obtain ⟨⟨⟨⟨⟨⟨a1, a3⟩, a4⟩, n1, n2, n3, n4⟩, a5⟩, a6⟩, a7⟩ := k
  have i0 : ∀ x, view V 0 x = x := fun x => by
    rw [view, F.vw 0 (.inl rfl)]; exact same_eq (fun _ _ => apl_add ..) (fun _ _ => rfl) a1 x
  have hX := xp_ok S i0 (def_ok F S i0 a3 rfl a4)
  have w : ∀ u, pev V W (wv u) = W u := xp_ok S i0 nofun
  have H : ∀ {p}, hasP U fr p = true → pev V W p = 0 := fun e => by rw [← pev_nf, ← of_decide_eq_true e]; exact rowU_ok F S i0 a3 (X := fun _ => none) nofun _
  have H2 : ∀ {p q}, hasP U fr (p ++ q) = true → pev V W p = pev V W q := fun e => CharTwo.add_eq_zero.1 ((pev_app ..).symm.trans (H e))
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at a5
  have B0 : ∀ b : Fin 128, b.1 < nl ∨ b.1 < 2 ^ la → bv b ≠ 0 := fun b e => (a5 b b.2).elim (by omega) fun y => by have := y.1; omega
  have B : ∀ x, ∀ b < 128, pev V W (bp bv x b) = bb bv (W x) b := fun x b e => by
    unfold bp bb; split; · rfl
    have := (a5 b e).resolve_left (by omega)
    rw [pev_at this.1.2, view, F.vw _ (.inr this.1.1)]
    exact same_eq (fun _ _ => apl_add ..) (fun x y => by rw [bit_add]; cases x.bit b <;> cases y.bit b <;> simp [CharTwo.add_self_eq_zero]) this.2 _
  have M : ∀ a x o, ∀ s ≤ 7, o + s ≤ 128 → pev V W (mo bv a x o s) = mono (of 2) (pev V W a) (fun j => bb bv (W x) (o + j)) s := fun a x o s => by
    induction s with
    | zero => exact fun _ _ => rfl
    | succ s ih =>
      intro p q
      rw [mo, pev_mul, ih (by omega) (by omega), pev_cons, pev_sc, B _ _ (by omega), powQ _ ((Nat.pow_lt_pow_right (by omega) (show s < 7 by omega)).trans_eq rfl), mono]
      simp [mul_comm]
  have K : ∀ {i t s u z t0 nk d}, lookOk U (fun u => A.getD u none) bv fr (bp bv (xw i 0) (i % 8 * 16 + 15)) (xw i t) (i % 8 * 16) s u z t0 nk d = true → s ≤ 7 → nk ≤ 128 → nk = nl ∨ nk = 2 ^ la →
      t0 ≤ 300 → d.length ≤ 4 → W u = mono (of 2) 1 (cel bv xw W i t).lo 7 ∧ W z = mono (of 2) (cel bv xw W i t).live (cel bv xw W i t).hi s ∧
      ∀ j < d.length, (cel bv xw W i t).live * W d[j]! = look eQ (of 2) 7 s nk (cel bv xw W i t) (tbl V t0 d.length · j) := fun {i t s u z t0 nk d} e p q q' r y => by
    simp only [lookOk, Bool.and_eq_true, decide_eq_true_eq] at e
    have b := B (xw i 0) (i % 8 * 16 + 15) (by omega)
    have u1 : W u = mono (of 2) 1 (cel bv xw W i t).lo 7 := by rw [← hX, ← pev_nf, e.1.1, pev_nf, M _ _ _ _ le_rfl (by omega)]; simp [pev, cel]
    have z1 : W z = mono (of 2) (cel bv xw W i t).live (cel bv xw W i t).hi s := by rw [← hX, ← pev_nf, e.1.2, pev_nf, M _ _ _ _ p (by omega), b]; rfl
    refine ⟨u1, z1, fun j c => ?_⟩
    have := H2 (List.all_eq_true.1 e.2 j (List.mem_range.2 c))
    rw [pev_mul, b, w, pev_fm, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range] at this
    refine this.trans ?_
    rw [look, ← u1, ← z1]
    refine (sum_bij (fun (x : Fin 128) _ => x.1) (fun x m => by simpa using m) (fun _ _ _ _ => Fin.ext) (fun x m => ⟨⟨x, (mem_range.1 m).trans_le q⟩, by simpa using m, rfl⟩)
      fun x m => ?_).symm
    have : d.length * x.1 ≤ 4 * 128 := Nat.mul_le_mul y x.2.le
    rw [pev_mul, B _ _ x.2, pev_at (by omega), bbQ (B0 x (by have := (mem_filter.1 m).2; omega)), view, apl_sum, Finset.sum_range, SampledLists.MonomialLookup.view]
    exact congrArg _ (sum_congr rfl fun b _ => by rw [bitQ, mul_comm, tbl, show (128 * x.1 + b.1) / 128 = x by omega, show (128 * x.1 + b.1) % 128 = b by omega])
  have l7 : 2 ^ la ≤ 128 := (Nat.pow_le_pow_right (by omega) n2).trans_eq rfl
  have sl := fun i (e : i < n) => List.all_eq_true.1 a6 i (List.mem_range.2 e)
  simp only [slotOk, Bool.and_eq_true, decide_eq_true_eq] at sl
  refine ⟨fun i e => ?_, fun j e => ?_⟩
  · obtain ⟨⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩, b7⟩ := sl i e
    have c := S.calls U.ca[c1 + i]! (by rw [F.ca, getElem!_pos U.ca _ (by omega)]; exact Array.getElem_mem _)
    have c0 := H2 b2; have c1 := H2 b3; have c2 := H2 b4; have c3 := H2 b5
    simp only [pev_app, w] at c0 c1 c2 c3
    rw [show ctr V _ = ctr U _ by rw [ctr, F.ct]; rfl, b1, c2, c3] at c
    rw [show h0 = _ by simpa [pev] using c0.symm, show h1 = _ by simpa [pev] using c1.symm]
    refine ⟨_, _, ?_, ?_, ?_, fun g : Fin 4 => (K b6 n3 n4 (.inl rfl) (by omega) le_rfl).2.2 g g.2, fun g : Fin 2 => (K b7 n2 l7 (.inr rfl) (by omega) (by simp)).2.2 g g.2⟩
    exacts [⟨_, c⟩, rfl, rfl]
  · have := H2 (List.all_eq_true.1 a7 j (List.mem_range.2 e))
    rw [w, pev_fm, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_range] at this
    rw [← this]
    refine sum_congr rfl fun i _ => ?_
    obtain ⟨p, q, -⟩ := K (sl i i.2).1.2 n3 n4 (.inl rfl) (by omega) le_rfl
    rw [pev_mul, B _ _ j.2, w, ← p, ← q, bbQ (B0 j (.inl e))]
/-- Each of the m listed entries is met by some client; words nl + 1 .. of a client are its batch's statement S -/
theorem client_list {Y : Type} [Fintype Y] {W : Y → Nat → Q} {Lg m} (S : ∀ y, Sat V (W y) Lg) (hm : m ≤ 128 * nl)
    (par : ∀ j : Fin 128, j.1 < nl → ∑ y, W y (j + 1) = ∑ b : Fin 128 with 128 * j.1 + b.1 < m, of (2 ^ b.1)) {j} (hj : j < m) :
    let l := tbl V (1 + 2 * 2 ^ la) 4 j; ∃ y, ∃ i < n, ∃ a < 128 * 2 ^ la, (∃ z, Lg 0 0x0a00000040#64 (dg h0 h1) (dg (l 0) (l 1)) (dg (tbl V 1 2 a 0) (tbl V 1 2 a 1))
      (dg (W y (nl + 1 + 4 * i)) (W y (nl + 1 + 4 * i + 1))) z) ∧ W y (nl + 1 + 4 * i + 2) = l 2 ∧ W y (nl + 1 + 4 * i + 3) = l 3 := by
  have he : ∀ b, eQ b = of 2 ^ (b : ℕ) := fun b => by rw [eQ, Basis.mk_apply, powQ _ b.2]
  choose d a c using fun p : Y × Fin n => (lift1 k F (S p.1)).1 p.2 p.2.2
  have c' := fun y => (lift1 k F (S y)).2
  simp only [lift, Bool.and_eq_true, decide_eq_true_eq] at k
  obtain ⟨-, n2, n3, n4⟩ := k.1.1.1.2
  have p7 : ∀ {s}, s ≤ 7 → 2 ^ s ≤ 128 := fun e => (Nat.pow_le_pow_right (by omega) e).trans_eq rfl
  obtain ⟨p, lv, e⟩ := lookup_listed_cover he (p7 le_rfl) (p7 n3) (fun p : Y × Fin n => cel_bits (W p.1) p.2 1) (l := fun j (g : Fin 4) => tbl V (1 + 2 * 2 ^ la) 4 j g) n4 hm
    (fun p => (c p).2.2.2.1) (fun j e => by
      rw [Fintype.sum_prod_type, sum_congr rfl fun y _ => c' y j e, par j e]; exact sum_congr rfl fun b _ => powQ _ b.2) hj
  obtain ⟨u, u1, v, v1, f⟩ := lookup_one_index he (p7 le_rfl) (p7 n2) (cel_bits (W p.1) p.2 0) le_rfl (T := fun j (g : Fin 2) => tbl V 1 2 j g) (c p).2.2.2.2 lv
  obtain ⟨x, y, z, -⟩ := c p
  rw [e] at x y z; rw [f] at x
  exact ⟨p.1, p.2, p.2.2, 128 * v + u, by omega, x, y.symm, z.symm⟩
end NodeLayerPrograms
#print axioms NodeLayerPrograms.client_list
