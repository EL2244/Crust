import VrfRefine.AsconVrf.Proof.Forest
/-! # From leaves to rows -/
noncomputable section
namespace VrfRefine.AsconVrf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog)
open Vrf.Math (bit Gf)
open Cipher (Blk Dg num mno)
open Vrf.Symmetric.AsconVrf (Wit wire St Block high quad)
open VrfRefine.Vole Gadget Shape
open lean lean.vole Finset Seeds
variable [Ext] {s : Size} {H : Tables s} [C : Computes s H] {p : lean.params.Params}
variable (σ : salt.Salt) {d : Dg} (hσ : SaltIs H σ d)
include hσ

@[step] theorem reconstruct_spec (π : proof.Proof) (c : U128) (h : Wf s π) (hc : ChalIs s c (held s π).2.later.c) :
    Vole.reconstruct σ π c ⦃ v =>
      let D := (held s π).2; let x := regrown H d D.later.c D.opening; let t := tapesBut H d x D.later.c D.hidden
      RowsIs s v.rows.val (corrected (rows x t D.later.c) D.fix D.later.c) ∧ bytes v.digest.val = digestOf H t ⦄ := by
  have seeds := seed_spec π h
  have coms := commitment_spec π h
  have fixes := correction_spec π h
  generalize (held s π).2 = D at hc seeds coms fixes ⊢
  have := usize_big
  unfold Vole.reconstruct Vole.reconstruct_loop0
  step with room h.1 as ⟨w0, hw0⟩
  step with tree_count_spec h.1 as ⟨n, hn⟩
  generalize hx : regrown H d D.later.c D.opening = x
  generalize ht : tapesBut H d x D.later.c D.hidden = tp
  let I := fun (k : ℕ) (y : alloc.vec.Vec U8 × alloc.vec.Vec Share) => Coms y.1.val k (fun i j => (tp i j).1) ∧
    Upto y.2.val k fun q r => ShareIs s r q.1 (corrected (rows x tp D.later.c) D.fix D.later.c q)
  refine spec_bind (index_loop _ I (I s.τ) _ _ _ (by simp) ⟨by simp [Coms, hw0], .nil⟩ ?_ ?_) ?_
  · rintro k it it' ⟨w, r⟩ hk e ⟨c1, c2⟩
    simp only [Vole.reconstruct_loop0.body, e, bind_tc_ok, Vole.reconstruct_loop0_loop0, Vole.reconstruct_loop0_loop1]
    obtain ⟨i, hi⟩ : ∃ i : Fin s.τ, i = ⟨k.val, hn ▸ hk⟩ := ⟨_, rfl⟩
    have ki : k.val = i.val := by rw [hi]
    simp only [ki] at c1 c2 ⊢
    obtain ⟨-, b1, -, b2⟩ := (Size.bounds s (Slice U8)).2.2.2.2.2.2.2 i
    obtain ⟨b3, b4⟩ := batches i
    refine spec_bind (tree_spec h.1 k (hn ▸ hk)) fun t ht' => ?_
    rw [← hi] at ht'
    have hd := ht'.2.1
    refine spec_bind (hidden_leaf_spec c t hc ht') fun j ⟨j1, j2⟩ => ?_
    refine spec_bind (push_loop _ (fun u y => ∀ hu, blk y = D.opening ⟨i, ⟨u, hu⟩⟩) _ _ ?_ ?_) fun sib ⟨m, m1, m2⟩ => ?_
    · intro u it it' z hu e hz
      simp only [Vole.reconstruct_loop0_loop0.body, e, bind_tc_ok]
      have e1 := pos_eq_start i ⟨u.val, hd ▸ hu⟩
      have e2 := pos_lt s ⟨i, ⟨u.val, hd ▸ hu⟩⟩
      have := (Size.bounds s (Slice U8)).2.2.2.1
      have := ht'.2.2
      simp only at e1
      step as ⟨a, ha⟩
      refine spec_bind (seeds a (by omega)) fun y hy => ?_
      have : z.val.length = u.val := by simpa using hz
      step as ⟨z', hz'⟩
      exact ⟨y, z', fun _ => hy _ (by omega), hz', rfl⟩
    · intro it it' z e; simp [Vole.reconstruct_loop0_loop0.body, e]
    obtain rfl : sib.val = m := m1
    refine spec_bind (regrow_spec σ hσ t ht' _ j (o := D.opening) (by rw [deref_val, m2.1, hd])
      (fun u => by rw [deref_val]; exact m2.2 u (u.2.trans_eq hd.symm) u.2) j1 j2) fun lv ⟨l1, l2⟩ => ?_
    refine spec_bind (hash_new h.1 σ hσ t ht') fun hs hh => spec_bind (coms k (hn ▸ hk)) fun a ha => ?_
    refine spec_bind (sum_spec hh _ (by rw [deref_val]; omega) _ _ c1.short) ?_
    rintro ⟨sm, w'⟩ ⟨s1, s2⟩
    simp only [deref_val, l1] at s1 s2
    rw [← hi] at ha
    rw [hx] at l2
    have zero := stand_zero (H := H) (i := i) (some (j, a)) d fun j => blk lv.val[j]!
    have hid := com_stand ha j fun j => out H d i j (blk lv.val[j]!)
    have but : ∀ u < 2 ^ (s.G.n i + 1), u ≠ j.val → stand (some (j, a)) (fun j => out H d i j (blk lv.val[j]!)) u 0 = x i (Size.leaf _ u) ∧
        tp i (Size.leaf _ u) = tape (PP s) i (stand (some (j, a)) (fun j => out H d i j (blk lv.val[j]!)) u) := fun u hu ne => by
      have : stand (some (j, a)) (fun j => out H d i j (blk lv.val[j]!)) u = out H d i u (x i (Size.leaf _ u)) :=
        funext fun n => by simp only [stand, ne, false_and, if_false, l2 u hu ne]
      rw [this, ← ht, tapesBut, if_neg (fun e => ne (leaf_injective hu j1 (e.trans j2.symm))), tapes_eq d x hu]
      exact ⟨rfl, rfl⟩
    generalize stand (some (j, a)) (fun j => out H d i j (blk lv.val[j]!)) = f at s1 s2 zero hid but
    step with total_spec hs hh.1 hh.2.1 sm.deref (by rwa [deref_val]) (Nat.succ_le_succ (b2.trans (by omega))) zero as ⟨tot, h1⟩
    refine spec_bind (fixes k (hn ▸ hk)) fun fx hfx => ?_
    rw [← hi] at hfx
    step as ⟨wb, hwb⟩
    have h2 : ShareIs s ⟨wb, tot.masks⟩ i (_ + (_, 0)) := ⟨h1.1.add hfx hwb, by simpa using h1.2⟩
    refine spec_bind (push_loop _ (fun u y => ∀ hu, ShareIs s y i (corrected (rows x tp D.later.c) D.fix D.later.c ⟨i, ⟨u, hu⟩⟩)) _ _ ?_ ?_)
      fun r' ⟨m, m1, m2⟩ => (spec_ok _).2 ⟨_, rfl, c1.step (g := fun u => com _ (f u)) (fun u hu => ?_) s2, m1 ▸ c2.step (by rwa [hd] at m2)⟩
    · intro u it it' z hu e hz
      simp only [Vole.reconstruct_loop0_loop1.body, e, bind_tc_ok, Std.lift]
      have := c2.short
      step with row_spec hs hh.1 hh.2.1 sm.deref (by rwa [deref_val]) (Nat.succ_le_succ (b2.trans (by omega))) zero u (by omega) as ⟨y, hy⟩
      step as ⟨b, hb⟩
      refine spec_bind (share_add_if hy h2 b) fun y' hy' => ?_
      rw [hb, cast128, ← bit] at hy'
      step as ⟨z', hz'⟩
      refine ⟨y', z', fun hu => ?_, hz', rfl⟩
      have e1 : spot D.later.c ⟨i, ⟨u.val, hu⟩⟩ = bit j.val u.val := (congrFun j2 ⟨u.val, hu⟩).symm
      rw [b3, smul_add, ← add_assoc, row_but (n := s.G.n i) _ (share x tp i)
        (fun v hv ne => (share_eq (PP s) i x tp _ _ (but v hv ne).1 (but v hv ne).2).symm) ⟨u.val, hu⟩] at hy'
      rw [corrected, dif_pos trivial, rows, e1]
      convert hy' using 1
      exact Prod.ext rfl (by simp; rfl)
    · intro it it' z e; simp [Vole.reconstruct_loop0_loop1.body, e]
    · by_cases c : u = j.val
      · rw [c, hid, j2, ← ht, tapesBut, if_pos rfl]
      · rw [(but u hu c).2]; rfl
  · rintro it it' ⟨w, r⟩ e c
    simp only [Vole.reconstruct_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ c⟩
  · rintro ⟨w, r⟩ ⟨c1, c2⟩
    step with digest_spec c1 as ⟨g, hg⟩
    exact ⟨c2.done, hg⟩
@[step] theorem commit_spec (hp : size p = s) (tops : Slice (Array U128 2#usize)) {a δ} (h : TopsIs s tops.val a δ) :
    Vole.commit p σ tops ⦃ v totals =>
      let x := grown H d a δ; let t := tapes H d x
      RowsIs s v.rows.val (rows x t 0) ∧ bytes v.digest.val = digestOf H t ∧ TotalsIs s totals.val fun i => ∑ j, share x t i j ⦄ := by
  have := usize_big
  have := (Size.bounds s (Slice U8)).2.1
  have := h.1
  unfold Vole.commit Vole.commit_loop0
  step with room hp as ⟨w0, hw0⟩
  step with tree_count_spec hp as ⟨n, hn⟩
  generalize hx : grown H d a δ = x
  let I := fun (k : ℕ) (y : alloc.vec.Vec U8 × alloc.vec.Vec Share × alloc.vec.Vec Share) =>
    Coms y.1.val k (fun i j => (tapes H d x i j).1) ∧ Upto y.2.1.val k (fun q r => ShareIs s r q.1 (rows x (tapes H d x) 0 q)) ∧
    Are y.2.2.val k fun k r => ∀ hk, ShareIs s r ⟨k, hk⟩ (∑ j, share x (tapes H d x) ⟨k, hk⟩ j)
  refine spec_bind (index_loop _ I (I s.τ) _ _ _ (by simp) ⟨by simp [Coms, hw0], .nil, .nil⟩ ?_ ?_) ?_
  · rintro k it it' ⟨w, r, tt⟩ hk e ⟨c1, c2, c3⟩
    simp only [Vole.commit_loop0.body, e, bind_tc_ok, Vole.commit_loop0_loop0]
    obtain ⟨i, hi⟩ : ∃ i : Fin s.τ, i = ⟨k.val, hn ▸ hk⟩ := ⟨_, rfl⟩
    have ki : k.val = i.val := by rw [hi]
    obtain ⟨-, b1, -, b2⟩ := (Size.bounds s (Slice U8)).2.2.2.2.2.2.2 i
    obtain ⟨b3, b4⟩ := batches i
    refine spec_bind (tree_spec hp k (hn ▸ hk)) fun t ht' => ?_
    rw [← hi] at ht'
    have hd := ht'.2.1
    step as ⟨top, htop⟩
    rw [← getElem!_pos, ki] at htop
    simp only [ki] at c1 c2 c3 ⊢
    refine spec_bind (grow_spec σ hσ t ht' top (htop ▸ (h.2 i).1) (htop ▸ (h.2 i).2)) fun lv ⟨l1, l2⟩ => ?_
    refine spec_bind (hash_new hp σ hσ t ht') fun hs hh => ?_
    refine spec_bind (sum_spec hh _ (by rw [deref_val]; omega) _ _ c1.short) ?_
    rintro ⟨sm, w'⟩ ⟨s1, s2⟩
    simp only [deref_val, l1] at s1 s2
    rw [hx] at l2
    have zero := stand_zero (H := H) (i := i) none d fun j => blk lv.val[j]!
    have all : ∀ u < 2 ^ (s.G.n i + 1), stand none (fun j => out H d i j (blk lv.val[j]!)) u = out H d i u (x i (Size.leaf _ u)) :=
      fun u hu => funext fun n => by simp only [stand, l2 u hu]
    generalize stand none (fun j => out H d i j (blk lv.val[j]!)) = f at s1 s2 zero all
    have sh : ∀ u < 2 ^ (s.G.n i + 1), cut (PP s) i (f u) = share x (tapes H d x) i (Size.leaf _ u) := fun u hu => by
      rw [all u hu]; exact (share_eq (PP s) i x _ _ _ rfl (tapes_eq d x hu)).symm
    refine spec_bind (push_loop _ (fun u y => ∀ hu, ShareIs s y i (rows x (tapes H d x) 0 ⟨i, ⟨u, hu⟩⟩)) _ _ ?_ ?_) fun r' ⟨m, m1, m2⟩ => ?_
    · intro u it it' z hu e hz
      simp only [Vole.commit_loop0_loop0.body, e, bind_tc_ok]
      have := c2.short
      step with row_spec hs hh.1 hh.2.1 sm.deref (by rwa [deref_val]) (Nat.succ_le_succ (b2.trans (by omega))) zero u (by omega) as ⟨y, hy⟩
      step as ⟨z', hz'⟩
      refine ⟨y, z', fun hu => ?_, hz', rfl⟩
      rw [b3, row_all (n := s.G.n i) _ _ sh ⟨u.val, hu⟩] at hy
      rwa [rows, spot_eq]
    · intro it it' z e; simp [Vole.commit_loop0_loop0.body, e]
    step with total_spec hs hh.1 hh.2.1 sm.deref (by rwa [deref_val]) (Nat.succ_le_succ (b2.trans (by omega))) zero as ⟨tot, h1⟩
    have := c3.1
    step as ⟨tt', h2⟩
    refine ⟨_, rfl, c1.step (g := fun u => com _ (f u)) (fun u hu => ?_) s2, m1 ▸ c2.step (by rwa [hd] at m2), h2 ▸ c3.snoc fun _ => ?_⟩
    · rw [all u hu, tapes_eq d x hu]; rfl
    · rwa [b3, sum_congr rfl fun u hu => sh u (mem_range.1 hu), ← sum_leaf] at h1
  · rintro it it' ⟨w, r, tt⟩ e c
    simp only [Vole.commit_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ c⟩
  · rintro ⟨w, r, tt⟩ ⟨c1, c2, c3⟩
    step with digest_spec c1 as ⟨g, hg⟩
    exact ⟨c2.done, hg, c3.1, fun i => c3.2 i i.2 i.2⟩
@[step] theorem vole_open_spec (hp : size p = s) (tops : Slice (Array U128 2#usize)) (c : U128) (v : alloc.vec.Vec U8) {a δ x}
    (h : TopsIs s tops.val a δ) (hc : ChalIs s c x) (hv : v.val.length ≤ 10000) :
    Vole.open p σ tops c v ⦃ r => bytes r.val = bytes v.val ++ put (16 * s.b) (seedAt s) (Function.uncurry (revealed H d a δ x)) ++
      put (s.c * s.τ) (comAt s) (Function.uncurry fun i => (tapes H d (grown H d a δ) i (part x i)).1) ⦄ := by
  have := usize_big
  obtain ⟨-, b0, -, b1, -, b2, -⟩ := Size.bounds s (Slice U8)
  have := h.1
  have : s.c * s.τ ≤ 19 * 14 := Nat.mul_le_mul b2 b0
  unfold Vole.open Vole.open_loop0 Vole.open_loop1
  step with tree_count_spec hp as ⟨n, hn⟩
  generalize hg : (fun i => (tapes H d (grown H d a δ) i (part x i)).1) = g
  let g' := fun k => str (if l : k < s.τ then g ⟨k, l⟩ else 0 : Bits (Fin (8 * s.c)))
  have lg : ∀ k, (g' k).length = s.c := fun k => by rw [length_str]; omega
  let I := fun (k : ℕ) (y : alloc.vec.Vec U128 × alloc.vec.Vec U8) =>
    Upto (y.1.val.map blk) k (fun q r => r = revealed H d a δ x q) ∧ bytes y.2.val = (List.range k).flatMap g'
  refine spec_bind (index_loop _ I (I s.τ) _ _ _ (by simp) ⟨.nil, rfl⟩ ?_ ?_) ?_
  · rintro k it it' ⟨sib, w⟩ hk e ⟨c1, c2⟩
    simp only [Vole.open_loop0.body, e, bind_tc_ok]
    obtain ⟨i, hi⟩ : ∃ i : Fin s.τ, i = ⟨k.val, hn ▸ hk⟩ := ⟨_, rfl⟩
    have ki : k.val = i.val := by rw [hi]
    refine spec_bind (tree_spec hp k (hn ▸ hk)) fun t ht' => ?_
    rw [← hi] at ht'
    refine spec_bind (hidden_leaf_spec c t hc ht') fun j ⟨j1, j2⟩ => ?_
    step as ⟨top, htop⟩
    rw [← getElem!_pos, ki] at htop
    simp only [ki] at c1 c2 ⊢
    have l1 : sib.val.length ≤ 117 := by simpa using c1.short
    have l2 : w.val.length = s.c * i := by simpa [-List.length_flatMap, length_flat _ lg] using congrArg List.length c2
    have : s.c * i ≤ 19 * 14 := Nat.mul_le_mul b2 (by omega)
    step with open_spec σ hσ t ht' top j sib (htop ▸ (h.2 i).1) (htop ▸ (h.2 i).2) j1 j2 (by omega) as ⟨y, sib', y1, y2⟩
    refine spec_bind (hash_new hp σ hσ t ht') fun hs hh => ?_
    step with store_commitment_spec hh y j w (by omega) as ⟨w', hw⟩
    refine ⟨_, rfl, y2 ▸ c1.step ⟨by simp, fun u hu _ => by rw [getElem!_pos _ _ (by simpa using hu), List.getElem_ofFn]⟩, ?_⟩
    simp only [hw, c2, List.range_succ, List.flatMap_append, List.flatMap_singleton, g', dif_pos i.2, ← hg, y1]
    rw [← j2, tapes_eq d _ j1]; rfl
  · rintro it it' ⟨w, r⟩ e c
    simp only [Vole.open_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ c⟩
  · rintro ⟨sib, w⟩ ⟨c1, c2⟩
    obtain ⟨c1, c3⟩ := c1.done
    rw [List.length_map] at c1
    have l2 : w.val.length = s.c * s.τ := by simpa [-List.length_flatMap, length_flat _ lg] using congrArg List.length c2
    refine spec_bind (flat_loop _ (fun k => pack 16 (bit sib.val[k]!.val)) 16 (by simp) _ v ?_ ?_) fun u hu => ?_
    · intro k it it' z hk e hz
      simp only [Vole.open_loop1.body, e, bind_tc_ok]
      have := VrfRefine.AsconVrf.Layout.block
      have : k.val < sib.val.length := by simpa using hk
      step as ⟨y, hy⟩; step as ⟨y', hy'⟩; step as ⟨z', hz'⟩
      exact ⟨z', by rw [hz', VrfRefine.AsconVrf.Layout.block, hy', hy, getElem!_pos sib.val], rfl⟩
    · intro it it' z e; simp [Vole.open_loop1.body, e]
    rw [vec_len_val, c1, flat_eq_put (w := 16) (pos_injective s) (pos_lt s) (fun _ => pos_onto s) (by simp) (revealed H d a δ x) fun q => by
      rw [← c3 q, getElem!_pos (sib.val.map blk) _ (by simpa [c1] using pos_lt s q), List.getElem_map, ← getElem!_pos]
      exact (str_eq_pack (n := 16) _ _ fun _ => rfl).symm] at hu
    have l3 : u.val.length = v.val.length + 16 * s.b := by simpa using congrArg List.length hu
    refine spec_mono (extend_spec _ _ (by rw [deref_val]; omega)) fun r hr => ?_
    rw [hr, bytes_append, hu, deref_val, c2, flat_eq_put Fin.val_injective Fin.is_lt (fun k l => ⟨⟨k, l⟩, rfl⟩) lg g fun q => by simp [g']]
    rfl
end VrfRefine.AsconVrf
