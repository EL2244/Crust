import LinkProofs.Linked
import LinkTest.PortTest
/-! Ports of the node rows. -/
namespace PrimeDesign.CircuitLink.Entry
variable {X : Ctx} {y : Tab} {z : Cf} {f : File} {E : Env}
theorem ctx_ok (s : Sat z y f) : (ctx z f (facts f)).Ok y := by
  have : SbOk y (.replicate (256 * f.nb) none) := fun i g h => by rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at h; split at h <;> cases h
  refine under_ok ⟨s.1, ev_N this, fun r hr => ?_, s.2.2, this⟩ (by simp)
  obtain ⟨q, h1, h2⟩ := List.mem_flatMap.mp ((List.mem_append.mp (List.mem_toArray.mp hr)).elim (fun h => (List.mem_filter.mp h).1) fun h => (List.mem_filter.mp h).1)
  exact ks_ok (s.2.1 q h1) r h2
def vl (y : Tab) (c : Nat → Nat) (n : Nat) : List K := (List.range n).map fun j => y (c j)
theorem wf_val (c n j) : ev y (wf c n j) = (vl y c n).getD j 0 := by
  rw [wf, vl, List.getD_eq_getElem?_getD, List.getElem?_map]; split <;> rename_i h
  · rw [List.getElem?_range h, ev_col]; rfl
  · rw [List.getElem?_eq_none (by simpa using h)]; rfl
theorem wv_val (c n j) : (wv c n j).val y = wd (vl y c n) j := by simp only [wv, Dv.val, wf_val, wd, wAt]
attribute [local irreducible] Dv.val ev wd wv wf vl wAt
variable (o : X.Ok y) (hn : X.nb = f.nb)
include o
theorem oneHot_ok {c} {S : List K} : ∀ {l run mix}, oneHot X c l run mix = true → (∀ x ∈ l, x.1 ∈ S) → (ev y run = 0 ∧ ev y mix = 0 ∨ ∃ i ∈ S, ev y mix = kmul i (ev y run)) → ev y c ∈ S
  | [], _, _, h, _, k => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    have h1 := (e_ok o h1).trans (ev_k o 1)
    rcases k with k | ⟨i, m, k⟩
    · cases h1.symm.trans k.1
    · rwa [e_ok o h2, k, h1, kmul_one]
  | x :: l, run, mix, h, m, k => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    refine oneHot_ok h2 (fun u v => m u (List.mem_cons_of_mem _ v)) (.inr ?_)
    have g : ev y run = 0 → ev y mix = 0 → ∃ i ∈ S, ev y (add mix (scl x.1 x.2)) = kmul i (ev y (add run x.2)) := fun a b =>
      ⟨_, m x List.mem_cons_self, by rw [ev_add, ev_add, ev_scl, a, b, zx, zx]⟩
    rcases k with k | ⟨i, u, k⟩
    · exact g k.1 k.2
    · rcases kmul_eq_zero (((xz _).symm.trans (has_ok o h1)).trans ev_nil) with e | e
      · exact g e (by rw [k, e, kmul_zero])
      · exact ⟨i, u, by rw [ev_add, ev_add, ev_scl, e, kmul_zero, xz, xz, k]⟩
include hn
theorem blk_ok {q s a b t g} (h : blk X q s a b t g = true) : (Node.mk f y).Makes q (s.val y, a.val y, b.val y, t, g) ∧
    (dAt (256 * q + 184)).val y = X.z.on (s.val y, a.val y, b.val y, t, g) := by
  simp only [blk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2, h3, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  have h8 := (ev_col _).symm.trans ((e_ok o h8).trans (ev_k o _))
  have h9 := (ev_col _).symm.trans ((e_ok o h9).trans (ev_k o _))
  rw [← h9] at h3 h4
  rw [ed_ok o h5, ed_ok o h6, ed_ok o h7, val_dAt, val_dAt, val_dAt, val_dAt, ← h8, ← h4]
  exact ⟨⟨hn ▸ h1, h3, rfl⟩, (o.blk q h1 h2).1.1 h3⟩
theorem spanG_ok {q c} : ∀ {r s}, (spanG X q c s r).1 = true → (∀ u ∈ (span X.z (vl y c 172) (s.val y) r).1, ∃ k, (Node.mk f y).Makes k u) ∧
    (spanG X q c s r).2.val y = (span X.z (vl y c 172) (s.val y) r).2
  | [], _, _ => ⟨nofun, rfl⟩
  | i :: r, s, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    have a := blk_ok o hn h1
    have b := spanG_ok h2
    rw [wv_val, wv_val] at a; rw [a.2] at b
    exact ⟨List.forall_mem_cons.mpr ⟨⟨_, a.1⟩, b.1⟩, b.2⟩
/-- The table makes a header with digest d. -/
def Got (z : Cf) (n : Node) (d : W) (id : K) (key root : W) : Prop :=
  ∃ l, l.length = 172 ∧ (∀ u ∈ (hdr z l).1, ∃ q, n.Makes q u) ∧ (hdr z l).2 = d ∧ l.getD 0 0 = id ∧ wd l 2 = key ∧ wd l 6 = root
theorem hdrG_ok {q d id key root} (h : hdrG X q d id key root = true) : Got X.z ⟨f, y⟩ (d.val y) (ev y id) (key.val y) (root.val y) := by
  simp only [hdrG, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have a := spanG_ok o hn h1
  have b := spanG_ok o hn h2
  have c := blk_ok o hn h3
  rw [a.2, b.2] at c; rw [val_cw o] at a b c; rw [val_cw o] at c
  refine ⟨vl y (cols q) 172, by simp [vl], ?_, ?_, by rw [← wf_val, e_ok o h5], by rw [← wv_val, ed_ok o h6], by rw [← wv_val, ed_ok o h7]⟩
  · simp only [hdr, List.cons_append, List.forall_mem_cons, List.forall_mem_append]; exact ⟨⟨_, c.1⟩, a.1, b.1⟩
  · simp only [hdr]; rw [ed_ok o h4, c.2]
omit o hn
theorem root_val (i) : (f.root i).val y = (Node.mk f y).at f.kid i := by simp only [File.root, Dv.val, ev_col, Node.at]
theorem port_ok {n : Entry} (s : Sat z n.y n.f) (h : port z n.f n.id n.ps = true) : n.f.kid.length / 4 - 1 = n.ps.length ∧ Got z n.toNode (wd n.pub 1) n.id n.key n.root ∧
    ∀ i p, n.ps[i]? = some p → n.Hands z p ∧ Got z n.toNode (wd (n.hand p) 1) ((n.hand p).getD 5 0) n.key (n.at n.f.kid i) := by
  obtain ⟨⟨f, y⟩, id, ps⟩ := n
  have o := ctx_ok s
  have hn : (ctx z f (facts f)).nb = f.nb := rfl
  have hz : (ctx z f (facts f)).z = z := rfl
  simp only [port, Bool.and_eq_true, decide_eq_true_eq] at h o
  generalize ctx z f (facts f) = X at h o hn hz
  subst hz
  have e : ∀ p, Entry.hand ⟨⟨f, y⟩, id, ps⟩ p = vl y (handC p) 8 := fun p => by simp only [Entry.hand, vl, handC]
  have k : Entry.key ⟨⟨f, y⟩, id, ps⟩ = (f.root ps.length).val y := (root_val _).symm
  refine ⟨h.1.1, ?_, fun i p hp => ?_⟩
  · have := hdrG_ok o hn h.1.2
    rw [wv_val, ev_k o, pub_val, vl] at this; rw [k]; exact this
  · have := List.all_eq_true.mp h.2 (p, i) (List.mem_zipIdx_iff_getElem?.mpr hp)
    simp only [slot, Bool.and_eq_true] at this
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, _⟩ := this
    have a := blk_ok o hn h1
    have b := blk_ok o hn h2
    have c := oneHot_ok o (S := p.ids) h3 (fun x m => by obtain ⟨_, m', rfl⟩ := List.mem_map.mp m; exact m') (.inl ⟨ev_nil, ev_nil⟩)
    have d := hdrG_ok o hn h4
    rw [a.2, val_d0] at b; rw [val_cw o, wv_val] at a b; rw [wv_val] at b d; rw [wf_val] at c d; rw [root_val i] at d
    simp only [Entry.Hands, e, k]
    exact ⟨⟨a.1, b.1, c⟩, d⟩
theorem chained_mem {ts ld pt} : ∀ {ns : List Entry}, Chained z ts ld pt E ns → ∀ n ∈ ns, n.Holds z ts ld E ∧ pt z n.f n.id n.ps = true
  | [], _ => nofun
  | _ :: _, h => List.forall_mem_cons.mpr ⟨⟨h.1, h.2.1⟩, chained_mem h.2.2.2⟩
theorem ported {ld} : Ported BlockMatrix.test ld port := fun z E ns hs hc => Classical.or_iff_not_imp_left.mpr fun nc => by
  have pk := fun n hn => port_ok (chained_mem hc n hn).1.sat (chained_mem hc n hn).2
  have own : ∀ m ∈ ns, ∀ l, Seen z ns hs l → (hdr z l).2 = wd m.pub 1 → l.getD 0 0 = m.id ∧ wd l 2 = m.key ∧ wd l 6 = m.root := fun m hm l a b => by
    obtain ⟨l', c, d, e, g⟩ := (pk m hm).2.1
    rwa [Classical.not_not.mp fun ne => nc ⟨l, l', a, ⟨c, .inr ⟨m, hm, d⟩⟩, ne, b.trans e.symm⟩]
  have kid : ∀ m ∈ ns, ∀ n ∈ ns, ∀ i p, n.ps[i]? = some p → n.hand p = m.pub → m.key = n.key ∧ m.id ∈ p.ids ∧ m.root = n.at n.f.kid i := fun m hm n hn i p hp e => by
    obtain ⟨a, l, c, d, g, h1, h2, h3⟩ := (pk n hn).2.2 i p hp
    obtain ⟨k1, k2, k3⟩ := own m hm l ⟨c, .inr ⟨n, hn, d⟩⟩ (e ▸ g)
    exact ⟨k2.symm.trans h2, k1.symm.trans h1 ▸ a.2.2, k3.symm.trans h3⟩
  refine ⟨?_, fun m hm => ⟨own m hm, fun n hn p hp e => let ⟨i, hi⟩ := List.getElem?_of_mem hp; (kid m hm n hn i p hi e).imp_right And.left⟩⟩
  suffices ∀ ms, ms ⊆ ns → Chained z BlockMatrix.test ld port E ms → Tabled z BlockMatrix.test ld E (ms.map (·.toNode)) from this ns (fun _ h => h) hc
  intro ms
  induction ms with
  | nil => exact fun _ _ => trivial
  | cons n ms ih =>
    intro sub ⟨t1, _, t3, t4⟩
    have hn := sub List.mem_cons_self
    refine ⟨t1, fun k hk => .inr ?_, ih (fun _ h => sub (List.mem_cons_of_mem _ h)) t4⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
    have hi := List.getElem?_eq_getElem ((pk n hn).1 ▸ List.mem_range.mp hi)
    obtain ⟨m, hm, e⟩ := List.mem_map.mp (t3 _ (List.mem_of_getElem? hi) ((pk n hn).2.2 i _ hi).1)
    exact List.mem_map.mpr ⟨_, List.mem_map_of_mem hm, (kid m (sub (List.mem_cons_of_mem _ hm)) n hn i _ hi e.symm).2.2⟩
end PrimeDesign.CircuitLink.Entry
#print axioms PrimeDesign.CircuitLink.Entry.ported
