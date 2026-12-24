import GenericNodeText.NodeFold
/-! The text of a node gives its frame, its children up to their claims, and the fold. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace GenericNodeText
open TowerField List RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.WholeMessageStep RecursiveGate
open CompiledCircuits hiding ev ev_add Rg
open Leaf (D Dg d4)
open CompiledCircuits.FrameRows (xr v4)
open TowerProofs (Log)
open TowerProofs.ChildLayoutSteps (Cell)
attribute [local irreducible] Wp
variable (ρ : Env) (C : NodeText.Cu → Prop) (R : Rg) (i : ℕ) (N : Nd)
/-- all ids of the slot have its shape and accumulator, and its verifier is a text for that shape -/
def Slot.Ok (s : Slot) : Prop := s.dm.n ≤ 256 ∧ ∀ j ∈ s.ids, j < 2 ^ R.ib i ∧ s.dm = dim R j ∧ s.wide = (R.sh j).isRight ∧ s.nb = (R.s j).nb ∧ (s.reg = R.rg j ∧ (R.rg j → RegionReader.s (R.s j).rx = RegionReader.s R.rd) ∧ (R.nq j → RegionReader.n2 R.rd ≤ R.np j)) ∧ ∀ o rk, VerX ρ R (fun _ => C) o (R.sh j) (s.vf o rk)
def Nd.Ok : Prop := (N.dm = dim R i ∧ N.zk = (R.s i).zk ∧ (N.dm.n ≤ 256 ∧ 3 * N.dm.pt ≤ 256) ∧ 6 ≤ R.nb i ∧ R.ib i ≤ 8) ∧ N.kids.map (·.ids) = R.kids i ∧ N.lo < 2 ^ 64 ∧ N.hi < 2 ^ 64 ∧ ∀ s ∈ N.kids, s.Ok ρ C R i
/-- m hashes to d under the header key -/
def Hk (m : List K) (d : TowerProofs.Rows.D) : Prop := ∃ e, WB ρ.c C e ∧ dg e = d ∧ ms e.1 = m ∧ e.1.1 = RecursiveGate.cD N.ka
def KidOk (s : Slot) (x : Kd) : Prop := let n := x.nm ρ (WB ρ.c C) R; let r := (n.m.getD 1 0).toNat
  (n.m.length = s.dm.n ∧ Hk ρ C N n.m n.d ∧ n.id ∈ s.ids ∧ (r ≤ (ρ.v 1).toNat ∧ (s.lax = false → r < (ρ.v 1).toNat)) ∧ (n.v1.length = 3 + 4 * (R.rg n.id).toNat ∧ n.v2.length = 3 + 3 * (R.rg n.id).toNat) ∧ w4 n.m 2 = D4 ρ (v4 2)) ∧ (R.key = D4 ρ (v4 2) → x.y.Ok ρ R (WB ρ.c C) n ∧ Fk ρ (WB ρ.c C) R i x)
/-- the trapdoor call on the key at 308 is in C and gives tau -/
def Hit : Prop := let u : NodeText.Cu := (0, NodeText.lfK 33 27, d4 ρ.v 308, N.kt, ⟨255, 0, 0, 0⟩); N.tp ∧ C u ∧ ρ.c u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2 = (N.t0, N.t1)
/-- id, band, header, root or trapdoor call, children, fold; h = own digest -/
def NodeOk (h : D Tm) (ks : List Kd) : Prop := let m := vk ρ (hdr N.dm 0)
  ρ.v 0 = .ofNat 64 N.id ∧ (N.lo ≤ (ρ.v 1).toNat ∧ (ρ.v 1).toNat ≤ N.hi) ∧ Hk ρ C N m (D4 ρ h) ∧ (d4 ρ.v 6 = d4 ρ.v 300 ∨ Hit ρ C N) ∧
  Forall₂ (KidOk ρ C R i N) N.kids ks ∧ (R.key = D4 ρ (v4 2) → ks ≠ [] → R.Fold (WB ρ.c C) i (ks.map (Kd.nm ρ (WB ρ.c C) R)) m)
variable {ρ C R i N} {kh : D Tm → List Tm → M (D Tm)} {H : Tm → WideChildren.Hl}
theorem hdr_v {d : Dm} {j} (o) (h : j < 10) : (vk ρ (hdr d o)).getD j 0 = ρ.v (o + j) := by rw [vk, hdr, map_R, get_R, if_pos (by unfold Dm.n; split <;> omega)]; rfl
theorem wp_all {α ι} {p : M α} {B'} {P : ι → Prop} {Φ : ι → α → Prop} (h : ∀ j, P j → Wp ρ B' p (Φ j)) : Wp ρ B' p fun a => ∀ j, P j → Φ j a := by unfold Wp at *; exact fun s z j m => h j m s z
theorem wp_tp (c : N.tp) : Wp ρ (fun _ => C) (tp N) fun _ => d4 ρ.v 6 = d4 ρ.v 300 ∨ Hit ρ C N := by
  unfold tp
  wp wp_any _ with -, -
  wp wp_outv .. with u, ⟨v, b, hu⟩
  refine (wp_zeros _).mono fun _ q => ?_
  obtain ⟨q1, q2⟩ := forall_mem_append.1 q
  by_cases t : ρ.v 304 = 1
  · have t : (ap (.bit 304) []).v ρ = 1 := by simp [v_ap, sem, t]
    have : ∀ (u : List Tm) (l : List K), (vk ρ u).length = l.length → (∀ x ∈ zipWith (fun p q => ap .gate [xr p (cs q), ap (.bit 304) []]) u l, x.v ρ = 0) → vk ρ u = l := fun u => by
      induction u with
      | nil => exact fun l a _ => (length_eq_zero_iff.1 a.symm).symm
      | cons p u ih => rintro (_ | ⟨c, l⟩) a w; cases a; exact congrArg₂ cons ((FrameRows.xr_v _ _).1 (FrameRows.gate_v _ _ (w _ (.head _)) t)) (ih l (Nat.succ.inj a) fun x m => w x (.tail _ m))
    have := hu.symm.trans (this u _ (by rw [hu]; rfl) q2)
    have e := fun j => congrArg (·.getD j 0) this
    exact .inr ⟨c, b, Prod.ext (D.ext (e 0) (e 1) (e 2) (e 3)) (D.ext (e 4) (e 5) (e 6) (e 7))⟩
  · have t : (ap .not [ap (.bit 304) []]).v ρ = 1 := by simpa [v_ap, sem] using t
    simp only [v4, D.l, zipWith_cons_cons, forall_mem_cons] at q1
    have f := fun {x y} h => (FrameRows.xr_v (ρ := ρ) x y).1 (FrameRows.gate_v _ _ h t)
    exact .inl (D.ext (f q1.1) (f q1.2.1) (f q1.2.2.1) (f q1.2.2.2.1))
variable (hk : Kh ρ (fun _ => C) (WB ρ.c C) kh)
include hk
theorem wp_hdr {d : Dm} (l : d.n ≤ 256) (o) : Wp ρ (fun _ => C) (kh (mapD cs N.ka) (hdr d o)) fun h => Hk ρ C N (vk ρ (hdr d o)) (D4 ρ h) := hk _ (hdr d o) (by rw [show (hdr d o).length = d.n from len_R ..]; exact ⟨by unfold Dm.n; split <;> omega, l⟩)
theorem wp_kid (d : N.dm = dim R i) (ib : R.ib i ≤ 8) {s j} (h : s.Ok ρ C R i) : Wp ρ (fun _ => C) (kid kh N (s, j)) (KidOk ρ C R i N s) := by
  unfold kid; dsimp only; generalize 1000 * j + 1000 = o
  wp wp_any _ with -, -
  wp wp_zeros _ with -, z
  wp Wp.ite (Φ := fun _ => (ρ.v (o + 1)).toNat ≤ (ρ.v 1).toNat ∧ (s.lax = false → (ρ.v (o + 1)).toNat < (ρ.v 1).toNat)) (fun c => (wp_ge ..).mono fun _ e => ⟨e, fun n => absurd (c.symm.trans n) nofun⟩)
    fun _ => (wp_lt ..).mono fun _ e => ⟨e.le, fun _ => e⟩ with -, ls
  wp wp_any _ with -, -
  wp wp_hdr hk h.1 _ with g, hg
  wp wp_eqs rfl with -, ek'
  wp wp_all fun a m => (h.2 a m).2.2.2.2.2 j _ _ _ with y, hy
  wp Wp.ite (Φ := fun f : List Tm => f.length = 4 * s.reg.toNat) (fun c => Wp.bind (Ψ := fun f => f.length = 4) ((wp_any _).bind fun _ _ => .pure rfl) fun _ e => (wp_any _).bind fun _ _ => .pure (by rw [e, c]; rfl)) fun c => .pure (by rw [Bool.eq_false_iff.2 c]; rfl) with f, hf
  wp wp_any _ with -, -
  obtain ⟨a, i1, i2, i3⟩ := (pick1 _ _ _ _ z).2 rfl rfl
  rw [length_map] at i1 i3
  have m : s.ids.getD a 0 ∈ s.ids := by rw [getD_eq_getElem _ _ i1]; exact getElem_mem _
  obtain ⟨b, e1, e2, e3, ⟨e4, e5, e6⟩, -⟩ := h.2 _ m; have lv : y.vr.length = s.reg.toNat := e4 ▸ (hy _ m).1; have b8 : 2 ^ R.ib i ≤ 2 ^ 8 := Nat.pow_le_pow_right two_pos ib
  have i2 : ρ.v o = .ofNat 64 (s.ids.getD a 0) := i2.trans (by simp [getD, i1])
  have h0 := hdr_v (ρ := ρ) (d := s.dm) (j := 0) o (by omega); have h1 := hdr_v (ρ := ρ) (d := s.dm) (j := 1) o (by omega)
  have i4 : ((vk ρ (hdr s.dm o)).getD 0 0).toNat = s.ids.getD a 0 := by rw [h0, Nat.add_zero, i2, BitVec.toNat_ofNat]; omega
  refine .pure ⟨⟨(length_map _).trans (len_R ..), hg, by rw [← i4] at m; exact m, by rw [← h1] at ls; exact ls, by
    simp only [Kd.nm, Nm.id, i4, ← e4]; exact ⟨by simp [vk, E.l, hf]; omega, by simp [vk, E.l, length_flatMap, map_const', lv]; omega⟩, ?_⟩, fun ky => ?_⟩
  · show TowerProofs.Rows.D.mk (getD (vk ρ (hdr s.dm o)) ..) (getD (vk ρ (hdr s.dm o)) ..) (getD (vk ρ (hdr s.dm o)) ..) (getD (vk ρ (hdr s.dm o)) ..) = _
    rw [hdr_v o (by omega), hdr_v o (by omega), hdr_v o (by omega), hdr_v o (by omega)]; exact congrArg NodeText.cD (d4_eq ek')
  have o1 := Classical.epsilon_spec ((hy _ m).2 (vk ρ (hdr s.dm o)) (D4 ρ g) (vk ρ f) (ky ▸ rfl) (by rw [Nm.x, h0, h1]; rfl) (congrArg R.sh i4))
  generalize hn : Kd.nm _ _ _ _ = n
  have o1 : y.Ok ρ R (WB ρ.c C) n := hn ▸ o1
  have nm : n.m = vk ρ (hdr s.dm o) := hn ▸ rfl
  have ni : s.ids.getD a 0 = n.id := by rw [Nm.id, nm, i4]
  have w0 := W_c0 (G := R) (i := i) nm; have w1 := W_c1 (i := i) o1
  have v1 : ev ρ y.v1 = dE n.v1 0 := hn ▸ rfl; have v2 : ev ρ y.v2 = dE n.v2 0 := hn ▸ rfl; have v3 : ∀ j < 2, fn ρ y.vr j = dE n.v2 (j + 1) := fun j _ => hn ▸ (dE_all _ j).symm
  rw [ni] at b e1 e2 e3 e4 e5 e6; rw [← e2, ← e3] at w1
  have w2 := W_c2 (i := i) (ids := NodeText.R N.dm.i fun b => k (mix s.ids o (· / 2 ^ b % 2))) o1 fun u => by
    rw [← eqT_bits _ _ _ b, vs, map_R, d]; congr 1; refine R_cg fun c _ => ?_
    rw [ev_k, mix, ek_lin, Finset.sum_eq_single a (fun t q w => by rw [FrameRows.v_var, i3 t (Finset.mem_range.1 q), if_neg w]; exact (congrArg _ TowerProofs.HiddenFolds.ek_0).trans (mul_zero _)) (fun q => absurd (Finset.mem_range.2 i1) q), FrameRows.v_var, i3 a i1, if_pos rfl, ni]
    obtain q | q := Nat.mod_two_eq_zero_or_one (n.id / 2 ^ c) <;> simp only [q] <;> simp [TowerProofs.HiddenFolds.ek_0, TowerProofs.HiddenFolds.ek_1]
  unfold Fk; rw [hn]
  rw [e1] at nm w0
  refine ⟨o1, o1.1.2.2, ?_, ?_, forall_mem_append.2 ⟨by split; exacts [nofun, forall_mem_singleton.2 nofun], forall_mem_cons.2 ⟨w1.2.2, forall_mem_singleton.2 nofun⟩⟩⟩
  · simp only [Rg.c1, map_append, apply_ite (map _), map_cons, map_nil, e1, w0.1, w0.2, w1.1, w1.2.1, w2, ← v1, ← v2]; rfl
  rw [Rg.c2, e1, e4, d]; refine rel_append ?_ ?_ <;> split; exacts [.cons (W_r0 nm (e6 ‹_›)) .nil, .nil, W_r1 o1 ‹_› (e5 ‹_›) v3, .nil]
theorem wp_node (hH : ∀ t, Fl ρ (fun _ => C) (WB ρ.c C) R i (H t)) (h : N.Ok ρ C R i) : Wp ρ (fun _ => C) (node kh H N) fun x => NodeOk ρ C R i N x.1 x.2 := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, -, h6, h7, h8⟩ := h
  unfold node
  wp wp_any _ with -, -
  wp wp_zeros _ with -, z
  wp wp_ge .. with -, g1
  wp wp_ge .. with -, g2
  simp only [FrameRows.v_var, v_c64, BitVec.toNat_ofNat] at g1 g2
  wp wp_mp (Q := fun s x => KidOk ρ C R i N s.1 x) _ (fun s m => wp_kid hk h1 h5 (h8 _ (fst_mem_of_mem_zipIdx m))) with ks, e
  replace e : Forall₂ (KidOk ρ C R i N) N.kids ks := by have := forall₂_map_left_iff.2 e; rwa [zipIdx_map_fst] at this
  wp Wp.ite (Φ := fun _ => ∀ u : Unit, R.key = D4 ρ (v4 2) ∧ ks ≠ [] → R.Fold (WB ρ.c C) i (ks.map (Kd.nm ρ (WB ρ.c C) R)) (vk ρ (hdr N.dm 0))) (fun c => (wp_any _).mono fun _ _ _ n => absurd (by rw [isEmpty_iff.1 c] at e; cases e; rfl) n.2)
    fun _ => wp_all fun _ n => wp_fold hk hH h1 h2 ⟨h3.2, h4⟩ n.2 n.1 fun x m => let ⟨j, q⟩ := getElem?_of_mem m; let ⟨_, _, b⟩ := f2get e.flip j x q; (b.2 n.1).2 with -, fd
  wp wp_hdr hk h3.1 0 with d, hd
  wp Wp.ite wp_tp fun _ => (wp_eqs (a := (v4 6).l) (b := (v4 300).l) rfl).mono fun _ q => Or.inl (d4_eq q) with -, t
  exact .pure ⟨(FrameRows.xr_v _ _).1 (z _ (.head _)), ⟨by omega, by omega⟩, hd, t, e, fun a b => fd () ⟨a, b⟩⟩
#print axioms wp_node
end GenericNodeText
