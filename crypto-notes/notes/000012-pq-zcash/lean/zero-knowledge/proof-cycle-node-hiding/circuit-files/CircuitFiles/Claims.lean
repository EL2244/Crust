import CircuitFiles.Sources
import CircuitFiles.Follows
import RecursiveGate.ChildClaims
/-! The circuit's weights are those of the children's claims, and Check makes these claims true. -/
set_option linter.deprecated false
namespace StepInputs
open TowerField CompiledCircuits RecursiveGate GenericNodeText RowChecker Finset
open RecursiveVerifier.NodeText hiding hdr Kd Nd V4 Op ev cD
open RecursiveVerifier (dE Mx)
open RecursiveVerifier.ProductDecider (Mt kr Gm Mt_blk Mt_id hG)
open CompiledCircuits.FrameRows (v)
open TowerProofs (mle ip eqT)
open NodeHiding NodeHiding.Files
local notation "evE" => RecursiveVerifier.NodeText.ev
/-- the converse of Rg.claims -/
theorem claims_true {R : RecursiveGate.Rg} (o : R.Ok) {i p} {y : Nm} (a : i ∈ R.ids) (b : p ∈ R.kids i) (c : y.id ∈ p) (d : R.Dec y.id y.m) (e : R.Tru y) :
    let f := fun j => ip (R.np i) (R.wt i y j) (Mx (R.nb i + 2) (R.nb i) (Mt R.k R.C)); dE (y.m.drop 10) (R.np y.id) = f 0 ∧ dE y.v1 0 = f 1 ∧ dE y.v2 0 = f 2 := by
  obtain ⟨⟨-, -, n, -⟩, -, -, -, k⟩ := o.2.2 i a; obtain ⟨k, k1, k2, k3, k4⟩ := k p b _ c; obtain ⟨⟨z, -⟩, s, t, -⟩ := o.2.2 _ k
  obtain ⟨l1, l2, l3, l4⟩ := pt_len y.G s; change _ = (R.s y.id).nb + 8 at l1 l3
  refine ⟨d.trans (Eq.symm ((RecursiveVerifier.sub_ip (by simp only [len_Rn, true_and]; omega)).trans ?_)), e.1.trans (Eq.symm ?_),
    e.2.trans (Eq.symm ((RecursiveVerifier.w2G_ip (by simpa using k1) _ (by simp; omega) (by omega)).trans ?_))⟩
  · rw [Rg.np, Rn_add (_ + 8), Rn_add (_ + R.nb _) 8, Rn_add (R.nb _ + 2)]; simp only [len_Rn, List.append_assoc, zero_add]
  · unfold Rg.wt Rg.np; simp only [one_ne_zero, if_true, if_false]; split
    · next e => erw [(l4 e).2]; exact RecursiveVerifier.w1W_ip (by omega) (fun q u r v => by
        obtain ⟨w, e⟩ := Sum.isRight_iff.1 e; rw [RecursiveVerifier.Mt_wide o.2.1 u v _ w (fun _ _ _ => []) []]; simp only [Rg.kl, e, Sum.elim_inr]) _ (l4 e).1 l2 _
    · next e => exact RecursiveVerifier.Fr.w1_ip (N := R.fr y.id) (by omega) (fun q u => by
        obtain ⟨w, e⟩ := Sum.isLeft_iff.1 (Sum.not_isRight.1 e); rw [Mt_blk w q u]; simp only [Rg.kl, e, Sum.elim_inl]) _ _ l2 _
  · exact congrArg _ (funext fun _ => sum_congr rfl fun q m => by rw [Mt_id z (mem_range.1 m), (hG t).1])
variable {ρ ρ' : Env}
theorem ok_unflat {y : Vo} {l R B n} (h : vk ρ' l = vk ρ (results y)) (o : y.Ok ρ R B n) : let z := unflat (sizes y) l
    z.Ok ρ' R B n ∧ evE ρ' z.v1 = evE ρ y.v1 ∧ evE ρ' z.v2 = evE ρ y.v2 := by
  have k : ∀ A B C : List E, results y = y.st.l ++ (A ++ (B ++ C)).flatMap E.l → ∀ j, j = 4 + 3 * A.length → vs ρ' (els (l.drop j) B.length) = vs ρ B := fun A B C e j q => by
    have : (A.flatMap E.l).length = 3 * A.length := by simp [List.length_flatMap, E.l, List.map_const', Nat.mul_comm]
    rw [els, vs, map_R, vs_eq B]
    refine R_cg fun i u => ?_
    rw [ev_el, vk, List.map_drop, ← vk, h, e, vk, ← List.map_drop, List.flatMap_append, ← List.append_assoc, List.drop_left' (by rw [List.length_append, this, q]; rfl), List.flatMap_append]
    exact dE_flat _ _ i u
  have e : ∀ j, evE ρ' (el l j) = evE ρ (el (results y) j) := fun j => by simp only [RecursiveVerifier.NodeText.ev, el, v_gk, h]
  have s : vk ρ' (q4 l 0).l = vk ρ y.st.l := by simp only [vk, q4, Leaf.D.l, List.map, v_gk]; rw [← vk, h]; rfl
  let a := [y.v1, y.v2, y.al, y.a2, y.s6]
  refine ⟨?_, e 4, e 7⟩
  simp only [Vo.Ok, unflat, sizes, List.map, List.getD_cons_zero, List.getD_cons_succ, s, e]
  rw [k a y.gp _ (by simp only [results, List.append_assoc]; rfl) (19 + _) rfl, k (a ++ y.gp) y.xz _ (by simp only [results, List.append_assoc]; rfl) _ (by simp [a]; omega),
    k (a ++ y.gp ++ y.xz) y.rl _ (by simp only [results, List.append_assoc]; rfl) _ (by simp [a]; omega),
    k (a ++ y.gp ++ y.xz ++ y.rl) y.rw _ (by simp only [results, List.append_assoc]; rfl) _ (by simp [a]; omega),
    k (a ++ y.gp ++ y.xz ++ y.rl ++ y.rw) y.s _ (by simp only [results, List.append_assoc]; rfl) _ (by simp [a]; omega),
    k (a ++ y.gp ++ y.xz ++ y.rl ++ y.rw ++ y.s) y.cf [] (by simp only [results, List.append_assoc, List.append_nil]; rfl) _ (by simp [a]; omega)]
  exact o
theorem limb_ev (u : ℕ → K) (l : Lc) : iF ⟨CompiledCircuits.ev u (limb l 0), CompiledCircuits.ev u (limb l 1), CompiledCircuits.ev u (limb l 2)⟩ = Files.ev (iK ∘ u) l := by
  rw [ev_words]; congr 1
  induction l with
  | nil => rfl
  | cons e l ih => rw [lcv, ← ih]; simp [limb, CompiledCircuits.ev_cons, fadd, fmul, RowChecker.kT]

variable {g : Gt} {i : ℕ} {app : App} {a : Advice} {x : Input} (t : g.ok = true) (m : i ∈ g.R.ids) (c : x.Valid g i app) (n8 : (g.kids i).length < 8)
include t m c n8
/-- each claim has weights F and a true value, whatever else the variables hold -/
theorem claims_ok (sz : ∀ p ∈ g.kids i, p.length < 500 ∧ (dim g.R (p.headD 0)).n < 500) (ln : ∀ j o, x.kids[j]? = some o → sizes (verifier g o.id).y.1.1 = a.len j) :
    ∀ y ∈ claims g i a, ∃ F, ∀ ρ : Env, (∀ u ∈ shownV g i, ρ.v u = frameV g i x u) →
      (∀ j o, x.kids[j]? = some o → vk ρ ((resultV a j).map v) = vk (o.env g) (results (verifier g o.id).y.1.1)) →
      y.W ρ (dim g.R i) = F ∧ evE ρ y.v = ip (g.R.np i) F (Mx (g.R.nb i + 2) (g.R.nb i) (Mt g.k g.R.C)) ∧
      ∀ z ∈ y.sk, evE ρ z.2 = ∏ j ∈ range 64, (evE ρ z.1 + TowerProofs.HiddenFolds.ptE j) ∧ evE ρ z.2 ≠ 0 := by
  refine List.forall_mem_flatMap.mpr fun ⟨p, j⟩ q => ?_
  have e := List.mem_zipIdx_iff_getElem?.mp q; have u := List.mem_of_getElem? e
  obtain ⟨o, f, w, k⟩ := kid_at c e
  obtain ⟨s1, s2, s3, -, s5, s6, s7⟩ := slot_facts t m u w
  obtain ⟨-, -, id, dc, tr, ok⟩ := k.facts t s1
  have j8 : j < 8 := (List.getElem?_eq_some_iff.mp e).1.trans n8
  obtain ⟨c0', c1', c2'⟩ := claims_true (okR_ok (Gt.sp t).1) m u (id ▸ w) (id ▸ dc) tr
  simp only [List.forall_mem_cons, s5, s6, s7, ← ln j o f]
  have hm : (o.name g).m = o.header g := rfl
  have h1 : (o.name g).v1 = vk (o.env g) (verifier g o.id).y.1.1.v1.l := rfl
  have h2 : (o.name g).v2 = vk (o.env g) (verifier g o.id).y.1.1.v2.l := rfl
  generalize o.name g = n at *
  refine ⟨⟨g.R.wt i n 0, fun ρ hv hr => ?_⟩, ⟨g.R.wt i n 1, fun ρ hv hr => ?_⟩, ⟨g.R.wt i n 2, fun ρ hv hr => ?_⟩, nofun⟩
  · have w0 := W_c0 (G := g.R) (i := i) (n := n) (ρ := ρ) (h := head g (p, j)) (by
      rw [hm, ← (head_val t m c n8 sz e f).1, vk, vk, head, hdr, map_R, map_R]
      exact R_cg fun n l => (hv _ (List.mem_flatMap.mpr ⟨_, q, List.mem_append_left _ (List.mem_map.mpr ⟨n, List.mem_range.mpr l, rfl⟩)⟩)).symm)
    rw [← id]; exact ⟨w0.1, w0.2.trans c0', nofun⟩
  · obtain ⟨ok, v1, -⟩ := ok_unflat (hr j o f) ok
    have w1 := W_c1 (i := i) ok
    rw [id] at w1; exact ⟨w1.1, by rw [w1.2.1, v1]; exact (h1 ▸ c1' :), w1.2.2⟩
  obtain ⟨ok, -, v2⟩ := ok_unflat (hr j o f) ok
  refine ⟨W_c2 ok fun y => ?_, v2.trans (h2 ▸ c2' :), nofun⟩
  have pk : ∀ n < p.length, ρ.v (1000 * j + 1000 + 500 + n) = bitK (p.idxOf o.id = n) := fun n l => by
    rw [show 1000 * j + 1000 + 500 + n = 1000 * j + 1500 + n by omega, hv _ (List.mem_flatMap.mpr ⟨_, q, List.mem_append_right _ (List.mem_map.mpr ⟨n, List.mem_range.mpr l, rfl⟩)⟩),
      (frame_kid j8 f (l.trans (sz p u).1)).2, List.getD_eq_getElem?_getD, e]; rfl
  have i1 := List.idxOf_lt_length_of_mem w
  rw [id, ← eqT_bits _ _ _ s2, vs, map_R]; congr 1; refine R_cg fun c _ => ?_
  rw [ev_k, mix, ek_lin, Finset.sum_eq_single (p.idxOf o.id) (fun t q w => by
    rw [FrameRows.v_var, pk t (mem_range.1 q), decide_eq_false w.symm]; exact (congrArg _ TowerProofs.HiddenFolds.ek_0).trans (mul_zero _)) (fun q => absurd (mem_range.2 i1) q),
    FrameRows.v_var, pk _ i1, List.getD_eq_getElem _ _ i1, List.getElem_idxOf]
  obtain q | q := Nat.mod_two_eq_zero_or_one (o.id / 2 ^ c) <;> simp only [q] <;> simp [TowerProofs.HiddenFolds.ek_0, TowerProofs.HiddenFolds.ek_1, bitK]
omit m c n8 t
theorem weight_text {B} (g8 : 8 ≤ (dim g.R i).g) (sk : ∀ y ∈ claims g i a, ∀ z ∈ y.sk, evE ρ z.2 = ∏ j ∈ range 64, (evE ρ z.1 + TowerProofs.HiddenFolds.ptE j) ∧ evE ρ z.2 ≠ 0) :
    Wp ρ B (weightText g i a) fun _ => ∀ n y, (claims g i a)[n]? = some y →
      iF ⟨ρ.v (400 + 3 * n), ρ.v (400 + (3 * n + 1)), ρ.v (400 + (3 * n + 2))⟩ = mle (R (dim g.R i).pt fun e => iF ⟨ρ.v (10 + 3 * e), ρ.v (10 + (3 * e + 1)), ρ.v (10 + (3 * e + 2))⟩) (y.W ρ (dim g.R i)) ∧
      iF ⟨ρ.v (500 + 3 * n), ρ.v (500 + (3 * n + 1)), ρ.v (500 + (3 * n + 2))⟩ = evE ρ y.v := by
  have d : ∀ N o n, n < N → dE (vk ρ (R (3 * N) fun t => v (o + t))) n = iF ⟨ρ.v (o + 3 * n), ρ.v (o + (3 * n + 1)), ρ.v (o + (3 * n + 2))⟩ := fun N o n l => by
    rw [vk, map_R, dE, get_R, get_R, get_R, if_pos (by omega), if_pos (by omega), if_pos (by omega)]; rfl
  have len : ∀ l : List E, (l.flatMap E.l).length = 3 * l.length := fun l => by simp [List.length_flatMap, E.l, List.map_const', Nat.mul_comm]
  have fm : (claims g i a).flatMap (·.v.l) = ((claims g i a).map Cl.v).flatMap E.l := (List.flatMap_map ..).symm
  unfold weightText
  wp wp_eqT _ (by omega) with e64, ⟨-, h64⟩
  wp wp_eqT _ (by omega) with e32, ⟨-, h32⟩
  wp wp_eqT _ (by omega) with b64, ⟨-, hb⟩
  wp wp_mp _ fun y n => wp_wt (len_R ..) g8 h64 h32 hb (sk y n) with u, hu
  wp wp_eqs (by rw [len, len_R, hu.length_eq]) with -, e1
  refine (wp_eqs (by rw [len_R, fm, len, List.length_map])).mono fun _ e2 n y q => ?_
  have l := (List.getElem?_eq_some_iff.mp q).1
  obtain ⟨z, q', e⟩ := f2get hu n y q
  rw [← d _ _ _ l, ← d _ _ _ l, ← e1, ← e2, fm, ← List.append_nil (List.flatMap ..), ← List.append_nil (List.flatMap _ (List.map ..)),
    dE_flat _ _ _ (hu.length_eq ▸ l), dE_flat _ _ _ (by simpa)]
  refine ⟨?_, by simp [fn, RecursiveVerifier.NodeText.g, List.getD, q]⟩
  rw [fn, RecursiveVerifier.NodeText.g, List.getD, q', Option.getD_some, e, els, vs, map_R]
  exact congrArg (mle · _) (R_cg fun e l => (ev_el ..).trans (d _ _ _ l))
end StepInputs
