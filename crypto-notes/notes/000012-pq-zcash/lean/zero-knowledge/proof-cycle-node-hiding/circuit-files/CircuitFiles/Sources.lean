import CircuitFiles.Inputs
import CircuitFiles.ProgramsSound
import TowerProofs.ChildCommitBuiltField
/-! On a valid input the terms of all sources vanish, and so do the registers of the program Q. -/
set_option linter.deprecated false
set_option maxRecDepth 4000
namespace StepInputs
open TowerField CompiledCircuits RecursiveGate GenericNodeText RowChecker
open Leaf (D Dg n64)
open RecursiveGate.RootCheck hiding vr head
open RecursiveVerifier.NodeText hiding hdr Kd Nd V4 Op ev cD
open RecursiveVerifier (dE)
open CompiledCircuits.FrameRows (v v4 xr)
open TowerProofs.HiddenFolds (ptE ek)
variable {ρ : Env}
theorem lt_val (x y) : (FrameRows.lt x y).v ρ = bitK ((y.v ρ).toNat ≤ (x.v ρ).toNat) := by
  have := (y.v ρ).isLt
  simp only [FrameRows.lt, v_out, sem, List.map, List.getD_cons_succ, List.getD_cons_zero, v_xr, v_cs, BitVec.xor_allOnes, BitVec.toNat_not]
  congr 1; simp [bitK]; omega
theorem ge_zero {x y} (h : (y.v ρ).toNat ≤ (x.v ρ).toNat) : (FrameRows.ge x y).v ρ = 0 := by simp [FrameRows.ge, v_ap, sem, lt_val, h, bitK]
theorem pick_zero {y} : ∀ (l : List K) r s j, (r.v ρ = 1 ∧ s.v ρ = y.v ρ ∧ ∀ t < l.length, ρ.v (j + t) = 0) ∨
    (r.v ρ = 0 ∧ s.v ρ = 0 ∧ ∃ n < l.length, y.v ρ = l.getD n 0 ∧ ∀ t < l.length, ρ.v (j + t) = bitK (n = t)) → ∀ z ∈ FrameRows.pick y r s j l, z.v ρ = 0
  | [], _, _, _, .inl h => by simp [FrameRows.pick, h.1, h.2.1]
  | a :: l, r, s, j, h => by
    have sh : ∀ {f : ℕ → K}, (∀ t < (a :: l).length, ρ.v (j + t) = f t) → ρ.v j = f 0 ∧ ∀ t < l.length, ρ.v (j + 1 + t) = f (t + 1) := fun h =>
      ⟨h 0 (by simp), fun t u => by rw [Nat.add_right_comm]; exact h (t + 1) (by simpa)⟩
    refine List.forall_mem_cons.2 ⟨?_, pick_zero l _ _ _ ?_⟩
    · rcases h with h | h
      · simp [v_ap, sem, dotK, FrameRows.v_var, (sh h.2.2).1]
      · simp [v_ap, sem, dotK, h.1]
    simp only [v_xr, v_ap, sem, List.map, List.getD_cons_zero, FrameRows.v_var]
    rcases h with ⟨h1, h2, h⟩ | ⟨h1, h2, _ | n, l, h3, h⟩ <;> have h := sh h
    · exact .inl ⟨by simp [h1, h.1], by simp [h2, h.1], h.2⟩
    · exact .inl ⟨by simp [h1, h.1, bitK], by simp [h2, h3, h.1, bitK, one_kmul], fun t u => by simp [h.2 t u, bitK]⟩
    · exact .inr ⟨by simp [h1, h.1, bitK], by simp [h2, h.1, bitK], n, by simpa using l, h3, fun t u => by simp [h.2 t u]⟩
theorem fd_zero {p c} (h : dv ρ p = RecursiveVerifier.NodeText.ev ρ c) : ∀ z ∈ fd p c, z.v ρ = 0 := by
  have e : ∀ p : List (E × E), iF (dotF ((p.flatMap (fun x => x.1.l ++ x.2.l) ++ c.l).map (·.v ρ))) = dv ρ p + RecursiveVerifier.NodeText.ev ρ c := fun p => by
    induction p with
    | nil => exact (zero_add _).symm
    | cons x p ih => rw [dv_cons, add_assoc, ← ih, RecursiveVerifier.NodeText.ev, RecursiveVerifier.NodeText.ev, ← iF_mul, ← iF_add]; rfl
  have := (iF_eq_zero _).mp ((e p).trans (by rw [h, CharTwo.add_self_eq_zero]))
  simp only [fd, List.forall_mem_cons, v_out, sem, this]; exact ⟨rfl, rfl, rfl, nofun⟩
theorem flat_slots {α β γ} {r : α → β → Prop} {f : α × ℕ → List γ} {h : β → List γ} {l m} (a : List.Forall₂ r l m) :
    ∀ n, (∀ j p o, l[j]? = some p → m[j]? = some o → f (p, n + j) = h o) → (l.zipIdx n).flatMap f = m.flatMap h := by
  induction a with
  | nil => exact fun _ _ => rfl
  | cons _ _ ih => exact fun n e => congrArg₂ _ (e 0 _ _ rfl rfl) (ih _ fun j p o a b => by rw [Nat.add_right_comm]; exact e (j + 1) p o a b)

variable {g : Gt} {i : ℕ} {app : App} {a : Advice} {x : Input} {o : Object} (t : g.ok = true)
noncomputable def Object.name (g : Gt) (o : Object) : Nm := nm (xof realC) (verifier g o.id) (o.env g) (o.header g) (cD (o.digest g))
include t
theorem Object.Checks.facts (c : o.Checks g) (m : o.id ∈ g.R.ids) : (o.header g).length = (dim g.R o.id).n ∧ (∀ z ∈ (verifier g o.id).y.2.z, z.v (o.env g) = 0) ∧
    (o.name g).id = o.id ∧ g.R.Dec o.id (o.header g) ∧ g.R.Tru (o.name g) ∧ (verifier g o.id).y.1.1.Ok (o.env g) g.R (fun _ => True) (o.name g) := by
  obtain ⟨s, n, e, -⟩ := Gt.row t m
  have f : Fine g.R o.id := e ▸ (fine (Gt.sp t).1 n).1
  have k : (verifier g o.id).Ok g.R o.id := by unfold verifier; rw [← e]; exact fineA (Gt.sp t).1 n _
  have c' := c
  simp only [Object.Checks, Vf, vf, verify, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at c'
  have l : (o.header g).length = (dim g.R o.id).n := by rw [Object.header, acc_eq c'.1.1.2]; simp [words, D.l, Dm.n, Dm.pt, np]; omega
  have u : 3 * g.R.np o.id < 2000 := ((okR_ok (Gt.sp t).1).2.2 _ m).1.2.2.2.1
  obtain ⟨a, b, d, e⟩ := vf_ok (B := fun _ => True) f k (t := o.root.l) rfl c (fun _ _ => trivial)
    (has_pa (k := g.X.ka) (m := o.header g) (by rw [l]; exact (show 10 + 3 * (g.R.np o.id + 1) ≤ 2048 by omega)) trivial)
  exact ⟨l, c'.1.2.1.1.1.2, a, a ▸ b.2.2.2.1, d, e⟩
theorem slot_facts (m : i ∈ g.R.ids) {p j} (u : p ∈ g.kids i) (w : j ∈ p) : j ∈ g.R.ids ∧ j < 2 ^ g.R.ib i ∧ j < 256 ∧ p.Nodup ∧ dim g.R (p.headD 0) = dim g.R j ∧
    g.wd (p.headD 0) = (g.R.sh j).isRight ∧ (spec g.S (p.headD 0)).e[0]! = (g.R.s j).nb := by
  obtain ⟨s, n, rfl, -⟩ := Gt.row t m
  obtain ⟨a, b⟩ := (okB_id (okR_b (Gt.sp t).1) n).2.2.2.2 p u
  obtain ⟨⟨c, d, -⟩, e, f, h⟩ := b j w
  refine ⟨c, d, ((okR_ok (Gt.sp t).1).2.2 _ c).1.2.1, a, by unfold dim; exact (congrArg₂ (fun a b => (⟨a + 2, a, b⟩ : Dm)) f h).symm, ?_, ?_⟩
  · exact ((congrArg Sum.isRight e).trans (shOf_s _).1).symm
  · exact ((congrArg (fun s => (Sum.elim id (·.s) s : RecursiveVerifier.Shp).nb) e).trans (shOf_s _).2.2.1).symm
omit t

def frameE (g : Gt) (i : ℕ) (x : Input) : Env := ⟨frameV g i x, realC, fun _ => ora (xof realC)⟩
theorem frame_kid {j} (l : j < 8) (e : x.kids[j]? = some o) {n} (h : n < 500) : frameV g i x (1000 * j + 1000 + n) = (o.header g).getD n 0 ∧
    frameV g i x (1000 * j + 1500 + n) = bitK (((g.kids i).getD j []).idxOf o.id = n) := by
  constructor <;> rw [frameV, if_neg (by omega), if_neg (by omega)]
  · rw [show (1000 * j + 1000 + n) / 1000 - 1 = j by omega, e, show (1000 * j + 1000 + n) % 1000 = n by omega]; exact if_pos h
  · rw [show (1000 * j + 1500 + n) / 1000 - 1 = j by omega, e, show (1000 * j + 1500 + n) % 1000 = 500 + n by omega]; simp
variable (m : i ∈ g.R.ids) (c : x.Valid g i app) (n8 : (g.kids i).length < 8) (sz : ∀ p ∈ g.kids i, p.length < 500 ∧ (dim g.R (p.headD 0)).n < 500)
include c in
theorem kid_at {j : ℕ} {p} (e : (g.kids i)[j]? = some p) : ∃ o : Object, x.kids[j]? = some o ∧ o.id ∈ p ∧ o.Checks g := RecursiveVerifier.NodeText.f2get c.kids j p e
include t m c n8 sz
theorem head_val {j p} (e : (g.kids i)[j]? = some p) (f : x.kids[j]? = some o) : vk (frameE g i x) (head g (p, j)) = o.header g ∧
    vk (frameE g i x) (digestT g (p, j)) = (o.digest g).l := by
  obtain ⟨_, f', w, k⟩ := kid_at c e; cases f.symm.trans f'
  have u := List.mem_of_getElem? e; have s := slot_facts t m u w; have l := (k.facts t s.1).1
  have j8 : j < 8 := (List.getElem?_eq_some_iff.mp e).1.trans n8
  have h : vk (frameE g i x) (head g (p, j)) = o.header g := by
    rw [vk, head, hdr, map_R, ← R_get (o.header g) 0, l, ← s.2.2.2.2.1]
    exact R_cg fun n q => (frame_kid j8 f (q.trans (sz p u).2)).1
  refine ⟨h, ?_⟩
  have : (c64 0 :: ((mapD cs g.X.ka).l ++ head g (p, j))).map (·.v (frameE g i x)) = 0 :: (g.X.ka.l ++ o.header g) := by rw [← h]; rfl
  simp only [vk, digestT, hint, map_R, v_out, sem, this]
  have q : (o.header g).take 2048 = o.header g := List.take_of_length_le (by rw [l, ← s.2.2.2.2.1]; have := (sz p u).2; omega)
  show R 4 (fun j => (ora (xof realC) (0 :: (g.X.ka.l ++ o.header g))).getD j 0) = _
  rw [ora, show List.drop 5 (0 :: (g.X.ka.l ++ o.header g)) = o.header g from rfl, q]; rfl
theorem frame_zero (rk : g.X.lo i < 2 ^ 64 ∧ ∀ p ∈ g.kids i, ∀ j ∈ p, g.X.lo j ≤ g.X.lo i) : ∀ z ∈ (frameS g i app).zs, z.v (frameE g i x) = 0 := by
  simp only [frameS, FrameRows.stm, frameCfg, if_true, List.cons_append, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_flatMap]
  refine ⟨(FrameRows.xr_v _ _).2 rfl, ge_zero le_rfl, ge_zero le_rfl, ?_, fun y q => ?_⟩
  · have r := c.root
    have b : (ap (.bit 304) []).v (frameE g i x) = bitK x.br := by
      show bitK (bitK x.br = 1) = _; cases x.br <;> rfl
    simp only [zip, D.l, v4, mapD, List.cons_append, List.nil_append, List.zipIdx_cons, List.zipIdx_nil, List.map, List.forall_mem_cons, v_ap (o := .gate), v_ap (o := .not), sem,
      List.getD_cons_zero, List.getD_cons_succ, b, v_xr, v_out, v_cs]
    cases h : x.br <;> simp only [h, Bool.false_eq_true, if_false, if_true] at r
    · refine ⟨⟨?_, ?_, ?_, ?_, nofun⟩, by simp [bitK]⟩ <;> exact (if_pos (by decide)).trans (BitVec.xor_eq_zero_iff.mpr (by rw [FrameRows.v_var, FrameRows.v_var]; unfold frameE frameV; rw [r]; rfl))
    · refine ⟨by simp [bitK], ?_⟩
      change (frameE g i x).c 0 _ (dg [0, (v 308).v (frameE g i x), (v 309).v (frameE g i x), (v 310).v (frameE g i x), (v 311).v (frameE g i x)] 1) _ _ = _ at r
      simp only [dg, List.getD_cons_zero, List.getD_cons_succ] at r ⊢
      rw [show (⟨g.X.kt.a, g.X.kt.b, g.X.kt.c, g.X.kt.d⟩ : Dg) = g.X.kt from rfl, r]; simp [bitK]
  obtain ⟨j, l, rfl⟩ := List.mem_map.mp q
  replace l : j < (g.kids i).length := by simpa [FrameRows.Cfg.kids] using l
  have e := List.getElem?_eq_getElem l; have u := List.getElem_mem l
  generalize (g.kids i)[j] = p at e u
  obtain ⟨o, f, w, k⟩ := kid_at c e
  have h := fun n q => frame_kid (g := g) (i := i) (by omega) f (n := n) q
  have r := rk.2 p u _ w
  have v1 : (((v (1000 * j + 1000 + 1)).v (frameE g i x)).toNat = g.X.lo o.id ∧ ((v 1).v (frameE g i x)).toNat = g.X.lo i) :=
    ⟨(congrArg _ (h 1 (by omega)).1).trans (Nat.mod_eq_of_lt (by omega)), Nat.mod_eq_of_lt rk.1⟩
  refine ⟨?_, ?_, pick_zero _ _ _ _ (.inr ⟨rfl, rfl, p.idxOf o.id, ?_⟩)⟩
  · by_cases b : below g i = true
    · have := of_decide_eq_true (List.all_eq_true.mp b _ (List.mem_flatten.mpr ⟨p, u, w⟩))
      erw [if_pos b]; rw [lt_val, v1.1, v1.2, decide_eq_false (by omega)]; rfl
    · erw [if_neg b]; exact ge_zero (by omega)
  · simp only [zip, D.l, v4, List.forall_mem_cons, FrameRows.xr_v]
    exact ⟨(h 2 (by omega)).1, (h 3 (by omega)).1, (h 4 (by omega)).1, (h 5 (by omega)).1, nofun⟩
  · have d : (g.kids i).getD j [] = p := by rw [List.getD_eq_getElem?_getD, e]; rfl
    rw [show (1000 * j + 1000) / 1000 - 1 = j by omega, show ((g.kids i).map (·.map n64)).getD j [] = p.map n64 from d ▸ List.getD_map (g.kids i) [] (List.map n64), List.length_map]
    have := List.idxOf_lt_length_of_mem w
    refine ⟨this, (h 0 (by omega)).1.trans (by simp [this]; rfl), fun n q => ?_⟩
    rw [show 1000 * j + 1000 + 500 + n = 1000 * j + 1500 + n by omega, ← d]; exact (h n (q.trans (sz p u).1)).2
theorem frame_pub (nm : ∀ n ∈ app.flatMap (·.2), n < 2 ^ 23) : (frameS g i app).pub.map (·.v (frameE g i x)) = (app.flatMap (·.2)).map (x.port g) ++
    (words g i ++ x.root.l ++ bitK x.br :: (shownV g i).map (frameV g i x)) ++ x.kids.flatMap fun o => stm (uD g.R.key) o.id (g.X.lo o.id) (o.digest g) := by
  have k := fun j p o e f => head_val (o := o) (j := j) (p := p) t m c n8 sz e f
  have h := fun j p o (e : (g.kids i)[j]? = some p) f n q => (frame_kid (g := g) (i := i) (x := x) (o := o) ((List.getElem?_eq_some_iff.mp e).1.trans n8) f (n := n) q).1
  simp only [frameS, List.map_append, List.map_map, List.map_cons, List.map_flatMap]
  refine congrArg₂ _ (congrArg₂ _ ?_ (congrArg₂ _ rfl (congrArg₂ _ ?_ rfl))) (flat_slots c.kids 0 fun j p o e f => ?_)
  · rw [← List.map_flatMap, ← List.map_flatMap]
    refine List.map_congr_left fun n q => ?_
    have := nm n q
    simp only [Function.comp, portT, Input.port]; split
    · rw [v_gk, vk, List.map_append, List.map_flatMap]
      refine congrArg (List.getD · n 0) (congrArg₂ _ rfl (flat_slots c.kids 0 fun j p o e f => ?_))
      simp only [Nat.zero_add, List.map_append]
      refine congrArg₂ _ (congrArg₂ _ ?_ (k j p o e f).2) (congrArg₂ _ (h j p o e f 0 (by omega)) (congrArg (· :: []) (h j p o e f 1 (by omega))))
      exact congrArg₂ List.cons (h j p o e f 6 (by omega)) (congrArg₂ List.cons (h j p o e f 7 (by omega)) (congrArg₂ List.cons (h j p o e f 8 (by omega)) (congrArg (· :: []) (h j p o e f 9 (by omega)))))
    · show frameV g i x _ = _; rw [frameV, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  · show bitK (bitK x.br = 1) = _; cases x.br <;> rfl
  · simp only [Nat.zero_add]
    exact congrArg₂ List.cons (h j p o e f 0 (by omega)) (congrArg₂ List.cons (h j p o e f 1 (by omega)) (congrArg ((uD g.R.key).l ++ ·) (k j p o e f).2))
omit m c n8 sz
noncomputable def quotE (g : Gt) (o : Object) : Env := ⟨o.quot g, realC, fun _ => ora (xof realC)⟩
theorem quot_zero (k : o.Checks g) (m : o.id ∈ g.R.ids) : ∀ z ∈ (quotS (g.R.sh o.id).isRight).zs, z.v (quotE g o) = 0 := by
  obtain ⟨-, -, id, -, -, ⟨-, ⟨-, gp, -⟩, ⟨-, -, s6⟩, -⟩⟩ := k.facts t m
  rw [id] at gp s6
  simp only [quotS]; split; · nofun
  next w =>
  obtain ⟨S, e⟩ := Sum.isLeft_iff.mp (Sum.not_isRight.mp w)
  replace s6 := s6 (Sum.not_isRight.mp w)
  refine List.forall_mem_flatMap.mpr fun j q => fd_zero ?_
  replace q := List.mem_range.mp q
  have a : ∀ n < 66, RecursiveVerifier.NodeText.ev (quotE g o) (el (R 198 v) (3 * n)) = iF ⟨o.quot g (3 * n), o.quot g (3 * n + 1), o.quot g (3 * n + 2)⟩ := fun n l => by
    rw [ev_el, vk, map_R, dE, get_R, get_R, get_R, if_pos (by omega), if_pos (by omega), if_pos (by omega)]; rfl
  rw [dv_cons, dv_nil, add_zero, RecursiveVerifier.NodeText.ev_add, ev_k, v_cs, om_eq (by omega), show 6 + 3 * j = 3 * (2 + j) by omega, a _ (by omega), a 1 (by omega), a 0 (by omega)]
  simp only [Object.quot, show ¬ 3 * (2 + j) < 6 by omega, show ¬ 3 * (2 + j) + 1 < 6 by omega, show ¬ 3 * (2 + j) + 2 < 6 by omega, if_false, show (3 * (2 + j) - 6) / 3 = j by omega,
    show (3 * (2 + j) + 1 - 6) / 3 = j by omega, show (3 * (2 + j) + 2 - 6) / 3 = j by omega, Nat.mul_add_mod, Nat.mul_mod_right]
  have q' := fun x => @Classical.epsilon_spec_aux T ⟨T.zero⟩ (iF · = x) (TowerProofs.HiddenFolds.iF_sur x)
  refine (congrArg₂ (· * ·) (q' _) rfl).trans (div_mul_cancel₀ _ fun z => s6.2 (s6.1.trans (Finset.prod_eq_zero (Finset.mem_range.mpr q) (Eq.trans ?_ z))))
  rw [← gp]; rw [e] at gp
  generalize (verifier g o.id).y.1.1 = y at *
  obtain ⟨_, _, _, _, _, _, _ | _, _⟩ := y; · cases gp
  rfl
omit t
noncomputable def progE (g : Gt) (i : ℕ) (x : Input) : Env := envs g i x 0
theorem progV_at {n u : ℕ} (l : u < 2 ^ 24) : progV g i x (n * 2 ^ 24 + u) = if n = 0 then frameV g i x u else if n < 8 then (x.kids[n - 1]?.map fun o => (o.env g).v u).getD 0
    else (x.kids[n - 8]?.map (·.quot g u)).getD 0 := by
  rw [progV, show (n * 2 ^ 24 + u) / 2 ^ 24 = n by omega, show (n * 2 ^ 24 + u) % 2 ^ 24 = u by omega]
  split; · subst n; rw [Nat.zero_mul, Nat.zero_add]
  rfl
theorem ex_lt {Q s c p kv Z ex} (h : simulates Q s c p kv Z ex = true) : ∀ r ∈ ex, r < Q.size := fun r m => by
  simp only [simulates, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.2 r (List.mem_append_right _ m)
include t m c n8
/-- the zeros of Q vanish, and its ports hold the app's ports, the header, the children and the results of Check on them -/
theorem sources_sound (rk : g.X.lo i < 2 ^ 64) (h : sourcesOk g i app a = true) : let V := val (progE g i x) a.Q
    (∀ z ∈ (a.prog g i).zs, V z = 0) ∧ a.exA.map V = (app.flatMap (·.2)).map (x.port g) ∧ a.exS.map V = words g i ++ x.root.l ++ bitK x.br :: (shownV g i).map (frameV g i x) ∧
    (∀ p ∈ g.kids i, p.length < 500 ∧ (dim g.R (p.headD 0)).n < 500) ∧ ∀ j o, x.kids[j]? = some o → let y := (verifier g o.id).y.1.1
      (a.ex j).map V = vk (o.env g) (results y) ∧ sizes y = a.len j ∧ (a.ex j).length < 20000 := by
  intro V
  simp only [sourcesOk, slots, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, LedgerRules.BackendDecider.par, Array.all_eq_true_iff_forall_mem, Array.forall_mem_map,
    Task.spawn, id, List.mem_toArray] at h
  obtain ⟨⟨f, ⟨lA, lS⟩, nm⟩, h⟩ := h
  replace h := fun j p (e : (g.kids i)[j]? = some p) => h (p, j) (List.mem_zipIdx_iff_getElem?.mpr e)
  have sz : ∀ p ∈ g.kids i, p.length < 500 ∧ (dim g.R (p.headD 0)).n < 500 := fun p u => have ⟨j, e⟩ := List.getElem?_of_mem u; ⟨(h j p e).1.2.1.2, (h j p e).1.2.2⟩
  obtain ⟨z0, e0⟩ := simulates_sound (ρ := progE g i x) (ρ' := frameE g i x) f rfl nofun (fun _ => rfl) rfl nofun
    (fun u l _ => (progV_at (n := 0) l :)) (frame_zero t m c n8 sz ⟨rk, fun p u j w => have ⟨n, e⟩ := List.getElem?_of_mem u; ((h n p e).2 j w).1.2⟩)
  rw [frame_pub t m c n8 sz nm, List.map_append, List.map_append] at e0
  obtain ⟨e1, eP⟩ := List.append_inj e0 (by simp [lA, lS, words, D.l]; omega)
  obtain ⟨eA, eS⟩ := List.append_inj e1 (by simp [lA])
  have kid : ∀ j p o, (g.kids i)[j]? = some p → x.kids[j]? = some o → o.id ∈ p → o.Checks g →
      (∀ z ∈ a.Z (2 * j + 1), V z = 0) ∧ (a.ex j).map V = vk (o.env g) (results (verifier g o.id).y.1.1) := fun j p o e f' w k => by
    have j8 : j < 7 := by have := (List.getElem?_eq_some_iff.mp e).1; omega
    have s := slot_facts t m (List.mem_of_getElem? e) w
    refine simulates_sound (ρ' := o.env g) ((h j p e).2 _ w).2 rfl (fun u y q => ?_) nofun rfl (fun u r q => ?_) (fun u l _ => ?_) (k.facts t s.1).2.1
    · split_ifs at q with q1 q2
      · cases q; subst q1
        exact (if_pos (by dsimp only; omega)).trans (frame_kid (by omega) f' (n := 1) (by omega)).1
      · obtain rfl | rfl | rfl | rfl : u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 := by omega
        all_goals cases q; rfl
    · dsimp only at q; split_ifs at q with q1
      refine ⟨ex_lt f r (List.mem_append_right _ (List.mem_of_getElem? q)), ?_⟩
      have := congrArg (·[10 * j + u]?) eP
      simp only [List.getElem?_map, q, Option.map_some] at this
      have d : ∀ (l : List Object) (j : ℕ), l[j]? = some o → (l.flatMap fun o => stm (uD g.R.key) o.id (g.X.lo o.id) (o.digest g))[10 * j + u]? =
          (stm (uD g.R.key) o.id (g.X.lo o.id) (o.digest g))[u]? := fun l => by
        induction l with
        | nil => nofun
        | cons b l ih =>
          rintro (_ | j) e
          · cases e; rw [Nat.mul_zero, Nat.zero_add]; exact List.getElem?_append_left q1
          · rw [List.flatMap_cons, List.getElem?_append_right (show 10 ≤ _ by omega), ← ih j e]; congr 1; show _ - 10 = _; omega
      rw [d _ j f'] at this
      show _ = if u < 9000 then List.getD _ u 0 else _
      rw [if_pos (by omega), List.getD_eq_getElem?_getD, ← this]; rfl
    · exact (progV_at l).trans (by rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, f']; rfl)
  refine ⟨List.forall_mem_flatMap.mpr fun n l => ?_, eA, eS, sz, fun j o f' => ?_⟩
  · replace l := List.mem_range.mp l
    rcases n with _ | n; · exact z0
    obtain ⟨p, e⟩ : ∃ p, (g.kids i)[n / 2]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨o, f', w, k⟩ := kid_at c e
    have y := kid _ p o e f' w k
    rcases Nat.mod_two_eq_zero_or_one n with d | d
    · rw [show n + 1 = 2 * (n / 2) + 1 by omega]; exact y.1
    have s := slot_facts t m (List.mem_of_getElem? e) w
    rw [show n + 1 = 2 * (n / 2) + 2 by omega]
    refine (simulates_sound (ρ' := quotE g o) (h _ p e).1.1 rfl nofun nofun rfl (fun u r q => ?_) (fun u l _ => ?_) (s.2.2.2.2.2.1 ▸ quot_zero t k s.1)).1
    · dsimp only at q; split_ifs at q with q1
      refine ⟨ex_lt ((h _ p e).2 _ w).2 r (List.mem_of_getElem? q), ?_⟩
      have := congrArg (·[16 + u]?) y.2
      simp only [List.getElem?_map, q, Option.map_some] at this
      show _ = Object.quot g o u
      rw [Object.quot, if_pos q1, vk, List.map_drop, List.getD_eq_getElem?_getD, List.getElem?_drop, ← vk, ← this]; rfl
    · exact (progV_at l).trans (by rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left, f']; rfl)
  · obtain ⟨p, e, w, k⟩ := f2get c.kids.flip j o f'
    exact ⟨(kid j p o e f' w k).2, ((h j p e).2 _ w).1.1, (h j p e).1.2.1.1.2⟩
end StepInputs
