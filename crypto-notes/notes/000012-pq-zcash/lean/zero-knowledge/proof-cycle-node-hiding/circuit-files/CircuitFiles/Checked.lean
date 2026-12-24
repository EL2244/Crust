import CircuitFiles.Claims
/-! A valid input gives a valid table. -/
set_option linter.deprecated false
namespace StepInputs
open TowerField CompiledCircuits RecursiveGate GenericNodeText Finset
open RecursiveVerifier.NodeText hiding hdr Kd Nd V4 Op ev cD blk
open RecursiveVerifier (Mx)
open RecursiveVerifier.ProductDecider (Mt kr Gm pm)
open CompiledCircuits.FrameRows (v)
open RowChecker (bitK blk)
open NodeHiding NodeHiding.Files
theorem holds_congr {k : Con} {t t' : Tbl} (h : ∀ c ∈ k.cols, t c = t' c) (e : k.Holds t') : k.Holds t := by
  have a : ∀ l, (∀ c ∈ Files.cols l, c ∈ k.cols) → Files.ev t l = Files.ev t' l := fun l q => Files.ev_congr fun c m => h c (q c m)
  rw [Con.Holds, a _ fun c m => List.mem_append_right _ m, ← e, Con.lhs, Con.lhs]
  exact congrArg _ (List.map_congr_left fun p n => by
    rw [a _ fun c m => List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, n, List.mem_append_left _ m⟩),
      a _ fun c m => List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, n, List.mem_append_right _ m⟩)])
theorem flat_inj {α β} {f h : α → List β} : ∀ {l : List α}, (∀ j, (f j).length = (h j).length) → l.flatMap f = l.flatMap h → ∀ j ∈ l, f j = h j
  | [], _, _ => nofun
  | _ :: _, a, e => have := List.append_inj e (a _); List.forall_mem_cons.mpr ⟨this.1, flat_inj a this.2⟩
theorem bits_congr {z z' : ℕ → K} : ∀ l : List ℕ, (∀ y ∈ l, z (y % 256) = z' (y % 256)) → Bits.ev z l = Bits.ev z' l
  | [], _ => rfl
  | y :: l, h => by rw [Bits.ev, Bits.ev, bits_congr l fun y m => h y (.tail _ m), Bits.col, Bits.col, h y (.head _)]

variable {g : Gt} {i : ℕ} {P : Plan} {app : App} {a : Advice} {x : Input}
/-- the table M of the registry, on the cube of id i -/
noncomputable def registryTable (g : Gt) (i : ℕ) : ℕ → FF := Mx (g.R.nb i + 2) (g.R.nb i) (Mt g.k g.R.C)
/-- Children that pass Check, with data that meet the app, give a valid table. It holds the statement and the branch bit, and it holds
the children's headers where the soundness theorems read them. -/
theorem file_input (S : Setup KK FF) (hx : S.x = AdjoinRoot.root fK) (t : g.ok = true) (f : okFile g.k (g.R.C i) P = true) (h : okInput g i P app a = true)
    (c : x.Valid g i app) : let w := x.table g i app a
    P.Valid S (kr g.k) (Gm (g.R.C i)) (registryTable g i) w ∧ P.st.map w = (words g i ++ x.root.l).map iK ∧ w P.br = iK (bitK x.br) ∧
      ∀ j p o, (g.kids i)[j]? = some p → x.kids[j]? = some o → vk (env tv g.R g.X i (g.a i) realC (x.words g i app a)) (head g (p, j)) = o.header g := by
  intro w
  simp only [okInput, look_tab, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨m, n8⟩, rk⟩, nw⟩, sF⟩, sS⟩, sY⟩, sK⟩, hs⟩, hf⟩, hw⟩ := h
  obtain ⟨s1, -, s3, s4, -, s6, s7, s8, -⟩ := Plan.ok_all (okFile_ok f)
  obtain ⟨z, eA, eS, sz, eK⟩ := sources_sound t m c n8 rk hs
  obtain ⟨one, good, rows⟩ := follows_sound (c := realC) (off := off0) (E := envs g i x) (px := fun j => if j = 168 then 1 else 0) hf (fun k => by cases k <;> rfl) rfl
    (by
      simp only [Advice.progs, List.zipIdx_cons, List.forall_mem_cons, List.zipIdx_map, List.forall_mem_map]
      refine ⟨⟨List.forall_mem_map.mpr z, nofun⟩, fun y q => ?_⟩
      obtain ⟨⟨y, j⟩, n⟩ := y
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (List.mem_zipIdx q).1
      have := List.mk_add_mem_zipIdx_iff_getElem?.mp (Nat.add_comm n 1 ▸ q)
      obtain rfl : j = n := by simp only [List.getElem?_zipIdx, Option.map_eq_some_iff, Prod.mk.injEq] at this; omega
      exact ⟨(c.app _ (List.mem_of_getElem? this)).1, nofun⟩)
    (by
      have e : ((a.progs g i app).zipIdx.drop 1).flatMap (fun x' => x'.1.1.port.map (·.v (envs g i x x'.2))) = (app.flatMap (·.2)).map (x.port g) := by
        have : ∀ (l : App) n, (∀ y ∈ l.zipIdx n, y.1.1.port.map (·.v (x.env y.2)) = y.1.2.map (x.port g)) → (((l.zipIdx n).map fun y => ((⟨y.1.1.zs, [], y.1.1.port⟩ : Stm), a.app y.2)).zipIdx (n + 1)).flatMap
            (fun x' => x'.1.1.port.map (·.v (envs g i x x'.2))) = (l.flatMap (·.2)).map (x.port g) := fun l => by
          induction l with
          | nil => exact fun _ _ => rfl
          | cons y l ih => exact fun n q => (congrArg₂ (· ++ ·) (q _ (.head _)) (ih _ fun y m => q y (.tail _ m))).trans List.map_append.symm
        exact this app 0 fun y q => (c.app y q).2
      rw [links, e, ← eA]
      simp only [Advice.progs, Advice.prog, List.zipIdx_cons, List.take_succ_cons, List.take_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map, List.append_assoc, List.map_append]
      intro y q
      rw [← List.append_nil (List.map (val _ _) _), List.zip_append (by simp), List.zip_nil_right, List.append_nil] at q
      exact zip_self y q)
  generalize hW : wOf _ _ _ _ _ _ = W at one good rows
  let u := fun c => LayoutChecks.filS (blk W (c / 256)) (c % 256)
  have hu : ∀ c, x.words g i app a c = if inShape c then u c else 0 := fun c => by rw [Input.words, hW]
  rw [show w = iK ∘ x.words g i app a from rfl]
  clear w; generalize x.words g i app a = z0 at hu
  have io : Io u W := fun c l => ((good_full (good _)).2 _ l).trans (congrArg W (Nat.div_add_mod ..))
  have eu : ∀ c, inShape c = true → z0 c = u c := fun c l => (hu c).trans (if_pos l)
  obtain ⟨r1, r2⟩ := rows u io
  have rF : ∀ k ∈ freeRows P (Gm (g.R.C i)), k.Holds (iK ∘ z0) := fun k q => holds_congr (fun c l => congrArg iK (eu c (sF k q c l))) (limbs_iff.mp r1 k q)
  have st : P.st.length = 10 := by simp only [Plan.drawsOk, Bool.and_eq_true, decide_eq_true_eq] at s6; exact s6.1.2
  simp only [Advice.progs, Advice.prog, List.take_succ_cons, List.take_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map, List.append_assoc, List.map_append] at r2
  rw [List.drop_left' (by simp)] at r2
  replace r2 := r2.trans (congrArg (· ++ _) eS)
  rw [List.append_assoc] at r2
  obtain ⟨r2, r3⟩ := List.append_inj r2 (by simp [st, words, Leaf.D.l])
  obtain ⟨r3, r4⟩ := List.cons.inj r3
  obtain ⟨r4, r5⟩ := List.append_inj (s₁ := List.map _ (shownV g i)) (s₂ := List.map _ (shownV g i)) r4 (by simp)
  replace r4 : ∀ y ∈ shownV g i, CompiledCircuits.ev u (weightVar P a (columns g i).var y) = frameV g i x y := List.map_inj_left.mp r4
  have ey : ∀ y ∈ shownV g i ++ (List.range (g.kids i).length).flatMap (resultV a), ∀ z : ℕ → K, (∀ c, P.tm c = 0 → z c = z0 c) →
      CompiledCircuits.ev z (weightVar P a (columns g i).var y) = CompiledCircuits.ev u (weightVar P a (columns g i).var y) := fun y q z k =>
    CompiledCircuits.ev_congr _ fun e n => have := sY _ (List.mem_map_of_mem q) e n; (k _ this.2).trans (eu _ this.1)
  have big : ∀ y ∈ shownV g i, 1000 ≤ y ∧ y < 20000 := List.forall_mem_flatMap.mpr fun s q => by
    have := sz _ (List.fst_mem_of_mem_zipIdx q); have := (List.mem_zipIdx q).2.1
    simp only [picks, R, List.forall_mem_append, List.forall_mem_map, List.mem_range]; exact ⟨fun _ _ => by omega, fun _ _ => by omega⟩
  have o1 : z0 168 = 1 := (eu _ rfl).trans ((io _ (by decide)).trans one)
  refine ⟨⟨(congrArg iK o1).trans iK_one, fun c l => ?_, fun kind l r l' k q fr => rF k ?_, fun b l r l' _ => ?_, fun n l => ?_⟩, ?_, ?_, fun j p o e e' => ?_⟩
  · rw [Function.comp, hu, if_neg (by simp [inShape]; omega)]; exact iK_zero
  · simp only [freeRows, List.mem_flatMap, List.mem_range, List.mem_filter, decide_eq_true_eq]; exact ⟨kind, l, r, l', q, fr⟩
  · simp only [Plan.blocksOk, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at s3
    rw [BitRow, evb_words S hx _ _ _ (s3.1.2 0 (by omega) r l'), evb_words S hx _ _ _ (s3.1.2 1 (by omega) r l'), evb_words S hx _ _ _ (s3.1.2 2 (by omega) r l')]
    by_cases lb : b < 3904
    · have e : ∀ q < 3, Bits.ev (blk z0 b) (kr g.k q r) = Bits.ev (LayoutChecks.filS (blk W b)) (kr g.k q r) := fun q lq => bits_congr _ fun y n => by
        have := sK q lq r l' y n
        rw [blk, eu _ (by simp [inShape]; omega)]; simp only [u]; rw [show (256 * b + y % 256) / 256 = b by omega, show (256 * b + y % 256) % 256 = y % 256 by omega]
      have := full_rows (Gt.sp t).2.1.1 (good_full (good b)).1 r l'
      rw [e 0 (by omega), e 1 (by omega), e 2 (by omega)]
      simp only [kr, pm, l', Nat.reduceLT, and_self, if_true, ← this]
      cases Bits.ev .. <;> cases Bits.ev .. <;> rfl
    · have e : ∀ l, Bits.ev (blk z0 b) l = false := fun l => by
        induction l with
        | nil => rfl
        | cons y l ih => rw [Bits.ev, ih, Bits.col, blk, hu, if_neg (by simp [inShape]; omega)]; simp
      simp [e]
  · obtain ⟨⟨pn, p130⟩, hw⟩ := hw.resolve_left (by omega)
    have fold := s8
    simp only [Plan.foldOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at fold
    have n12 : 12 ≤ g.R.nb i := ((okR_ok (Gt.sp t).1).2.2 _ m).1.2.2.1
    obtain ⟨⟨-, c5⟩, c6⟩ := (fold.1.1.resolve_left fun q => by have := q.2; rw [pn, Dm.pt] at this; omega).1
    have lc : (claims g i a).length = 3 * (g.kids i).length := by simp [claims, slots, List.length_flatMap, List.map_const', Nat.mul_comm]
    obtain ⟨y, ey'⟩ : ∃ y, (claims g i a)[n]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have cl := claims_ok t m c n8 sz fun j o e => (eK j o e).2.1
    obtain ⟨F, hF⟩ := cl y (List.mem_of_getElem? ey')
    have key : ∀ q : ℕ → FF, Files.ev (P.atPoint S (kr g.k) (iK ∘ z0) q) (P.weight.ps.getD n ([], [])).1 = TowerProofs.mle (R P.n q) F ∧
        Files.ev (iK ∘ z0) (P.claim.ps.getD n ([], [])).1 = TowerProofs.ip (g.R.np i) F (registryTable g i) := fun q => by
      obtain ⟨z, ez⟩ : ∃ z, iK ∘ z = P.atPoint S (kr g.k) (iK ∘ z0) q := TowerProofs.HiddenFolds.iK_sur.comp_left _
      have fr : ∀ c, P.tm c = 0 → z c = z0 c := fun c l => iK_inj ((congrFun ez c).trans (Plan.at_still (by
        rcases e : P.pad c with _ | ⟨e', j⟩
        · simp [Plan.still, e, l]
        · have := (Plan.pad_some e).2.2.2.1; omega) q))
      have zs := (check_sat (Lg := graph realC) (fun _ _ _ _ _ _ _ x => x) (fun _ _ => []) ((fr _ (by simp only [Plan.shapeOk, Bool.and_eq_true, decide_eq_true_eq] at s4; exact s4.1)).trans o1)
        (fun _ l => absurd l (Nat.not_lt_zero _)) hw (limbs_iff.mpr (List.forall_mem_append.mpr ⟨fun k q => holds_congr (fun c l => congrArg iK (fr c ?_)) (rF k q), fun k q => ?_⟩))).1
      rotate_left
      · simp only [freeRows, List.mem_flatMap, List.mem_filter, decide_eq_true_eq] at q
        obtain ⟨_, -, _, -, -, q⟩ := q; exact q c l
      · obtain ⟨j, l, e⟩ := List.mem_filterMap.mp q
        split at e; swap; · cases e
        next e1 e2 => cases e; exact ez ▸ (Plan.solve_val s1 (Plan.at_fix s1 _) (List.mem_range.mp l) (by simp [e1]) e2).2
      generalize hρ : Lay.env _ z realC _ = ρ at zs
      have rv : ∀ y, ρ.v y = CompiledCircuits.ev z (weightVar P a (columns g i).var y) := fun y => by rw [← hρ]; rfl
      have sh := fun y q => (rv y).trans (ey y q z fr)
      have h1 := fun y q => (sh y (List.mem_append_left _ q)).trans (r4 y q)
      have h2 : ∀ j o, x.kids[j]? = some o → vk ρ ((resultV a j).map v) = vk (o.env g) (results (verifier g o.id).y.1.1) := fun j o e => by
        have l : j < (g.kids i).length := c.kids.length_eq ▸ (List.getElem?_eq_some_iff.mp e).1
        rw [List.map_flatMap, List.map_flatMap] at r5
        rw [← (eK j o e).1, vk, List.map_map]
        exact (List.map_congr_left fun y q => sh y (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr l, q⟩))).trans
          (flat_inj (fun j => by simp [resultV]) r5 j (List.mem_range.mpr l))
      obtain ⟨k1, k2⟩ := weight_text (B := fun _ _ => True) (by show 8 ≤ g.R.nb i + 2; omega) (fun y q => ((cl y q).choose_spec ρ h1 h2).2.2) _ ⟨zs, fun _ _ => trivial⟩ n y ey'
      simp (disch := omega) only [rv, weightVar, if_neg, if_pos, Nat.add_sub_cancel_left, Nat.mul_add_mod, Nat.mul_mod_right, Nat.mul_div_cancel_left, Nat.mul_add_div, Nat.reduceDiv, Nat.reduceMod, add_zero, limb_ev] at k2
      rw [(hF ρ h1 h2).1] at k1; rw [(hF ρ h1 h2).2.1] at k2
      refine ⟨?_, ?_⟩
      · rw [rv, rv, rv] at k1
        simp (disch := omega) only [weightVar, if_neg, if_pos, Nat.add_sub_cancel_left, Nat.mul_add_mod, Nat.mul_mod_right, Nat.mul_div_cancel_left, Nat.mul_add_div, Nat.reduceDiv, Nat.reduceMod, add_zero, limb_ev] at k1
        rw [← ez, k1, ← pn]
        refine congrArg (TowerProofs.mle · _) (R_cg fun e l => ?_)
        obtain ⟨a0, a1, a2, b0, b1, b2, e1, e2, p0, p1, p2, q0, q1, q2⟩ := Plan.three s8 l
        have d : ∀ c j, P.pad c = some (e, j) → iK (CompiledCircuits.ev z [(c, 1), (P.ren c, 1)]) = nat (bas.repr (q e)) j := fun c j p => by
          simp only [CompiledCircuits.ev, one_kmul, BitVec.xor_zero, iK_xor, show (1 : K) = 1#64 from rfl, show (0 : K) = 0#64 from rfl]
          rw [show iK (z c) = _ from congrFun ez c, show iK (z (P.ren c)) = _ from congrFun ez _, Plan.at_pad s7 p, Plan.at_still (Plan.ren_still s8 p), add_assoc, CharTwo.add_self_eq_zero, add_zero]
        simp (disch := omega) only [rv, weightVar, if_pos, Nat.add_sub_cancel_left, Nat.mul_add_mod, Nat.mul_mod_right, Nat.mul_div_cancel_left, Nat.mul_add_div, Nat.reduceDiv, Nat.reduceMod, add_zero,
          e1, e2, List.getD_cons_zero, List.getD_cons_succ, ← q0, ← q1, ← q2, iF, d _ _ p0, d _ _ p1, d _ _ p2]
        rw [mul_comm _ yF, mul_comm _ (yF ^ 2)]; exact unpack (q e)
      · refine Eq.trans (Files.ev_congr fun c q => congrArg iK (fr c (c6 _ ?_ c q)).symm) k2
        rw [List.getD_eq_getElem _ _ (by have := congrArg List.length c5; simp at this; omega)]; exact List.getElem_mem _
    rw [(key 0).2, pn]
    refine sum_congr rfl fun b l => congrArg (· * _) ?_
    rw [Plan.weights, (key _).1, TowerProofs.mle_eq, len_R, pn, TowerProofs.ip, R_cg (h := fun e => if b / 2 ^ e % 2 = 1 then (1 : FF) else 0) fun e _ => by simp [Nat.testBit_eq_decide_div_mod_eq]]
    simp only [eqT_bits _ _ _ (mem_range.mp l), ite_mul, one_mul, zero_mul, sum_ite_eq', l, if_true]
  · rw [← r2, List.map_map]
    exact List.map_congr_left fun c q => congrArg iK ((eu c (sS c (.tail _ q))).trans (ev_vr _).symm)
  · exact congrArg iK ((eu _ (sS _ (.head _))).trans ((ev_vr _).symm.trans r3))
  · rw [← (head_val t m c n8 sz e e').1, vk, vk, head, hdr, map_R, map_R]
    refine R_cg fun n l => ?_
    have q : 1000 * j + 1000 + n ∈ shownV g i := List.mem_flatMap.mpr ⟨(p, j), List.mem_zipIdx_iff_getElem?.mpr e, List.mem_append_left _ (List.mem_map.mpr ⟨n, List.mem_range.mpr l, rfl⟩)⟩
    have := (ey _ (List.mem_append_left _ q) z0 fun _ _ => rfl).trans (r4 _ q)
    have b := big _ q
    rwa [weightVar, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos b.2] at this
end StepInputs
