import PayingToy.MintAndPay
/-! The chain is accepted, the witness meets the relation, the finders' lists lie in the two short lists. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace PayingToy
open WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.Frame TapeTheorems
theorem step_ok {W : Type} {P : Par W} {δ} {u : St P × Trail P} (I : Inv δ u) (b n ev)
    (v : Valid (u.1.len + 1) (u.2.1.map (·.1) ++ block u.1.len b) (u.2.2 ++ minted u.1.len n)) :
    let xs := b.map (stmt (u.2.1.map (·.1) ++ block u.1.len b) (u.2.2 ++ minted u.1.len n)); let t := trailStep δ u (.apply b n ev)
    (t.1.len, t.2) = if ev xs then (u.1.len + 1, u.2.1 ++ (block u.1.len b).zip xs, u.2.2 ++ minted u.1.len n) else (u.1.len, u.2) := by
  obtain ⟨⟨s, ys⟩, e⟩ := Option.isSome_iff_exists.mp ((I.1.apply b n).2 v)
  obtain ⟨-, e1, e2, -⟩ := (I.1.apply b n).1 _ e
  simp only [trailStep, e] at e1 e2 ⊢
  rw [← e1]
  split_ifs
  · rw [e2]
  · rfl
variable {L : Type} [Field L] {H : Str → Wd 64} {a : Lnk L}
section tree
variable {p : ℕ} {x : Wd 64} {lf : ℕ → Wd 64} (e : ∀ i, lf i = if i = p then x else z64)
include e
theorem tn_eq (d) : ∀ i, (par H a).tn 0 lf d i = if i = p / 2 ^ d then ris H p x d else emp H d := by
  induction d with
  | zero => simpa [tn, ris, emp] using e
  | succ d ih =>
    intro i
    rw [tn, ih, ih, ris, emp, upc, pow_succ, ← Nat.div_div_eq_div_mul]
    generalize p / 2 ^ d = r
    split_ifs <;> first | rfl | omega
theorem tc_sub (d) : ∀ i, (par H a).tcalls 0 lf d i ⊆ tl H p x d := by
  induction d with
  | zero => exact fun _ => List.nil_subset _
  | succ d ih =>
    intro i
    rw [tcalls, tl, List.range_succ, List.flatMap_append, ← tl, tn_eq e, tn_eq e]
    refine List.cons_subset.2 ⟨List.mem_append_right _ ?_, List.Subset.trans (List.append_subset.2 ⟨ih _, ih _⟩) (List.subset_append_left _ _)⟩
    simp only [List.flatMap_singleton, upc, List.mem_cons]
    generalize p / 2 ^ d = r
    split_ifs <;> first | exact .inl rfl | exact .inr (.inl rfl) | omega
omit e
theorem up_eq (d y) : (par H a).up 0 d y (decide (p / 2 ^ d % 2 = 1), emp H d) = upc H p d y := by simp [up, upc]
theorem way_ok (k) : ∀ d, (way H p d k).length = k ∧ (par H a).climb 0 d (ris H p x d) (way H p d k) = ris H p x (d + k) ∧
    (par H a).pcalls 0 d (ris H p x d) (way H p d k) ⊆ tl H p x (d + k) := by
  induction k with
  | zero => exact fun _ => ⟨rfl, rfl, List.nil_subset _⟩
  | succ k ih =>
    intro d
    obtain ⟨u, v, z⟩ := ih (d + 1)
    rw [way, Par.climb, pcalls, up_eq, show d + (k + 1) = d + 1 + k by omega]
    exact ⟨congrArg (· + 1) u, v, List.cons_subset.2 ⟨List.mem_flatMap.2 ⟨d, List.mem_range.2 (by omega), .tail _ (.head _)⟩, z⟩⟩
end tree
theorem ix0 : (par H a).ix 101 = 0 := (by norm_num : (101 - 512) / 2 ^ 15 = 0)
theorem era0 : (par H a).era 101 = 0 := (by norm_num : 101 / 2 ^ 15 = 0)
theorem pb0 : (par H a).pb 101 = false := decide_eq_false (by norm_num : ¬ (101 - 512) / 2 ^ 15 < (101 + 4096 - 1) / 2 ^ 15)
theorem nix {i} (l : i < (par H a).ix 101) : False := Nat.not_lt_zero _ (l.trans_eq ix0)
theorem npb (l : (par H a).pb 101 = true) : False := nomatch pb0.symm.trans l
theorem ms_eq : ms H a = [⟨0, 0, (o0 H a (yv H a)).ow, num 12 0, 100⟩] := rfl
theorem g2 : groups 2 = 1 := rfl
theorem mint_call : Mint.call (P := par H a) ⟨0, 0, (o0 H a (yv H a)).ow, num 12 0, 100⟩ = .cm (o0 H a (yv H a)).ow (o0 H a (yv H a)).a 0 100 := by
  simp only [Mint.call, Mint.alc, Nat.zero_div, Nat.zero_mod]; rfl
theorem mint_cm : Mint.cm (P := par H a) ⟨0, 0, (o0 H a (yv H a)).ow, num 12 0, 100⟩ = (o0 H a (yv H a)).cm := by rw [Mint.cm, mint_call]; rfl
theorem leaves (i) : nleaf [m H a] (ms H a) 101 i = if i = 100 * 2 ^ 15 then wd (o0 H a (yv H a)).cm 0 else z64 := by
  have b : ∀ t < 101, born [m H a] (ms H a) t = if t = 100 then [(o0 H a (yv H a)).cm] else [] := fun t l => by
    have : ¬ 101 = t := by omega
    by_cases c : t = 100
    · subst c; simp [born, ms_eq, m, mint_cm]
    · have : ¬ 100 = t := by omega
      simp [born, ms_eq, m, *]
  show (if i < 101 * 2 ^ 15 then ((born _ _ (i / 2 ^ 15))[i % 2 ^ 15]?).elim z64 (wd · (i / 2 ^ 15 / 2 ^ 15)) else z64) = _
  split_ifs with c d d
  · subst d; rw [b _ (by omega)]; rfl
  · rw [b _ (by omega)]
    split_ifs
    · rw [List.getElem?_eq_none (by simp only [List.length_singleton]; omega)]; rfl
    · rfl
  · omega
  · rfl
theorem mined : (m H a).Ok := ⟨le_rfl, by show 101 < 101 + 4096; omega, one_pos, by show 1 < _; omega, by show 0 < _; omega, le_rfl,
  by show 2 < _; omega, rfl, g2.symm, fun _ _ _ => rfl, by show 101 / 2 ^ 15 + 1 < 2 ^ 10; omega, ⟨256, rfl, ix0.trans_le (Nat.zero_le _)⟩, rfl, rfl⟩
theorem two {p : ℕ → Prop} (h0 : p 0) (h1 : p 1) : ∀ j < 2, p j := fun j l => by interval_cases j <;> assumption
theorem rel : Rel (x H a) 0 (q H a) (pc H a) (w H a) where
  path := two (fun _ => ⟨by show 0 < 2 ^ 12; omega, (way_ok (a := a) (x := z64) 40 0).1,
    (way_ok (a := a) (x := wd (o0 H a (yv H a)).cm 0) 40 0).2.1.trans ((tn_eq leaves 40 0).trans (if_pos (by norm_num))).symm⟩) nofun
  y0 := by rw [show (par H a).ix (x H a).f.l = 0 from ix0]; exact two rfl rfl
  y1 l := (npb l).elim
  dummy := two nofun fun _ => rfl
  read _ _ _ _ _ l := (nix l).elim
  outs := two rfl rfl
  chg := rfl
  fee := one_le_two
  cap := by show 2 ≤ 60; omega
  wlt := by show 60 < _; omega
  vlt := two (by show 100 < _ ∧ 59 < _; omega) (by show 0 < _ ∧ 40 < _; omega)
  last := by show 101 ≤ 200; omega
  lmx := by show 200 < _; omega
  bal := by show ((12345 : ℕ) : ℤ) = ((12345 : ℕ) + (100 : ℕ) + (0 : ℕ) - (40 : ℕ) - (60 : ℕ) - 0) % 2 ^ 64; norm_num
  B := rfl
  B' := by rw [Wit.Bc, show prev (x H a).f.sd.n 0 = 0 from (rfl : prev 2 0 = 0)]; rfl
  po := rfl
  tm := by show 1 < _ ∧ 1 % 2 = 1; omega
  pc := rfl
  shown l := absurd l (Nat.not_succ_le_zero _)
  close _ := rfl
  seat _ := ⟨rfl, rfl⟩
  step := show Step 0 1 1 0 (some 0) from ⟨rfl, rfl, rfl⟩
theorem wrng : (w H a).Rng (f H a) := ⟨two ⟨by show 0 < _ ∧ 0 < 2 ^ 12; omega, (way_ok (a := a) (x := z64) 40 0).1.le, fun _ l => (nix l).elim⟩
  ⟨by show 0 < _ ∧ 0 < 2 ^ 12; omega, Nat.zero_le _, fun _ l => (nix l).elim⟩, by show 1 < _ ∧ 0 < _ ∧ 12345 < _ ∧ 1 < _ ∧ 0 < _ ∧ 4 ≤ 4; omega⟩
theorem tie : Tie (f H a) 0 (q H a) := ⟨two rfl rfl, fun l => (npb l).elim, rfl, by rw [show prev (f H a).sd.n 0 = 0 from (rfl : prev 2 0 = 0)]; rfl, fun _ _ _ => rfl⟩
theorem rngs : ∀ o ∈ claims H a, o.Rng := List.forall_mem_cons.2 ⟨by show 59 < _ ∧ 0 < _; omega, List.forall_mem_singleton.2 (by show 40 < _ ∧ 1 < _; omega)⟩
theorem counts (V : View (par H a)) (c : V.ch = [m H a] ∨ V.ch = []) (l : V.lg = []) (n : V.named ⊆ claims H a) (φ : V.files = []) :
    Tr V.ch ∧ V.Rng (side H a).fm := by
  have t : (side H a).fm.tx (f H a).sd (f H a).parts := ⟨by show 0 < _; omega, by show 2 < _; omega, by show 1 ≤ _; omega, by show 0 < _; omega,
    ⟨g2.symm, List.forall_mem_singleton.2 ((name_lt _).trans (side H a).fm.top)⟩, rfl, rfl, by show 0 < _ ∧ 0 < _; omega,
    List.forall_mem_cons.2 ⟨by show 1 < _; omega, List.forall_mem_singleton.2 (by show 1 < _; omega)⟩⟩
  refine ⟨?_, ?_, l ▸ nofun, fun o h => rngs o (n h), φ ▸ nofun⟩ <;> rcases c with c | c <;> rw [c]
  exacts [⟨.nil, List.forall_mem_singleton.2 fun h => absurd h (lt_irrefl _)⟩, ⟨.nil, nofun⟩, List.forall_mem_singleton.2 t, nofun]
theorem Good.cw (g : Good H a) {C} (s : C ⊆ .vk (a.Fk a.z) :: PayingToy.wide H a (yv H a)) : NC (par H a) ((side H a).fm.only C) := fun b u c v e =>
  have u := (Fm.mem_only _).1 u; have v := (Fm.mem_only _).1 v
  (side H a).enc_inj b c u.2 v.2 (g.wide _ (List.mem_map_of_mem (s u.1)) _ (List.mem_map_of_mem (s v.1)) e)
theorem Good.cs (g : Good H a) {C} (s : C ⊆ PayingToy.short H a (yv H a)) : NoColl (fun c => (par H a).bits ((par H a).h c)) ((side H a).fm.only C) :=
  fun b u c v e => have u := (Fm.mem_only _).1 u; have v := (Fm.mem_only _).1 v
  (side H a).enc_inj b c u.2 v.2 (g.short _ (List.mem_map_of_mem (s u.1)) _ (List.mem_map_of_mem (s v.1)) e)
/-- Equal names come from equal calls. -/
theorem Good.names (g : Good H a) {b c : Cl} (u : b ∈ PayingToy.wide H a (yv H a) ∧ .nm (h H b) ∈ PayingToy.short H a (yv H a) ∧ (side H a).fm.In b)
    (v : c ∈ PayingToy.wide H a (yv H a) ∧ .nm (h H c) ∈ PayingToy.short H a (yv H a) ∧ (side H a).fm.In c) (e : (par H a).name (h H b) = (par H a).name (h H c)) : b = c :=
  (g.cw (List.subset_cons_self _ _)).full ((Fm.mem_only _).2 ⟨u.1, u.2.2⟩) ((Fm.mem_only _).2 ⟨v.1, v.2.2⟩) (Call.nm.inj
    (g.cs (List.Subset.refl _) _ ((Fm.mem_only _).2 ⟨u.2.1, trivial⟩) _ ((Fm.mem_only _).2 ⟨v.2.1, trivial⟩) e))
local notation "ρ" => yv H a
theorem w0 {c} (h : c ∈ wide0 H a ρ) : c ∈ wide H a ρ := List.mem_append_left _ h
theorem s0 {c} (h : c ∈ short0 H a ρ) : c ∈ short H a ρ := List.mem_append_left _ h
theorem ties (q' : ℕ → Ports (Wd 64)) : tieCalls (f H a) q' = (par H a).scalls (f H a).sd (f H a).parts ++ [.bA (f H a).sd.as, .nm (h H (.dm (par H a).k0 0)),
    (par H a).alc (f H a).sd.as 0, .nm (q' 0).B, .nm (q' 0).B', .nm ((q' 0).y0 0), .nm ((q' 0).y0 1), .nm ((q' 0).y1 0), .nm ((q' 0).y1 1)] := by
  rw [tieCalls, show (par H a).ix (f H a).l = 0 from ix0, show groups (f H a).sd.n = 1 from g2]; rfl
theorem nms : ∀ u ∈ [(q H a).B, (q H a).y0 0, (q H a).y0 1, z64], .nm u ∈ short H a ρ := fun u h => s0 (List.mem_cons_of_mem _ (by
  rw [← f, ties]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp only [List.mem_append, List.mem_cons, q, qq, true_or, or_true]))
theorem cl_sub : ∀ o ∈ claims H a, o.wide ⊆ wide H a ρ ∧ o.short ⊆ short H a ρ := by
  simp only [claims, wide, short, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> intro c h <;> simp only [List.mem_append, h, true_or, or_true]
theorem in0 : (.nf (o0 H a ρ).kx (o0 H a ρ).cm 0 : Cl) ∈ wide H a ρ ∧ .nm (h H (.nf (o0 H a ρ).kx (o0 H a ρ).cm 0)) ∈ short H a ρ ∧
    (side H a).fm.In (.nf (o0 H a ρ).kx (o0 H a ρ).cm 0) := ⟨w0 (by simp [wide0]), nms _ (.tail _ (.head _)), by show 0 < _; omega⟩
theorem in1 : (.dm (num 32 10) 0 : Cl) ∈ wide H a ρ ∧ .nm (h H (.dm (num 32 10) 0)) ∈ short H a ρ ∧
    (side H a).fm.In (.dm (num 32 10) 0) := ⟨w0 (by simp [wide0]), nms _ (.tail _ (.tail _ (.head _))), by show 0 < _; omega⟩
theorem slots_eq : slots [m H a] = [⟨101, 0, false, (o0 H a ρ).nf 0, 0⟩, ⟨101, 0, false, (par H a).name (h H (.dm (num 32 10) 0)), 0⟩] := by
  rw [← ix0 (H := H) (a := a), ← pb0 (H := H) (a := a)]; nth_rw 2 3 5 6 [ix0]; rfl
theorem v0 {n} (l : 0 < n) : Valid n [] (ms H a) := ⟨.nil, nofun, nofun, .nil,
  List.forall_mem_singleton.2 ⟨l, by show 0 < _ ∧ 100 < _ ∧ 0 + 100 < 2 ^ 25; omega⟩, List.nodup_singleton _,
  fun _ _ => (Nat.zero_add _).trans_le ((List.length_filter_le _ _).trans (by show 1 ≤ 2 ^ 14 - 1; omega))⟩
theorem v1 (g : Good H a) : Valid 102 [m H a] (ms H a) := ⟨List.pairwise_singleton _ _, List.forall_mem_singleton.2 (Nat.lt_succ_self 101),
  List.forall_mem_singleton.2 mined, by
    rw [slots_eq, List.pairwise_pair, Passes, filed, if_pos era0]
    exact ⟨fun e => (nomatch g.names in0 in1 e.2), fun e => nomatch e.1⟩, (v0 (by omega)).mints, List.nodup_singleton _, fun t _ => by
    have : load [m H a] t ≤ 2 := by rw [load, List.filter_singleton]; cases decide ((m H a).t = t); exacts [Nat.zero_le _, le_rfl]
    have : ((ms H a).filter (·.t + (par H a).mat = t)).length ≤ 1 := List.length_filter_le _ _
    show _ ≤ 2 ^ 14 - 1; omega⟩
theorem empties {δ} (es : List _) (hs : ∀ e ∈ es, e [] = true) : ∀ u : St (par H a) × Trail (par H a), Inv δ u → u.2 = ([], ms H a) →
    let t := (es.map (Op.apply [] [])).foldl (trailStep δ) u; Inv δ t ∧ t.1.len = u.1.len + es.length ∧ t.2 = ([], ms H a) := by
  induction es with
  | nil => exact fun _ I e => ⟨I, rfl, e⟩
  | cons e es ih =>
    intro u I c
    have s := step_ok I [] [] e (by rw [c]; exact v0 (Nat.succ_pos _))
    simp only [List.map_nil, hs e (.head _), if_true, c, Prod.mk.injEq] at s
    obtain ⟨x, y, z⟩ := ih (fun e m => hs e (.tail _ m)) _ (I.step _) s.2
    exact ⟨x, y.trans (by rw [s.1, List.length_cons]; omega), z⟩
theorem trail_start (δ) {e0 es} (h0 : e0 [] = true) (n : es.length = 100) (hs : ∀ e ∈ es, e [] = true) :
    let t := trail δ (start H a e0 es); Inv δ t ∧ t.1.len = 101 ∧ t.2 = ([], ms H a) := by
  have I : Inv δ ((par H a).st0, [], []) := ⟨rep0 δ, nofun⟩
  have s := step_ok I [] (mint H a) e0 (v0 one_pos)
  simp only [List.map_nil, h0, if_true, Prod.mk.injEq] at s
  obtain ⟨x, y, z⟩ := empties es hs _ (I.step _) s.2
  exact ⟨x, y.trans (by rw [s.1, n]; rfl), z⟩
theorem trail_pay (g : Good H a) (δ) {e0 es} (h0 : e0 [] = true) (n : es.length = 100) (hs : ∀ e ∈ es, e [] = true) (e) :
    let t := trail δ (start H a e0 es ++ [.apply [f H a] [] e])
    (t.1.len, t.2) = if e [x H a] then (102, [(m H a, x H a)], ms H a) else (101, [], ms H a) := by
  obtain ⟨I, y, z⟩ := trail_start (H := H) (a := a) δ h0 n hs
  have s := step_ok I [f H a] [] e (by rw [y, z]; exact v1 g)
  rw [y, z] at s
  rw [trail, List.foldl_append]
  exact s
theorem live (g : Good H a) : (claims H a).Nodup ∧ (∀ o ∈ claims H a, Live 102 [m H a] (ms H a) o) ∧
    pool [m H a] (ms H a) = (((claims H a).map (·.v)).sum : ℕ) := by
  refine ⟨List.pairwise_pair.2 fun e => absurd (congrArg (·.v) e) (by show ¬ 59 = 40; omega), fun o c => ⟨0, ⟨101, by omega, era0, ?_⟩, fun i _ l y => ?_⟩,
    show ((100 + 0 : ℕ) : ℤ) - (0 + (1 : ℕ) + 0) = (59 + (40 + 0) : ℕ) by norm_num⟩
  · refine List.mem_append_right _ (List.mem_flatMap.2 ⟨m H a, List.mem_filter.2 ⟨.head _, decide_eq_true rfl⟩, ?_⟩)
    exact List.mem_map_of_mem (f := (·.cm)) c
  · have u := cl_sub o c
    have k : (.nf o.kx o.cm i : Cl) ∈ wide H a ρ ∧ .nm (h H (.nf o.kx o.cm i)) ∈ short H a ρ ∧ (side H a).fm.In (.nf o.kx o.cm i) :=
      ⟨u.1 (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 l))), u.2 (List.mem_map_of_mem (f := fun f => Call.nm (o.y f)) (List.mem_range.2 l)),
        (side H a).fm.eras l⟩
    obtain ⟨s, y, e⟩ := List.mem_map.1 y
    have y := (List.mem_filter.1 y).1
    rw [slots_eq, List.mem_pair] at y
    rcases y with rfl | rfl <;> rw [filed, if_pos era0] at e
    · have G := (side H a).fm
      have := congrArg (·.v) (opening_eq (g.cw (List.subset_cons_self _ _)) (Fm.sub_only _ (Fm.opening _ (by show 100 < _ ∧ 0 < _; omega))
        fun _ y => w0 (by simp only [wide0, List.mem_append, y, true_or, or_true]))
        (Fm.sub_only _ (Fm.opening _ (rngs o c)) fun _ y => u.1 (List.mem_append_left _ y)) (Call.nf.inj (g.names in0 k e)).2.1)
      rcases List.mem_pair.1 c with rfl | rfl
      exacts [absurd this (by show ¬ 100 = 59; omega), absurd this (by show ¬ 100 = 40; omega)]
    · exact nomatch g.names in1 k e
section
variable (V : View (par H a)) (c : V.ch = [m H a] ∨ V.ch = []) (s : V.ms = ms H a) (l : V.lg = []) (n : V.named ⊆ claims H a) (φ : V.files = [])
include c s l n
theorem short_sub (p : ∀ z ∈ V.items, ∀ u ∈ [(z.2 0).B, (z.2 0).B', (z.2 0).y0 0, (z.2 0).y0 1, (z.2 0).y1 0, (z.2 0).y1 1],
    u ∈ [(q H a).B, (q H a).y0 0, (q H a).y0 1, z64]) : V.short ⊆ short H a ρ := by
  rw [View.short, s, l]
  refine List.append_subset.2 ⟨List.append_subset.2 ⟨List.append_subset.2 ⟨fun b y => ?_, fun b y => ?_⟩, List.nil_subset _⟩, fun b y => ?_⟩
  · obtain ⟨z, y, t⟩ := List.mem_flatMap.1 y
    have e : z.1 = m H a := by
      have : z.1 ∈ V.ch := List.mem_map_of_mem y
      rcases c with c | c <;> rw [c] at this
      exacts [List.mem_singleton.1 this, nomatch this]
    have k := fun u t => nms u (p z y u t)
    rw [e, show (m H a).f = f H a from rfl, ties] at t
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at t k
    have o : ∀ {b}, b ∈ tieCalls (f H a) (fun _ => q H a) → b ∈ short H a ρ := fun y => s0 (.tail _ y)
    rw [ties] at o
    rcases t with t | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    iterate 4 exact o (by simp only [List.mem_append, List.mem_cons, true_or, or_true, *])
    all_goals simp only [k]
  · rw [ms_eq, List.map_singleton, List.mem_singleton, Mint.alc, Nat.zero_div] at y; exact s0 (y ▸ .head _)
  · obtain ⟨o, y, t⟩ := List.mem_flatMap.1 y; exact (cl_sub o (n y)).2 t
include φ
theorem all_sub (ws : List (View.Ring (par H a))) (r : ∀ r ∈ ws, (r 0).2 = w H a) : V.all ws ⊆ .vk (a.Fk a.z) :: wide H a ρ := by
  have e : ∀ z ∈ V.ch, z = m H a ∧ V.ch = [m H a] := fun z y => by
    rcases c with c | c <;> rw [c] at y
    exacts [⟨List.mem_singleton.1 y, c⟩, nomatch y]
  rw [View.all, View.wide, s, l, φ]
  refine List.append_subset.2 ⟨List.append_subset.2 ⟨List.append_subset.2 ⟨List.append_subset.2 ⟨List.append_subset.2
    ⟨fun b y => .tail _ (w0 ?_), fun b y => .tail _ (w0 ?_)⟩, List.nil_subset _⟩, List.nil_subset _⟩, fun b y => .tail _ ?_⟩, fun b y => ?_⟩
  · obtain ⟨z, y, t⟩ := List.mem_flatMap.1 y
    rw [(e z y).1, (e z y).2, vcalls, show (par H a).ix (m H a).f.l = 0 from ix0, show (m H a).f.sd.n / 2 = 1 from (by norm_num : 2 / 2 = 1)] at t
    refine List.mem_append.2 ((List.mem_append.1 t).imp (fun t => tc_sub leaves 40 0 t) fun t => List.mem_append_left _ ?_)
    rcases List.mem_pair.1 t with rfl | rfl
    exacts [.head _, .tail _ (.head _)]
  · rw [(List.mem_singleton.1 y).trans mint_call]
    have : (.cm (o0 H a ρ).ow (o0 H a ρ).a 0 100 : Cl) ∈ (o0 H a ρ).calls := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
    simp only [wide0, List.mem_append, this, true_or, or_true]
  · obtain ⟨o, y, t⟩ := List.mem_flatMap.1 y; exact (cl_sub o (n y)).1 t
  · obtain ⟨z, y, t⟩ := List.mem_flatMap.1 y
    rw [(e _ (List.of_mem_zip y).1).1, show groups (m H a).f.sd.n = 1 from g2, List.range_one, List.flatMap_singleton, r _ (List.of_mem_zip y).2] at t
    have k : (w H a).calls (m H a).f 0 = ([.B (num 32 8) 12345 1 0 (h H (.Dk (plan H a ρ).D2 (kd H a ρ))) 2 0, .Dk (plan H a ρ).D2 (kd H a ρ), .po (rt H a ρ) z64 1,
        .kd ρ z64, .vk (a.Fk a.z)] ++ (par H a).pcalls 2 0 (h H (.kd ρ z64)) (sp H)) ++ (plan H a ρ).calls ++ (((o0 H a ρ).calls ++
        [.nf (o0 H a ρ).kx (o0 H a ρ).cm 0, .nf (o0 H a ρ).kx (o0 H a ρ).cm 1, .cm (oc H a ρ).ow (oc H a ρ).a 0 59] ++
        (par H a).pcalls 0 0 (wd (o0 H a ρ).cm 0) (way H (100 * 2 ^ 15) 0 40) ++ []) ++ (((ww H a ρ (num 48 0)).op 1).calls ++
        [.dm (num 32 10) 0, .dm (num 32 10) 1, .cm (op H a ρ).ow (op H a ρ).a 1 40])) := by
      rw [Wit.calls, Wit.seatCalls, Wit.Bc, show prev (m H a).f.sd.n 0 = 0 from (rfl : prev 2 0 = 0), show List.range 2 = [0, 1] from rfl,
        List.flatMap_cons, List.flatMap_cons, Wit.inCalls, Wit.inCalls, show (par H a).ix (m H a).f.l = 0 from ix0]
      rfl
    have p1 : (.B (num 32 8) 12345 1 0 (h H (.Dk (plan H a ρ).D2 (kd H a ρ))) 2 0 : Cl) ∈ (plan H a ρ).calls := .head _
    have p2 : (.Dk (plan H a ρ).D2 (kd H a ρ) : Cl) ∈ (plan H a ρ).calls := .tail _ (.head _)
    have p3 : (.cm (oc H a ρ).ow (oc H a ρ).a 0 59 : Cl) ∈ (oc H a ρ).calls := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
    have p4 : (.cm (op H a ρ).ow (op H a ρ).a 1 40 : Cl) ∈ (op H a ρ).calls := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
    have p5 := @(way_ok (H := H) (a := a) (p := 100 * 2 ^ 15) (x := wd (o0 H a ρ).cm 0) 40 0).2.2 b
    rw [k] at t
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at t
    rcases t with rfl | rfl | rfl | rfl | rfl | t | t | t | rfl | rfl | rfl | t | t | rfl | rfl | rfl
    case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inl => exact .tail _ (w0 (List.mem_append_left _ (p5 t)))
    all_goals simp only [wide, wide0, List.mem_append, List.mem_cons, true_or, or_true, *]
end
end PayingToy
