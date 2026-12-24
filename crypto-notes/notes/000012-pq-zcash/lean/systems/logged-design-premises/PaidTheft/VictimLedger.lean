import PaidTheft.SameRequest
import PayingToy.HonestBodiesPass
/-! The toy payment as a spend of a named note under a filed policy that holds any word Y. The toy function is constant on the calls vk, so one note serves all Y. -/
set_option exponentiation.threshold 2000
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace PayingToy
open WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.Frame TapeTheorems
variable {L : Type} [Field L]
/-- For each word Y: a policy with the one key Y, a witness seated on Y; the note that the payment spends; no pair among the finders' calls. -/
structure Victim {V : Side L} (D : Led V) where
  r : V.par.Req
  ok : r.Ok
  sd : r.sd = D.f.sd
  w : Wd 48 → V.par.Wit
  rel : ∀ Y, Rel D.x 0 D.q (V.par.Lk D.k Y) (w Y)
  rng : ∀ Y, (w Y).Rng D.f
  seat : ∀ Y, (w Y).seat.Y = Y ∧ (w Y).seat.k = D.k
  six : ∀ Y, GroupKit.six V D.x 0 (w Y) = GroupKit.six V D.x 0 D.w
  note : V.par.Opening
  file : Wd 48 → V.par.File
  held : ∀ Y, (file Y).t = 1 ∧ (file Y).N = 1 ∧ (file Y).Y 0 = Y ∧ (file Y).raw 0 = none ∧ (file Y).kd = note.kd
  spent : Shows D.f 0 note ∧ 0 < note.v ∧ (minted (P := V.par) 0 D.mint).map (·.cm) = [note.cm]
  wide0 : ∀ Y, ∀ lg : Log V.par, (∀ z ∈ lg, z.2 = r) → NoColl (fun c => V.par.cut (V.par.h c)) (V.fm.only (View.all ⟨101, [], minted 0 D.mint, lg, D.claims ++ [note], [file Y]⟩ []))
  short0 : ∀ Y, ∀ lg : Log V.par, (∀ z ∈ lg, z.2 = r) → NoColl (fun c => V.par.bits (V.par.h c)) (V.fm.only (View.short ⟨101, [], minted 0 D.mint, lg, D.claims ++ [note], [file Y]⟩))
  wide1 : ∀ Y, ∀ lg : Log V.par, (∀ z ∈ lg, z.2 = r) → NoColl (fun c => V.par.cut (V.par.h c))
    (V.fm.only (View.all ⟨102, [(⟨101, D.f⟩, fun _ => D.q)], minted 0 D.mint, lg, D.claims ++ [note], [file Y]⟩ [fun _ => (0, w Y)]))
  short1 : ∀ Y, ∀ lg : Log V.par, (∀ z ∈ lg, z.2 = r) → NoColl (fun c => V.par.bits (V.par.h c))
    (V.fm.only (View.short ⟨102, [(⟨101, D.f⟩, fun _ => D.q)], minted 0 D.mint, lg, D.claims ++ [note], [file Y]⟩))
section
variable (H : Str → Wd 64) (a : Lnk L)
def lc (y : Wd 64) (p : ℕ) : Cl := if p < 1 then .kd y z64 else .pp p
/-- The calls of the policy's tree. -/
noncomputable def extra (y : Wd 64) : List Cl := (par H a).tcalls 2 (fun p => h H (lc y p)) 4 0 ++ (List.range 16).map (lc y)
def pol (Y : Wd 48) : (par H a).File := ⟨1, 1, fun _ => Y, fun _ => z64, z64, fun _ => none⟩
noncomputable def wide3 (y : Wd 64) : List Cl := extra H a y ++ wide H a y ++ (o0 H a y).wide
noncomputable def short3 (y : Wd 64) : List Cl := short H a y ++ (o0 H a y).short
end
def chk3 (l : List Cl) (g : ℕ → ℕ) (c d e : Cl) : Bool := force (key (str c)) fun x => force (key (str d)) fun y => force (key (str e)) fun z =>
  strict (l.map (fun c => key (str c)) ++ (fam g x ++ (fam g y ++ fam g z))) [] (apart 10)
set_option maxRecDepth 100000 in
theorem c3 : chk3 (extra toyH a0 (num 64 0) ++ wide0 toyH a0 (num 64 0)) id (n0 (oc toyH a0 (num 64 0))) (n0 (op toyH a0 (num 64 0))) (n0 (o0 toyH a0 (num 64 0))) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem c4 : chk3 (short0 toyH a0 (num 64 0)) gn (n0 (oc toyH a0 (num 64 0))) (n0 (op toyH a0 (num 64 0))) (n0 (o0 toyH a0 (num 64 0))) = true := by
  decide +kernel
theorem chk3_ok {l g c d e} (h : chk3 l g c d e = true) {C : List Cl}
    (s : ∀ b ∈ C, b ∈ l ∨ key (str b) ∈ fam g (key (str c)) ∨ key (str b) ∈ fam g (key (str d)) ∨ key (str b) ∈ fam g (key (str e))) :
    ∀ u ∈ C.map str, mix (key u) ≠ 0 ∧ ∀ v ∈ C.map str, mix (key u) = mix (key v) → u = v := by
  rw [chk3, force_eq, force_eq, force_eq, strict_eq] at h
  have k : ∀ u ∈ C.map str, (key u, mix (key u)) ∈ _ := List.forall_mem_map.2 fun b m => List.mem_append_left [] (List.mem_reverse.2
    (List.mem_map_of_mem (f := fun a => (a, mix a)) (List.mem_append.2 ((s b m).imp (List.mem_map_of_mem (f := fun c => key (str c)))
      fun x => List.mem_append.2 (x.imp_right List.mem_append.2)))))
  exact fun u m => (apart_ok _ _ h _ (k u m)).imp_right fun z v n e => key_inj (z _ (k v n) e)
variable (H : Str → Wd 64) (a : Lnk L) (hH : ∀ s, H s = toyH s)
theorem same3 (y) : extra H a y = extra H a0 y ∧ n0 (o0 H a y) = n0 (o0 H a0 y) := ⟨rfl, rfl⟩
include hH
theorem hvk (Y) : h H (.vk Y) = num 64 0 := (hH _).trans (congrArg (num 64) (mix_vk _))
theorem good3 (c0 : chk3 (extra H a0 (num 64 0) ++ wide0 H a0 (num 64 0)) id (n0 (oc H a0 (num 64 0))) (n0 (op H a0 (num 64 0))) (n0 (o0 H a0 (num 64 0))) = true)
    (c1 : chk3 (short0 H a0 (num 64 0)) gn (n0 (oc H a0 (num 64 0))) (n0 (op H a0 (num 64 0))) (n0 (o0 H a0 (num 64 0))) = true) (Y) :
    NoColl (fun s => (par H a).cut (H s)) ((.vk Y :: wide3 H a (yv H a)).map str) ∧ NoColl (fun s => (par H a).bits (H s)) ((short3 H a (yv H a)).map str) := by
  have y : yv H a = num 64 0 := hvk H hH _
  obtain ⟨e0, e1, e2, e3⟩ := same H a (num 64 0)
  obtain ⟨e4, e5⟩ := same3 H a (num 64 0)
  rw [← e0, ← e2, ← e3, ← e4, ← e5, ← y] at c0
  rw [← e1, ← e2, ← e3, ← e5, ← y] at c1
  have w := chk3_ok c0 (C := wide3 H a (yv H a)) fun b m => by
    simp only [wide3, wide, Opening.wide, List.mem_append, List.mem_map] at m
    rcases m with (m | m | (m | ⟨f, l, rfl⟩) | m | ⟨f, l, rfl⟩) | m | ⟨f, l, rfl⟩
    exacts [.inl (List.mem_append_left _ m), .inl (List.mem_append_right _ m), .inl (by simp only [wide0, List.mem_append, m, true_or, or_true]),
      .inr (.inl (fam_nf _ _ _ id l)), .inl (by simp only [wide0, List.mem_append, m, or_true]), .inr (.inr (.inl (fam_nf _ _ _ id l))),
      .inl (by simp only [wide0, List.mem_append, m, true_or, or_true]), .inr (.inr (.inr (fam_nf _ _ _ id l)))]
  have k : ∀ (o : (par H a).Opening) f, key (str (.nm (o.y f))) = gn (key (str (.nf o.kx o.cm f))) := fun o f =>
    (congrArg (fun y => key (str (.nm y))) (hH _)).trans (key_nm _)
  have s := chk3_ok c1 (C := short3 H a (yv H a)) fun b m => by
    simp only [short3, short, Opening.short, List.mem_append, List.mem_map] at m
    rcases m with (m | ⟨f, l, rfl⟩ | ⟨f, l, rfl⟩) | ⟨f, l, rfl⟩
    · exact .inl m
    · rw [k]; exact .inr (.inl (fam_nf _ _ _ gn l))
    · rw [k]; exact .inr (.inr (.inl (fam_nf _ _ _ gn l)))
    · rw [k]; exact .inr (.inr (.inr (fam_nf _ _ _ gn l)))
  refine ⟨fun u m v n e => ?_, fun u m v n e => ?_⟩ <;> simp only [hH] at e
  · have e := cut_eq H a e
    rcases List.mem_cons.1 m with rfl | m <;> rcases List.mem_cons.1 n with rfl | n
    exacts [rfl, absurd (e.symm.trans (mix_vk _)) (w v n).1, absurd (e.trans (mix_vk _)) (w u m).1, (w u m).2 v n e]
  · exact (s u m).2 v n (bits_eq H a e)
theorem pol_lc (Y) : (pol H a Y).lc = lc (yv H a) := funext fun p => by
  rw [File.lc, lc, show yv H a = h H (.vk Y) from (hvk H hH _).trans (hvk H hH _).symm]; rfl
theorem pol_lf (Y) : (pol H a Y).lf = fun p => h H (lc (yv H a) p) := funext fun p => by rw [← pol_lc H a hH Y]; rfl
theorem pol_rt (Y) : (pol H a Y).rt = rt H a (yv H a) := by rw [File.rt, pol_lf H a hH]; rfl
theorem pol_sub (Y) : (pol H a Y).calls ⊆ .vk Y :: wide3 H a (yv H a) := fun c m => by
  rw [File.calls, pol_rt H a hH, pol_lf H a hH, pol_lc H a hH] at m
  rcases List.mem_cons.1 m with rfl | m
  · exact .tail _ (List.mem_append_left _ (List.mem_append_right _ (w0 (by simp [wide0, pol]))))
  rcases List.mem_append.1 m with m | m
  · exact .tail _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ m)))
  obtain ⟨p, u, v⟩ := List.mem_flatMap.1 m
  rcases List.mem_pair.1 v with rfl | rfl
  exacts [.tail _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem u)))), .head _]
theorem relY (Y) : Rel (x H a) 0 (q H a) ((par H a).Lk a.k Y) (ww H a (yv H a) Y) :=
  { rel (H := H) (a := a) with
    pc := rfl
    seat := fun _ => ⟨rfl, by
      show (par H a).climb 2 0 (h H (.kd (h H (.vk Y)) z64)) (sp H) = rt H a (yv H a)
      rw [show yv H a = h H (.vk Y) from (hvk H hH _).trans (hvk H hH _).symm]; rfl⟩ }
theorem wit_sub (Y) : (ww H a (yv H a) Y).calls (f H a) 0 ⊆ .vk Y :: wide H a (yv H a) := fun b t => by
  have k : (ww H a (yv H a) Y).calls (m H a).f 0 = ([.B (num 32 8) 12345 1 0 (h H (.Dk (plan H a (yv H a)).D2 (kd H a (yv H a)))) 2 0, .Dk (plan H a (yv H a)).D2 (kd H a (yv H a)),
      .po (rt H a (yv H a)) z64 1, .kd (h H (.vk Y)) z64, .vk Y] ++ (par H a).pcalls 2 0 (h H (.kd (h H (.vk Y)) z64)) (sp H)) ++ (plan H a (yv H a)).calls ++ (((o0 H a (yv H a)).calls ++
      [.nf (o0 H a (yv H a)).kx (o0 H a (yv H a)).cm 0, .nf (o0 H a (yv H a)).kx (o0 H a (yv H a)).cm 1, .cm (oc H a (yv H a)).ow (oc H a (yv H a)).a 0 59] ++
      (par H a).pcalls 0 0 (wd (o0 H a (yv H a)).cm 0) (way H (100 * 2 ^ 15) 0 40) ++ []) ++ (((ww H a (yv H a) (num 48 0)).op 1).calls ++
      [.dm (num 32 10) 0, .dm (num 32 10) 1, .cm (op H a (yv H a)).ow (op H a (yv H a)).a 1 40])) := by
    rw [Wit.calls, Wit.seatCalls, Wit.Bc, show prev (m H a).f.sd.n 0 = 0 from (rfl : prev 2 0 = 0), show List.range 2 = [0, 1] from rfl,
      List.flatMap_cons, List.flatMap_cons, Wit.inCalls, Wit.inCalls, show (par H a).ix (m H a).f.l = 0 from ix0]
    rfl
  rw [show h H (.vk Y) = yv H a from (hvk H hH _).trans (hvk H hH _).symm] at k
  have p1 : (.B (num 32 8) 12345 1 0 (h H (.Dk (plan H a (yv H a)).D2 (kd H a (yv H a)))) 2 0 : Cl) ∈ (plan H a (yv H a)).calls := .head _
  have p2 : (.Dk (plan H a (yv H a)).D2 (kd H a (yv H a)) : Cl) ∈ (plan H a (yv H a)).calls := .tail _ (.head _)
  have p3 : (.cm (oc H a (yv H a)).ow (oc H a (yv H a)).a 0 59 : Cl) ∈ (oc H a (yv H a)).calls := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  have p4 : (.cm (op H a (yv H a)).ow (op H a (yv H a)).a 1 40 : Cl) ∈ (op H a (yv H a)).calls := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  have p5 := @(way_ok (H := H) (a := a) (p := 100 * 2 ^ 15) (x := wd (o0 H a (yv H a)).cm 0) 40 0).2.2 b
  replace t := k ▸ (t : b ∈ (ww H a (yv H a) Y).calls (m H a).f 0)
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at t
  rcases t with rfl | rfl | rfl | rfl | rfl | t | t | t | rfl | rfl | rfl | t | t | rfl | rfl | rfl
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inl => exact .tail _ (w0 (List.mem_append_left _ (p5 t)))
  all_goals simp only [wide, wide0, List.mem_append, List.mem_cons, true_or, or_true, *]
omit hH
theorem nc_cut {C D : List Cl} (g : NoColl (fun s => (par H a).cut (H s)) (D.map str)) (s : C ⊆ D) : NC (par H a) ((side H a).fm.only C) := fun b u c v e =>
  have u := (Fm.mem_only _).1 u; have v := (Fm.mem_only _).1 v
  (side H a).enc_inj b c u.2 v.2 (g _ (List.mem_map_of_mem (s u.1)) _ (List.mem_map_of_mem (s v.1)) e)
theorem nc_bits {C D : List Cl} (g : NoColl (fun s => (par H a).bits (H s)) (D.map str)) (s : C ⊆ D) :
    NoColl (fun c => (par H a).bits ((par H a).h c)) ((side H a).fm.only C) := fun b u c v e =>
  have u := (Fm.mem_only _).1 u; have v := (Fm.mem_only _).1 v
  (side H a).enc_inj b c u.2 v.2 (g _ (List.mem_map_of_mem (s u.1)) _ (List.mem_map_of_mem (s v.1)) e)
theorem short_more (n it ms lg φ) (l : ∀ z ∈ lg, z.2 = rq H a) (s : View.short (P := par H a) ⟨n, it, ms, [], claims H a ++ [], []⟩ ⊆ short H a (yv H a)) :
    View.short (P := par H a) ⟨n, it, ms, lg, claims H a ++ [o0 H a (yv H a)], φ⟩ ⊆ short3 H a (yv H a) := by
  refine short_lg _ l ?_ (List.subset_append_of_subset_left _ (rq_short H a))
  simp only [View.short, List.append_subset, List.flatMap_append, List.flatMap_singleton] at s ⊢
  exact ⟨s.1.imp (And.imp (List.subset_append_of_subset_left _) (List.subset_append_of_subset_left _)) (List.subset_append_of_subset_left _),
    List.subset_append_of_subset_left _ s.2.1, List.subset_append_right _ _⟩
include hH
theorem wide_more (Y n it ms lg) (l : ∀ z ∈ lg, z.2 = rq H a) (s : View.wide (P := par H a) ⟨n, it, ms, [], claims H a ++ [], []⟩ ⊆ wide H a (yv H a)) :
    View.wide (P := par H a) ⟨n, it, ms, lg, claims H a ++ [o0 H a (yv H a)], [pol H a Y]⟩ ⊆ .vk Y :: wide3 H a (yv H a) := by
  have u : ∀ {C}, C ⊆ wide H a (yv H a) → C ⊆ .vk Y :: wide3 H a (yv H a) := fun h _ m => .tail _ (List.mem_append_left _ (List.mem_append_right _ (h m)))
  simp only [View.wide, View.ch, List.append_subset, List.flatMap_append, List.flatMap_singleton] at s ⊢
  refine ⟨⟨⟨⟨u s.1.1.1.1, u s.1.1.1.2⟩, fun c m => ?_⟩, pol_sub H a hH Y⟩, u s.2.1, fun _ m => .tail _ (List.mem_append_right _ m)⟩
  obtain ⟨z, x, v⟩ := List.mem_flatMap.1 m
  have : c ∈ (plan H a (yv H a)).calls := by simpa only [l z x, Req.wide, rq_g, List.range_one, List.flatMap_singleton, rq_plan] using v
  exact u (C := [c]) (List.cons_subset.2 ⟨w0 (by simp only [wide0, List.mem_append, this, true_or, or_true]), List.nil_subset _⟩) (.head _)
omit hH
theorem wide_sub (V : View (par H a)) (c : V.ch = [m H a] ∨ V.ch = []) (s : V.ms = ms H a) (l : V.lg = []) (n : V.named ⊆ claims H a) (φ : V.files = []) :
    V.wide ⊆ wide H a (yv H a) := by
  have e : ∀ z ∈ V.ch, z = m H a ∧ V.ch = [m H a] := fun z y => by
    rcases c with c | c <;> rw [c] at y
    exacts [⟨List.mem_singleton.1 y, c⟩, nomatch y]
  rw [View.wide, s, l, φ]
  refine List.append_subset.2 ⟨List.append_subset.2 ⟨List.append_subset.2 ⟨List.append_subset.2
    ⟨fun b y => w0 ?_, fun b y => w0 ?_⟩, List.nil_subset _⟩, List.nil_subset _⟩, fun b y => ?_⟩
  · obtain ⟨z, y, t⟩ := List.mem_flatMap.1 y
    rw [(e z y).1, (e z y).2, vcalls, show (par H a).ix (m H a).f.l = 0 from ix0, show (m H a).f.sd.n / 2 = 1 from (by norm_num : 2 / 2 = 1)] at t
    refine List.mem_append.2 ((List.mem_append.1 t).imp (fun t => tc_sub leaves 40 0 t) fun t => List.mem_append_left _ ?_)
    rcases List.mem_pair.1 t with rfl | rfl
    exacts [.head _, .tail _ (.head _)]
  · rw [(List.mem_singleton.1 y).trans mint_call]
    have : (.cm (o0 H a (yv H a)).ow (o0 H a (yv H a)).a 0 100 : Cl) ∈ (o0 H a (yv H a)).calls := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
    simp only [wide0, List.mem_append, this, true_or, or_true]
  · obtain ⟨o, y, t⟩ := List.mem_flatMap.1 y; exact (cl_sub o (n y)).1 t
noncomputable def victim' (hH : ∀ s, H s = toyH s) (g : Good H a) (δ : ℕ) (gd : ∀ Y, NoColl (fun s => (par H a).cut (H s)) ((.vk Y :: wide3 H a (yv H a)).map str) ∧
    NoColl (fun s => (par H a).bits (H s)) ((short3 H a (yv H a)).map str)) : Victim (led g δ) where
  r := rq H a
  ok := rq_ok H a
  sd := rq_sd H a
  w := ww H a (yv H a)
  rel := relY H a hH
  rng _ := ⟨(wrng (H := H) (a := a)).ins, (wrng (H := H) (a := a)).nums⟩
  seat _ := ⟨rfl, rfl⟩
  six _ := rfl
  note := o0 H a (yv H a)
  file := pol H a
  held Y := ⟨rfl, rfl, rfl, rfl, by rw [File.kd, pol_rt H a hH]; rfl⟩
  spent := ⟨⟨two_pos, 0, by show 0 < 2 ^ 10; omega, .inl rfl⟩, by show 0 < 100; omega, congrArg (· :: []) mint_cm⟩
  wide0 Y _ l := nc_cut H a (gd Y).1 (List.append_subset.2 ⟨wide_more H a hH Y _ _ _ _ l (wide_sub H a _ (.inr rfl) rfl rfl nil_sub rfl), List.nil_subset _⟩)
  short0 Y _ l := nc_bits H a (gd Y).2 (short_more H a _ _ _ _ _ l (short_sub _ (.inr rfl) rfl rfl nil_sub nofun))
  wide1 Y _ l := nc_cut H a (gd Y).1 (List.append_subset.2 ⟨wide_more H a hH Y _ _ _ _ l (wide_sub H a _ (.inl rfl) rfl rfl nil_sub rfl), fun c u => by
    have : c ∈ (ww H a (yv H a) Y).calls (led g δ).f 0 := by
      simpa only [View.ch, List.map_singleton, List.zip_cons_cons, List.zip_nil_right, List.flatMap_singleton, show groups (led g δ).f.sd.n = 1 from g2, List.range_one] using u
    exact (List.mem_cons.1 (wit_sub H a hH Y this)).elim (· ▸ .head _) fun u => .tail _ (List.mem_append_left _ (List.mem_append_right _ u))⟩)
  short1 Y _ l := nc_bits H a (gd Y).2 (short_more H a _ _ _ _ _ l (short_sub _ (.inl rfl) rfl rfl nil_sub (List.forall_mem_singleton.2 (by simp [led, q, qq]))))
noncomputable def victim (δ : ℕ) : Victim (led (good a) δ) := victim' toyH a (fun _ => rfl) (good a) δ (good3 toyH a (fun _ => rfl) c3 c4)
end PayingToy
