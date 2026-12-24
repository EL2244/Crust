import TowerProofs.Blake3EndStatement
import TowerProofs.ExportSemantics
/-! The fingerprint lemma in the database: the coin gam reads the list, all items and all bits through the log. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace TowerProofs.BlakeCipher
open TowerField Rows
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
variable {π : Par}
def cvI (d : Leaf.Dg) : D := ⟨d.a, d.b, d.c, d.d⟩
abbrev RD (π : Par) := RP (links π).mode
def AllD (π : Par) (t : ℕ) (s : List In) : Prop := ∀ z ∈ s, srt π z.ct = .dig t
noncomputable def lookD {α : Type} (t : ℕ) (d : D) (k : List D → RD π α) : RD π α :=
  .look (.inl (.dig t)) d fun s _ => if AllD π t s then k (halves s) else .fail
noncomputable def each {β γ : Type} (f : β → RD π γ) : List β → RD π (List γ)
  | [] => .ret []
  | d :: l => (f d).bind fun a => (each f l).bind fun b => .ret (a :: b)
noncomputable def rdCut (π : Par) (A : Auto) : ℕ → A.St → D → RD π (List Leaf.Dg)
  | 0, _, _ => .fail
  | n + 1, κ, cd => lookD (A.t κ) cd fun hs => (each (fun p => (hs[p.2]?.map (rdCut π A n p.1)).getD .fail) (A.ch κ (gd (hs.flatMap D.l)))).bind fun mss => .ret (A.cmb κ (gd (hs.flatMap D.l)) mss)
theorem lookD_gd {α : Type} {t d} {k : List D → RD π α} {K} (h : K (.inl (.dig t)) d) (g : ∀ hs K', (∀ u ≠ t, ∀ x ∈ hs, K' (.inl (.dig u)) x) → (k hs).Gd (fun _ _ => True) K') :
    (lookD t d k).Gd (fun _ _ => True) K := ⟨h, fun s _ => by
  show RP.Gd _ (if _ then _ else _) _
  split_ifs with a
  · refine g _ _ fun u n x m => .inr ?_
    obtain ⟨z, mz, m⟩ := List.mem_flatMap.mp m
    exact ⟨z, mz, by simpa [Sig.W, a z mz, names, n.symm] using m⟩
  · trivial⟩
theorem each_gd {β γ : Type} {f : β → RD π γ} : ∀ l K, (∀ d ∈ l, ∀ K' : (sig π).C → D → Prop, (∀ c x, K c x → K' c x) → (f d).Gd (fun _ _ => True) K') → (each f l).Gd (fun _ _ => True) K
  | [], _, _ => trivial
  | d :: l, K, h => (RP.gd_bind _ _ _).mpr ((h d (.head _) K fun _ _ => id).mono fun K' _ s _ => (RP.gd_bind _ _ _).mpr
      ((each_gd l K' fun x m K'' t => h x (.tail _ m) K'' fun c y k => t c y (s c y k)).mono fun _ _ _ _ => trivial))
variable (H : HP π) (c : Cfg) (A : Auto)
def Nm (t : ℕ) : Prop := ∃ u, H.dn (c.nm t) = some u ∧ srt π ⟨0xBB67AE856A09E667#64, 0xA54FF53A3C6EF372#64, u, 0x1B00000040#64⟩ = .dig t
structure Fit : Prop where
  nm : Nm H c 768 ∧ ∀ κ, Nm H c (A.t κ)
  ln : H.dn c.ln = none
  cm : Nm H c 512
  top : ∀ κ ∈ A.tops, A.t κ ≠ 768 ∧ A.sz κ ≤ c.N
variable {H c A}
theorem rdCut_gd (o : A.OK) : ∀ n κ d K, K (.inl (.dig (A.t κ))) d → (rdCut π A n κ d).Gd (fun _ _ => True) K
  | 0, _, _, _, _ => trivial
  | n + 1, κ, _, _, h => lookD_gd h fun hs _ k => (RP.gd_bind _ _ _).mpr ((each_gd _ _ fun p m K' s => by
      cases e : hs[p.2]? with
      | none => trivial
      | some d => exact rdCut_gd o n _ _ _ (s _ _ (k _ (o.ch κ _ p m).2 d (List.mem_of_getElem? e)))).mono fun _ _ _ _ => trivial)
noncomputable def rdL (π : Par) (d : D) : RD π (List K) := .look (.inl .fin) d fun s _ => .ret (words s)
/-- the list under h and the live items under d differ and have one fingerprint at g -/
def FB (π : Par) (c : Cfg) (A : Auto) (B : Log In (Cell π)) (h d g : D) : Prop := ∃ p ∈ A.tops, ∃ L ms,
  (rdL π h).Reads B (flat L) ∧ (rdCut π A (A.ht p + 1) p d).Reads B ms ∧ L.length ≤ c.N ∧ ms.length ≤ c.N ∧ ¬ L.Perm ms ∧ c.fp (cvD g) L = c.fp (cvD g) ms
def Extra (π : Par) (c : Cfg) (A : Auto) (B : Log In (Cell π)) (e : In × Cell π) : Prop := ¬ (sig π).Col B ∧ srt π e.1.ct = .dig 768 ∧ ∃ z s, (links π).Den B (z :: s) e.1 ∧ FB π c A B z.m0 z.m1 (e.2.1 0).lo
theorem fp_density {B} (hc : ¬ (sig π).Col B) (u v) : (#{y : Cell π | FB π c A B u v (y.1 0).lo} : ℝ) ≤ (#A.tops * c.N) / 2 ^ 256 * Fintype.card (Cell π) := by
  have : ∀ p : A.St, ∃ S : Finset D, #S ≤ c.N ∧ ∀ d L ms, (rdL π u).Reads B (flat L) → (rdCut π A (A.ht p + 1) p v).Reads B ms → L.length ≤ c.N → ms.length ≤ c.N →
      ¬ L.Perm ms → c.fp (cvD d) L = c.fp (cvD d) ms → d ∈ S := fun p => by
    by_cases ex : ∃ L ms, (rdL π u).Reads B (flat L) ∧ (rdCut π A (A.ht p + 1) p v).Reads B ms ∧ L.length ≤ c.N ∧ ms.length ≤ c.N ∧ ¬ L.Perm ms
    · obtain ⟨L, ms, a1, a2, a3, a4, a5⟩ := ex
      obtain ⟨S, s1, s2⟩ := Cfg.fp_roots (a := L.map c.φ) (b := ms.map c.φ) fun k => a5 ((List.map_perm_map_iff c.φ_inj).mp k)
      refine ⟨univ.filter fun d => c.φ (cvD d) ∈ S, (card_le_card_of_injOn (fun d => c.φ (cvD d)) (fun d m => (mf.mp m).2) fun d _ d' _ e => congrArg cvI (c.φ_inj e)).trans (s1.trans (by simp [a3, a4])),
        fun d L' ms' b1 b2 _ _ _ e => mf.mpr ⟨mem_univ _, s2 _ ?_⟩⟩
      cases flat_inj (a1.uniq hc b1)
      cases a2.uniq hc b2
      simpa [Cfg.fp, Function.comp_def] using e
    · exact ⟨∅, Nat.zero_le _, fun _ L ms a b c d e _ => (ex ⟨L, ms, a, b, c, d, e⟩).elim⟩
  choose S s1 s2 using this
  refine le_trans (Fmt.card_mono fun y hy => ?_) ((fst_density π _ (by convert low_density (A.tops.biUnion S))).trans ?_)
  · obtain ⟨p, m, L, ms, a1, a2, a3, a4, a5, a6⟩ := hy
    exact mem_biUnion.mpr ⟨p, m, s2 p _ L ms a1 a2 a3 a4 a5 a6⟩
  · have : (#(A.tops.biUnion S) : ℝ) ≤ #A.tops * c.N := by exact_mod_cast card_biUnion_le_card_mul _ _ _ fun p _ => s1 p
    gcongr
theorem extra_cl {B e} (h : Extra π c A B e) : (srt π e.1.ct).cl ≠ none := by rw [h.2.1]; nofun
theorem extra_density (B x0) : (#{y | Extra π c A B (x0, y)} : ℝ) ≤ (#A.tops * c.N) / 2 ^ 256 * Fintype.card (Cell π) := by
  refine Fmt.card_of_ex (by positivity) fun _ ⟨hc, _, x, s0, dn, _⟩ => ?_
  refine le_trans (Fmt.card_mono fun y hy => ?_) (fp_density hc x.m0 x.m1)
  obtain ⟨_, _, z, s, dn', k⟩ := hy
  cases show x :: s0 = z :: s from (links π).mode.uniq hc dn dn'; exact k
theorem Ch.all {B r s d} (h : Ch π B (some r) s d) : ∀ z ∈ s, srt π z.ct = .dig r := by
  generalize e : some r = o at h
  induction h with
  | col0 | col => cases e
  | digBase a => cases e; simpa using a
  | dig _ a _ ih => cases e; exact List.forall_mem_append.mpr ⟨ih rfl, by simpa using a⟩
theorem half_at' : ∀ (hs : List D) i, 4 * i + 4 ≤ (hs.flatMap D.l).length → hs[i]? = some (cvI (half (gd (hs.flatMap D.l)) i))
  | [], _, h => by simp at h
  | _ :: _, 0, _ => rfl
  | _ :: hs, i + 1, h => half_at' hs i (by simp [D.l] at h ⊢; omega)
theorem pad_eq (m : List K) : (List.range (8 * ((m.length + 7) / 8))).map (m.getD · 0) = m ++ List.replicate (8 * ((m.length + 7) / 8) - m.length) 0 :=
  List.ext_getElem (by simp; omega) fun j _ _ => by by_cases l : j < m.length <;> simp [List.getD, List.getElem_append, l]
theorem gd_pad (m : List K) (j) : gd (m ++ List.replicate j 0) = gd m := funext fun i => by
  by_cases l : i < m.length <;> simp [gd, List.getD, List.getElem?_append, l, List.getElem?_replicate]; split <;> rfl
variable {G : Type} {nfm T} {Vf : (G → Prop) → Leaf.Dg → Leaf.Dg → (ℕ → K) → Prop} {alg depth par} {h : In → Cell π} {B : Log In (Cell π)} {Iss : G → Prop}
local notation "EE" => Modes.env (HP.modes H nfm T Vf alg depth par) h Iss
local notation "QQ" => Modes.Q (HP.modes H nfm T Vf alg depth par) h B
theorem is_runs {d m y} (i : Cfg.Is EE QQ d m y) : H.dom (d, m) ∧ (H.prog (d, m)).Runs (prim π B) (cvI y) := by
  obtain ⟨a, k, e⟩ := runs_map ((runs_lift π).mp (OP.runs_of_calls h _ i.1.2))
  rw [i.2]; exact ⟨i.1.1, (congrArg cvI e : a = _) ▸ k⟩
theorem look_is {α : Type} (nh : ∀ e, B e → ¬ Hit π e) {t m y} (n : Nm H c t) (i : Cfg.Is EE QQ (c.nm t) m y) {k : List D → RD π α} {a}
    (g : ∀ hs j, hs.flatMap D.l = m ++ List.replicate j 0 → (k hs).Reads B a) : (lookD t (cvI y) k).Reads B a := by
  obtain ⟨u, n1, n2⟩ := n; obtain ⟨a1, a2⟩ := is_runs i
  simp only [HP.dom, HP.prog, n1] at a1 a2
  obtain ⟨z, s, b1, -, b3⟩ := dig_res n2 _ a1.1 (H.iv_mem _ a1.2.2) a2
  obtain ⟨e, e1, e2, e3, e4, -⟩ := b1.den nh
  refine RP.Reads.look' (μ := (links π).mode) e3 e1 e4 e2 ?_
  show RP.Reads B (if _ then _ else _) a
  rw [if_pos (show AllD π t _ from b1.all)]
  exact g _ _ (b3.trans (pad_eq m))
theorem cut_reads (F : Fit H c A) (nh : ∀ e, B e → ¬ Hit π e) : ∀ n κ cd ms, c.CutN A EE QQ n κ cd ms → (rdCut π A n κ (cvI cd)).Reads B ms
  | n + 1, κ, _, _, ⟨m, mss, i, f, e⟩ => look_is nh (F.nm.2 κ) i fun hs j w => by
    have g : gd (hs.flatMap D.l) = gd m := funext fun i => by
      by_cases l : i < m.length <;> simp [w, gd, List.getD, List.getElem?_append, l, List.getElem?_replicate]; split <;> rfl
    rw [g, e]
    refine RP.Reads.bind (a := mss) ?_ .ret
    generalize A.ch κ (gd m) = u at f
    clear e
    induction f with
    | nil => exact .ret
    | cons a _ ih =>
      refine RP.Reads.bind ?_ (ih.bind .ret)
      simp only [half_at' hs _ (a.1.trans (by simp [w])), g]
      exact cut_reads F nh n _ _ _ a.2
theorem list_is (F : Fit H c A) {m y} (a : Cfg.Is EE QQ c.ln m y) : (rdL π (cvI y)).Reads B m := by
  have a2 := (is_runs a).2; simp only [HP.prog, F.ln] at a2
  obtain ⟨e, e1, e2, s', e3, e4, e5, -⟩ := b3_res a2
  exact RP.Reads.look' (μ := (links π).mode) e3 e1 e5 e2 (e4 ▸ .ret)
theorem gam_is (F : Fit H c A) (nh : ∀ e, B e → ¬ Hit π e) {y cm : Leaf.Dg} {gp g} (b : Cfg.Is EE QQ (c.nm 768) (y.l ++ cm.l ++ gp) g) : ∃ x z s j, B x ∧ (x.2.1 0).lo = cvI g ∧ (links π).Den B (z :: s) x.1 ∧
    srt π x.1.ct = .dig 768 ∧ srt π z.ct = .dig 768 ∧ (z.m0 = cvI y ∧ z.m1 = cvI cm) ∧ (halves s).flatMap D.l = gp ++ List.replicate j 0 := by
  obtain ⟨t, n1, n2⟩ := F.nm.1
  obtain ⟨b1, b2⟩ := is_runs b
  simp only [HP.prog, HP.dom, n1] at b1 b2
  obtain ⟨z, s, c1, -, c3⟩ := dig_res n2 _ b1.1 (H.iv_mem _ b1.2.2) b2
  obtain ⟨x, m, ec, dn, cx, -⟩ := c1.den nh
  rw [pad_eq, List.append_assoc] at c3
  have := List.append_inj (s₁ := z.m0.l ++ z.m1.l) (t₁ := (halves s).flatMap D.l) c3 rfl
  refine ⟨x, z, s, _, m, ec, dn, ?_, c1.all z (.head _), ?_, this.2⟩
  · cases q : srt π x.1.ct <;> simp [q, Srt.cl] at cx <;> first | (split at cx <;> cases cx) | rw [cx]
  · have := this.1
    obtain ⟨_, _, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ := z
    simp only [D.l, Leaf.D.l, List.cons_append, List.nil_append, List.cons.injEq] at this
    simp [cvI, this]
/-- off the bad event, the fingerprint lemma holds for every coin in the log -/
theorem ax (F : Fit H c A) (o : A.OK) (hc : ¬ (sig π).Col B) (nh : ∀ e, B e → ¬ Hit π e) (nx : ∀ e, B e → ¬ Extra π c A ((sig π).Reach B ((sig π).W e.1)) e) : c.Ax A EE QQ := by
  intro κ L y cm gp g ms p l a b u v
  by_contra ne
  obtain ⟨o2, o3⟩ := F.top _ p
  have u := u _ (Nat.lt_succ_self _)
  obtain ⟨x, z, s, j, m, ec, dn, sx, sz, hz, -⟩ := gam_is F nh b
  have r1 := list_is F a
  obtain ⟨k1, k2⟩ := (links π).mode.cl (P := (sig π).W x.1) dn fun _ _ w => .inl w
  refine nx _ m ⟨fun k => hc (k.mono fun _ => Sig.Reach.mem), sx, z, s, k1, _, p, L, ms, hz.1 ▸ (r1.cl (Φ := fun _ _ => True) ⟨⟨z, .head _, ?_⟩, fun _ _ => trivial⟩ k2).1,
    hz.2 ▸ ((cut_reads F nh _ κ cm ms u).cl (rdCut_gd o _ κ _ _ ⟨z, .head _, ?_⟩) k2).1, l, (u.len o).trans o3, ne, ?_⟩
  · simp only [Sig.W, sz, names, Sum.elim_inl, hz.1]; exact mem_insert_self _ _
  · rw [ec]; exact v
  · simp only [Sig.W, sz, names, Sum.elim_inl, if_neg o2.symm, hz.2]; exact mem_insert_of_mem (mem_singleton_self _)
/-! The derived-pointer option: cd is named by no call; it is derived from the strings of gam and Cm. One more forbidden digest for each last call of a gam. -/
variable (π c A) in
/-- below the input x the log shows the list digest u and the derived pointer d -/
def Drv (B : Log In (Cell π)) (x : In) (u d : D) : Prop := srt π x.ct = .dig 768 ∧ ∃ ψ z s hs, c.ψ = some ψ ∧ (links π).Den B (z :: s) x ∧ srt π z.ct = .dig 768 ∧
  (lookD 512 z.m1 .ret).Reads B hs ∧ u = z.m0 ∧ d = cvI (ψ (((halves s).take 4).map cvD) (gd (hs.flatMap D.l)))
variable (π c A) in
def BadK (B : Log In (Cell π)) (e : In × Cell π) : Prop := ¬ (sig π).Col B ∧ ∃ u d, Drv π c B e.1 u d ∧ FB π c A B u d (e.2.1 0).lo
theorem Drv.uniq (hc : ¬ (sig π).Col B) {x u d u' d'} (a : Drv π c B x u d) (b : Drv π c B x u' d') : u = u' ∧ d = d' := by
  obtain ⟨-, ψ, z, s, hs, a1, a2, -, a3, rfl, rfl⟩ := a; obtain ⟨-, ψ', z', s', hs', b1, b2, -, b3, rfl, rfl⟩ := b
  cases a1.symm.trans b1; cases show z :: s = z' :: s' from (links π).mode.uniq hc a2 b2; cases a3.uniq hc b3; exact ⟨rfl, rfl⟩
theorem badK_density (B x) : (#{y | BadK π c A B (x, y)} : ℝ) ≤ (#A.tops * c.N) / 2 ^ 256 * Fintype.card (Cell π) :=
  Fmt.card_of_ex (by positivity) fun _ ⟨hc, u, d, a, _⟩ => le_trans (Fmt.card_mono fun y ⟨_, _, _, b, k⟩ => by obtain ⟨rfl, rfl⟩ := a.uniq hc b; exact k) (fp_density hc u d)
theorem take_flat {x} : ∀ (l : List Leaf.Dg) (hs : List D), hs.flatMap D.l = flat l ++ x → (hs.take l.length).map cvD = l
  | [], _, _ => rfl
  | _ :: _, [], e => by simp [flat, Leaf.D.l] at e
  | ⟨_, _, _, _⟩ :: l, ⟨_, _, _, _⟩ :: hs, e => by
    simp only [flat, List.flatMap_cons, D.l, Leaf.D.l, List.cons_append, List.nil_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl, e⟩ := e
    exact congrArg _ (take_flat l hs e)
theorem axK (F : Fit H c A) (o : A.OK) (hc : ¬ (sig π).Col B) (nh : ∀ e, B e → ¬ Hit π e) (nx : ∀ e, B e → ¬ BadK π c A B e) : c.AxK A EE QQ := by
  intro ψ κ L y cm kw gp mc g ms e p l a n b i u v
  by_contra ne
  have u := u _ (Nat.lt_succ_self _)
  obtain ⟨x, z, s, j, m, ec, dn, sx, sz, hz, w⟩ := gam_is F nh b
  have : (lookD 512 (cvI cm) fun hs => .ret (gd (hs.flatMap D.l))).Reads B (gd mc) := look_is nh F.cm i fun hs j e => by rw [e, gd_pad]; exact .ret
  obtain ⟨s', z', y', a1, a2, a3, a4, a5⟩ := this.inv
  replace a5 : RP.Reads B (if _ then _ else _) _ := a5
  split_ifs at a5 with al
  swap; · cases a5
  generalize eg : gd mc = gm at a5 u
  cases a5
  refine nx x m ⟨hc, _, _, ⟨sx, ψ, z, s, halves s', e, dn, sz, RP.Reads.look' (μ := (links π).mode) a1 a2 a3 (a4.trans hz.2.symm) (by show RP.Reads B (if _ then _ else _) _; rw [if_pos al]; exact .ret), rfl, rfl⟩,
    κ, p, L, ms, hz.1 ▸ list_is F a, ?_, l, (u.len o).trans (F.top _ p).2, ne, by rw [ec]; exact v⟩
  rw [← n, take_flat kw _ (w.trans (List.append_assoc ..))]; exact cut_reads F nh _ κ _ ms u
noncomputable def dp (c : Cfg) (D : Finset (In × Cell π)) (x : In) : Finset Rows.D := (pick fun d => ∃ u, Drv π c (· ∈ D) x u d).toFinset
theorem dp_card (D : Finset (In × Cell π)) (x) : #(dp c D x) ≤ 1 := by unfold dp; cases pick _ <;> simp
def DigN (π : Par) (x : In) : Prop := ∃ t ≠ 768, (sig π).cls x = .inl (.dig t)
noncomputable def LK (c : Cfg) (D : Finset (In × Cell π)) (x : In) : Finset Rows.D := (sig π).L1 D x ∪ if DigN π x then D.biUnion (dp c D ·.1) else ∅
theorem LK_card (D : Finset (In × Cell π)) (x) : #(LK c D x) ≤ 2 + 3 * #D := by
  unfold LK; split_ifs with a
  · rw [Sig.L1, union_assoc, ← biUnion_union]
    refine (card_union_le _ _).trans (add_le_add ((wt π).h0 x) ((card_biUnion_le_card_mul _ _ 3 fun e _ => ?_).trans (mul_comm _ _).le))
    by_cases s : srt π e.1.ct = .dig 768
    · obtain ⟨t, n, a⟩ := a
      rw [Sig.forb, if_neg (by rw [a, cls_of s rfl]; simpa using n.symm), empty_union, a]
      exact (card_union_le _ _).trans (add_le_add (names_card _ _ _) (dp_card D _))
    · rw [dp, pick, dif_neg fun ⟨_, _, k⟩ => s k.1, Option.toFinset_none, union_empty]; exact (wt π).hw _ _
  · rw [union_empty]; exact Sig.L1_card (wt π).hw (wt π).h0 D x
theorem badK_insert (F : Fit H c A) (o : A.OK) {D : Finset (In × Cell π)} {n e} (hy : (sig π).dg n ∉ LK c D n.1) (m : e ∈ insert n D) (k : BadK π c A (· ∈ insert n D) e) : BadK π c A (· ∈ D) e := by
  obtain ⟨hc, u, d, ⟨sx, ψ, z, s, hs, a1, a2, sz, a3, rfl, ed⟩, p, tp, L, ms, r1, r2, r⟩ := k
  have h1 := fun g => hy (mem_union_left _ g)
  have hc' : ¬ (sig π).Col (· ∈ D) := fun g => hc (g.mono fun _ => mem_insert_of_mem)
  have sb : ∀ x, (sig π).Reach (· ∈ insert n D) ((sig π).W e.1) x → x ∈ D := fun x g => (Sig.reach_insert h1 m ▸ g).mem
  obtain ⟨k1, k2⟩ := (links π).mode.cl (P := (sig π).W e.1) a2 fun _ _ w => .inl w
  have dv : Drv π c (· ∈ D) e.1 z.m0 d := ⟨sx, ψ, z, s, hs, a1, (links π).mode.mono sb k1, sz,
    (a3.cl (lookD_gd ⟨z, .head _, by simp [Sig.W, sz, names]⟩ fun _ _ _ => trivial) k2).1.mono sb, rfl, ed⟩
  refine ⟨hc', _, d, dv, p, tp, L, ms, (r1.cl (Φ := fun _ _ => True) ⟨⟨z, .head _, by simp [Sig.W, sz, names]⟩, fun _ _ => trivial⟩ k2).1.mono sb,
    (r2.cl (P := fun (a : (sig π).C) (b : Rows.D) => a = Sum.inl (.dig (A.t p)) ∧ b = d) (rdCut_gd o _ p _ _ ⟨rfl, rfl⟩) fun _ _ w => .inl w).1.mono fun x g => (mem_insert.mp g.mem).resolve_left ?_, r⟩
  rintro rfl
  cases g with
  | base _ g =>
    have t := (F.top _ tp).1
    refine hy (mem_union_right _ ?_)
    rw [if_pos ⟨_, t, g.1⟩]
    refine mem_biUnion.mpr ⟨e, (mem_insert.mp m).resolve_left fun q => t ?_, Option.mem_toFinset.mpr (g.2 ▸ pick_eq ⟨_, dv⟩ fun _ ⟨_, b⟩ => (b.uniq hc' dv).2)⟩
    have := g.1.symm.trans (cls_of (q ▸ sx) rfl); simpa using this
  | step g _ w => exact h1 ((mem_insert.mp g.mem).elim (fun q => mem_union_left _ (q ▸ w)) fun q => mem_union_right _ (mem_biUnion.mpr ⟨_, q, mem_union_right _ w⟩))
/-- the step bound with the event of the derived-pointer option: the weight stays 3 -/
theorem stepK (F : Fit H c A) (o : A.OK) (hJ : π.J + 1 ≤ 2 ^ 40) {Bad : Log In (Cell π) → In × Cell π → Prop} {ε : ℝ} (he : 1 / 2 ^ 168 ≤ ε)
    (hB : ∀ B x, (#{y | Bad B (x, y)} : ℝ) ≤ ε * Fintype.card (Cell π)) (hw : ∀ B e, Bad B e → (srt π e.1.ct).cl ≠ none) :
    (ideal π hJ).Step (fun D => (sig π).Rb Bad D ∨ ∃ e ∈ D, BadK π c A (· ∈ D) e) (2 ^ 130) (ρ ^ 2 * (ε + #A.tops * c.N / 2 ^ 256 + 2 / 2 ^ 256)) (ρ ^ 2 * (3 / 2 ^ 256)) := by
  have := stepL π hJ (κ := 0) (ε := ε + #A.tops * c.N / 2 ^ 256) (R := fun D => (sig π).Rb Bad D ∨ ∃ e ∈ D, BadK π c A (· ∈ D) e)
    (Nw := fun D n => Bad ((sig π).Reach (· ∈ D) ((sig π).W n.1)) n ∨ BadK π c A (· ∈ D) n) (he.trans (le_add_of_nonneg_right (by positivity))) le_rfl (LK c) (fun _ _ => subset_union_left) LK_card
    (fun D x s => by rw [LK, if_neg fun ⟨_, _, a⟩ => by simp [s] at a, union_empty]) (fun D n g h => by
      rcases h with h | ⟨e, m, k⟩
      · exact ((Sig.flip fun x => g (mem_union_left _ x)).mp h).imp .inl .inl
      · have z := badK_insert F o g m k
        rcases mem_insert.mp m with rfl | q
        exacts [.inr (.inr z), .inl (.inr ⟨e, q, z⟩)])
    (fun D x => by
      rw [zero_mul, add_zero, add_mul]
      refine le_trans ?_ (add_le_add (hB ((sig π).Reach (· ∈ D) ((sig π).W x)) x) (badK_density (· ∈ D) x))
      rw [← Nat.cast_add]
      exact Nat.cast_le.mpr ((card_le_card fun y m => mem_union.mpr ((mf.mp m).2.imp (fun a => mf.mpr ⟨mem_univ _, a⟩) fun a => mf.mpr ⟨mem_univ _, a⟩)).trans (card_union_le _ _)))
    fun _ _ h => h.elim (hw _ _) fun ⟨_, _, _, k, _⟩ => by rw [k.1]; nofun
  rwa [zero_add] at this
end TowerProofs.BlakeCipher
