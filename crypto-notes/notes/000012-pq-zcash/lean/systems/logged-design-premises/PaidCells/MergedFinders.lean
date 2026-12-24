import PaidCells.MergedOutputs
import MergedToy.MergedPremises
/-! No finder wins and names do not collide. -/
open Finset Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
namespace MergedToy.OnCells
open LoggedLedger TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame LoggedLedger.ApprovalProof
  LoggedLedger.ApprovalProof.Plan WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.NarrowNodeRig
open GroupKit
variable {B K' K1 K ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [Field E] [Algebra E B] [Algebra E K] [IsScalarTower E B K]
  [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] [CharP K 2]
open PayingToy
variable {T : Full B K' K1 K ι E Gc Gs Cs Sp Tg} {V : Side K} (r : NRow) (D : Led V) {ek} (dv : Dev T V ek)
  (hp : V.par.pb D.f.l = false) (mk : Marks (hB T.sy T.P.p)) (rc : T.P.RC = 0) (ok : (S T r D).OK)
noncomputable def wd (_ : Mt) (hd : Hd V) (_ : Fin 1) (l : List (S T r D).Rec) : (S T r D).Word := fun z => om r D dv hp l hd z.1 z.2
/-- The strategy of each type. -/
noncomputable def play : Mt → Hd V → List (S T r D).Rec → (ℕ → Cg T) → (S T r D).Body
  | .one, hd, l => nb r D dv hp l hd
  | .grp, _, _ => fun _ => bg T D.w r (hd0 T D)
  | .app, _, _ => ba r D dv
theorem play_spec (id hd l) : (∀ ρ ρ' i, (∀ j < i, ρ j = ρ' j) → (play r D dv hp id hd l ρ).τ i = (play r D dv hp id hd l ρ').τ i) ∧ ∀ ρ ρ',
    (play r D dv hp id hd l ρ).col = (play r D dv hp id hd l ρ').col ∧ (play r D dv hp id hd l ρ).salt = (play r D dv hp id hd l ρ').salt ∧
      (play r D dv hp id hd l ρ).path = (play r D dv hp id hd l ρ').path := by
  cases id
  exacts [⟨(nb_spec r D dv hp l hd).1, (nb_spec r D dv hp l hd).2.1⟩, ⟨fun _ _ _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩, ⟨(ba_spec r D dv).1, (ba_spec r D dv).2.1⟩]
theorem mat_eq (id hd c) (W : (S T r D).Word) : (S T r D).mat id hd c W = W := Function.leftInverse_invFun (f := _root_.id) (fun _ _ => _root_.id) W
variable {G : Spec (S T r D)} (p : Wp G.W G.A (Out (F T D.w r) V.par)) {Q Fd : ℕ} (cs : p.Costs (fun w => (G.flds w).length) Q Fd)
  (Θ : Closer K' K K ι (Fin 128) (Z r D dv) G K)
  (sh : p.OutsT (fun tb o => o = out T r D [] false ∨ ∃ g a n, Trio r D dv hp g a n ∧ o = out T r D (ents T r D g a n (b0 T V)) true ∧
    ∀ e : Ent (F T D.w r), Θ.seals.V9 (tb ∘ Θ.call) e.bare → ∃ β, Gd r D dv hp g a n (recs e.bare) β ∧ Θ.seals.read (tb ∘ Θ.call) e = e.bare.fill β) fun _ => none)
section
include sh
theorem evals (H) : ∀ u ∈ (gm r D dv p cs Θ).M.Need H, ¬ (S T r D).leaf u.rc.id →
    Main.evOf u = (S T r D).eval u.rc.id u.rc.hd u.c (wd r D dv hp u.rc.id u.rc.hd u.c u.R) (u.rc.st ((S T r D).io u.rc.id)).ρ := fun u m nl => by
  rcases needs r D dv hp p cs Θ sh H with e | ⟨g, a, n, t, -, e⟩
  · simp [e] at m
  rcases e u m with ⟨x, y, -⟩ | ⟨x | x, -⟩
  · obtain ⟨i, -, ev⟩ := t.node
    rw [Main.evOf, Sys.eval, mat_eq, x, y]
    obtain ⟨_, _, _, _⟩ := n
    cases i
    exact ev
  · exact absurd (by rw [x, t.1.1.1.1]; rfl) nl
  · exact absurd (by rw [x, t.1.2.1.1]; rfl) nl
/-- A slice that the extractor holds is the honest body, up to unread parts, or the body of zeros. -/
theorem slices {ω} (s : Sane (gm r D dv p cs Θ).M (wd r D dv hp) ω) {u} (m : u ∈ (gm r D dv p cs Θ).M.Need ω.1) {j : ℕ} {x : (S T r D).Rec} (e : u.R[j]? = some x) :
    ∃ g a, Pair r D dv g a ∧ u.rc.id = .one ∧ (x = g ∧ j = 0 ∨ x = a ∧ j = 1) ∧ let b := (gm r D dv p cs Θ).M.slice ω u j
      (Same (S := S T r D) x b (play r D dv hp x.id x.hd [] fun i => (x.st i).ρ) ∨ @Eq (bytes (car T V)).Body b (sl T V D.w r ([g, a] : List (bytes (car T V)).Rec) j 0)) := by
  rcases needs r D dv hp p cs Θ sh ω.1 with z | ⟨g, a, n, t, -, z⟩
  · simp [z] at m
  obtain ⟨x1, x2, -⟩ := (z u m).resolve_right fun y => by simp [y.2.1] at e
  have i : u.rc.id = .one := x1 ▸ t.node.1
  obtain ⟨s1, s2⟩ := ((nb_spec r D dv hp [g, a] u.rc.hd).2.2 g a rfl t.1).1
  have w := s u m (by rw [i]; nofun)
  rw [x2] at e w
  have c : x = g ∧ j = 0 ∨ x = a ∧ j = 1 := by rcases j with _ | _ | j <;> simp_all
  refine ⟨g, a, t.1, i, c, w.imp (fun w => ?_) fun w => ?_⟩ <;> rw [Main.slice, w, x2]
  · rcases c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [t.1.1.1.1.symm ▸ s1, t.1.2.1.1.symm ▸ s2]
  · rfl
include mk rc ok
theorem opened (ω) (s : Sane (gm r D dv p cs Θ).M (wd r D dv hp) ω) : ∀ u ∈ (gm r D dv p cs Θ).M.Need ω.1, ∀ b, (gm r D dv p cs Θ).M.opn ω u = some b →
    (∀ i ≤ (S T r D).last u.rc.id, b.τ i = sent (play r D dv hp u.rc.id u.rc.hd u.R) (u.rc.past i)) ∧ ∀ q ∈ (S T r D).rpos u.rc,
      (b.salt q, b.col q, b.path q) = let c := play r D dv hp u.rc.id u.rc.hd u.R default; (c.salt q, c.col q, c.path q) := fun u m b e => by
  suffices h : Same u.rc b (play r D dv hp u.rc.id u.rc.hd u.R fun i => (u.rc.st i).ρ) by
    obtain ⟨k1, k2⟩ := play_spec r D dv hp u.rc.id u.rc.hd u.R
    obtain ⟨k2, k3, k4⟩ := k2 (fun i => (u.rc.st i).ρ) default
    exact ⟨fun i l => (h.1 i l).trans (sent_past k1 _ i).symm, fun q l => (h.2 q l).trans (by rw [k2, k3, k4])⟩
  have ck := (Main.opn_spec m e).1
  rcases Main.up_spec m with ⟨b', h1, -⟩ | ⟨z, u', j, h1, h2, h3, -, h5, -⟩ <;> simp only [Main.opn, h1, Sum.elim_inl, Sum.elim_inr] at e
  · rcases needs r D dv hp p cs Θ sh ω.1 with y | ⟨g, a, n, t, -, y⟩
    · simp [y] at m
    obtain ⟨x1, x2, c, ag, x3⟩ := (y u m).resolve_right fun y => by simp [h1] at y
    rw [← Option.some.inj e, Sum.inl.inj (h1.symm.trans x3), x2, x1, t.node.1]
    exact ⟨ag.2.2.1, fun q l => by obtain ⟨y1, y2⟩ := ag.2.2.2 q l; exact Prod.ext (Prod.mk.inj y1).1 (Prod.ext (Prod.mk.inj y1).2 y2)⟩
  obtain rfl : (gm r D dv p cs Θ).M.slice ω u' j = b := by rw [h2] at e; simpa using (Option.filter_eq_some_iff.1 e).1
  obtain ⟨g, a, t, -, c, k⟩ := slices r D dv hp p cs Θ sh s h3 h5
  have n : u.rc.id ≠ .one := by rcases c with ⟨x, -⟩ | ⟨x, -⟩ <;> rw [x]; exacts [t.1.1.1 ▸ nofun, t.2.1.1 ▸ nofun]
  rw [Main.leaf_R m ((leaf T V D.w r (mix T V) (gam T V D.w r) (sl T V D.w r) _).2 n)]
  refine k.resolve_right fun z => zero_fails T D.w r mk ok n ?_ ck
  obtain ⟨z1, z2⟩ := zero_body T D.w r rc t.1.1.1 t.2.1.1
  rcases c with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rw [z]
  exacts [z1.2.1, z2.2]
theorem no_head (k ω) (s : Sane (gm r D dv p cs Θ).M (wd r D dv hp) ω) : ¬ (gm r D dv p cs Θ).ledgerGame.use.HeadWin k ω := by
  have hs : ∀ x b, (gm r D dv p cs Θ).ledgerGame.use.Has ω x b → (S T r D).leaf x.id →
      ∃ u ∈ (gm r D dv p cs Θ).M.Need ω.1, ∃ j, u.R[j]? = some x ∧ b = (gm r D dv p cs Θ).M.slice ω u j := by
    rintro x b ((⟨o, m, rfl⟩ | m | h) | m) l
    · rcases needs r D dv hp p cs Θ sh ω.1 with y | ⟨g, a, n, t, y, -⟩
      · rcases gm_ents r D dv hp p cs Θ sh ω.1 with e | ⟨g, a, n, t, _, -, e⟩ <;> obtain ⟨c, u, v⟩ := List.mem_flatMap.1 (List.mem_filter.1 m).1 <;>
          obtain ⟨y, v, w⟩ := List.mem_flatMap.1 v
        · simp [e c u] at v
        rcases List.mem_pair.1 (e c u v) with rfl | rfl
        · exact nomatch w
        · cases List.mem_singleton.1 w; exact nomatch t.node.1 ▸ l
      · exact nomatch t.node.1 ▸ (y _ m ▸ l : (S T r D).leaf n.id)
    · exact nomatch m
    · exact h
    · exact absurd m (by rw [show (gm r D dv p cs Θ).ledgerGame.use.held ω.1 = _ from (gm_out r D dv hp p cs Θ sh ω.1).1.2.2.2.2]; nofun)
  rintro ⟨x, b, h, l, rfl, w⟩
  obtain ⟨u, m, j, e, rfl⟩ := hs x b h l
  obtain ⟨g, a, t, i, c, k⟩ := slices r D dv hp p cs Θ sh s m e
  obtain ⟨z1, z2⟩ := zero_body T D.w r rc t.1.1.1 t.2.1.1
  have n : x.id ≠ .one := (leaf T V D.w r (mix T V) (gam T V D.w r) (sl T V D.w r) _).1 l
  have cl : (std T V).node x.id = false := by revert n; cases x.id <;> simp [std, Full.std, Mt.ty, Ty.node]
  have sp : ∃ hd, (std T V).w.Shape x.id hd (some 0) (((gm r D dv p cs Θ).M.slice ω u j).τ 0) := by
    rcases c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases k with k | k
    · rw [k.1 0 (Nat.zero_le _), t.1.1.1]; exact ⟨_, shape T D.w r (hd0 T D) 0⟩
    · rw [k, t.1.1.1]; exact ⟨_, z1.1⟩
    · obtain ⟨_, _, _, _⟩ := x
      obtain ⟨-, ⟨rfl, -⟩, -⟩ := id t
      rw [k.1 0 (Nat.zero_le _)]
      have := (t.fine hp).2.2.1.2.2.1.1
      rw [if_pos (by rfl)] at this
      exact ⟨_, this.1.1⟩
    · rw [k, t.2.1.1]; exact ⟨_, z2.1⟩
  have gc : ((F T D.w r).heads (framed_is _ _)).g (((F T D.w r).heads (framed_is _ _)).cls x.id) = cut T (V := V) :=
    congrArg ((F T D.w r).heads (framed_is _ _)).g cl
  rw [gc] at w
  rcases w with ⟨x', b', h', ky, f⟩ | ⟨y, hy, η, mη, ky, f⟩
  · have id' : x'.id = x.id := (Rec.of_q (Prod.mk.inj ky).1).1
    obtain ⟨u', m', j', e', rfl⟩ := hs x' b' h' (id' ▸ l)
    obtain ⟨g', a', t', i', c', -⟩ := slices r D dv hp p cs Θ sh s m' e'
    obtain rfl : u' = u := by
      rcases needs r D dv hp p cs Θ sh ω.1 with y | ⟨g, a, n, t, -, y⟩
      · simp [y] at m
      have v : ∀ u ∈ (gm r D dv p cs Θ).M.Need ω.1, u.rc.id = .one → u.rc = n := fun u m i => (y u m).elim And.left fun y => by
        rcases y.1 with y | y <;> rw [y] at i; exacts [(nomatch t.1.1.1.1.symm.trans i), (nomatch t.1.2.1.1.symm.trans i)]
      exact (gm r D dv p cs Θ).M.need_one _ _ m' _ m (by rw [v _ m i, v _ m' i']) (Subsingleton.elim (α := Fin 1) _ _)
    obtain rfl : j' = j := by
      rcases c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases c' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, (nomatch t'.2.1.1.symm.trans (id'.trans t.1.1.1)), (nomatch t'.1.1.1.symm.trans (id'.trans t.2.1.1)), rfl]
    exact found_iff.1 f (nc_sub (own_calls T D.w r mk n sp.choose_spec) (List.append_subset.2 ⟨List.Subset.refl _, List.Subset.refl _⟩))
  obtain ⟨iy, rfl⟩ := seen r D dv hp p cs Θ sh ((gm r D dv p cs Θ).seen_of_read ((gm r D dv p cs Θ).M.need_ok _ _ m).1.2 y hy η mη)
  have ig : x.id = .grp := (Rec.of_q (Prod.mk.inj ky).1).1.symm.trans iy
  obtain ⟨rfl, rfl⟩ := c.resolve_right fun c => by rw [c.1, t.2.1.1] at ig; exact nomatch ig
  rw [ig] at f
  rcases k with k | k
  · rw [k.1 0 (Nat.zero_le _), ig] at f
    exact found_iff.1 f (nc_sub (own_calls T D.w r mk (id := .grp) nofun (shape T D.w r (hd0 T D) 0))
      (List.append_subset.2 ⟨List.subset_append_left _ _, List.Subset.refl _⟩))
  · rw [k] at f
    exact found_iff.1 f (head_zero T D.w r mk (hd0 T D) z1.1 z1.2.2.1 z1.2.2.2)
omit mk rc ok
theorem gm_view (H) : let Γ := gm r D dv p cs Θ
    Γ.view H = ⟨101, [], minted 0 D.mint, D.lg, D.claims ++ D.named, []⟩ ∨ (Γ.chain H).2.1 = [(⟨101, D.f⟩, D.x)] ∧ ∃ qs,
    Γ.view H = ⟨102, [(⟨101, D.f⟩, qs)], minted 0 D.mint, D.lg, D.claims ++ D.named, []⟩ ∧ (qs 0 = port4 T.sy (hd0 T D).outer.1 ∨ qs 0 = port4 T.sy []) := by
  intro Γ
  obtain ⟨⟨a1, a2, a3, a4, -⟩, e, mo, x, -⟩ := gm_out r D dv hp p cs Θ sh H
  let C := fun b xs => decide (Γ.toReads.Covers (Γ.run.tab H) b xs)
  have t := D.trail (C ⟨[], D.mint, [], true⟩) (C ⟨[], [], [], true⟩) (C ⟨[D.f], [], e, mo⟩) (decide_eq_true ⟨rfl, nofun, nofun⟩)
    (decide_eq_true ⟨rfl, nofun, nofun⟩)
  rw [← mv_ops x C] at t
  change ((Γ.chain H).1.len, (Γ.chain H).2) = _ at t
  have pt : ∀ y g, port4 T.sy (Γ.pick H y g).1.2.2.1.2.1 = port4 T.sy (hd0 T D).outer.1 ∨ port4 T.sy (Γ.pick H y g).1.2.2.1.2.1 = port4 T.sy [] := fun y g => by
    rw [Game.pick]; split_ifs with u
    exacts [.inl (congrArg (fun η : (F T D.w r).Head => port4 T.sy η.2.1.2.1) (seen r D dv hp p cs Θ sh u.choose_spec.2).2), .inr rfl]
  have v : Γ.view H = ⟨(Γ.chain H).1.len, (Γ.chain H).2.1.map fun z => (z.1, fun g => port4 T.sy (Γ.pick H z.1 g).1.2.2.1.2.1), (Γ.chain H).2.2, D.lg,
      D.claims ++ D.named, []⟩ := by
    rw [← a1, ← a2, ← a3, ← a4]; rfl
  split_ifs at t <;> rw [v, (Prod.mk.inj t).1, (Prod.mk.inj t).2]
  exacts [.inr ⟨rfl, _, rfl, pt _ 0⟩, .inl rfl]
theorem no_short (hs : ∀ qs : ℕ → Ports (Wd 64), (∀ u ∈ [(qs 0).B, (qs 0).B', (qs 0).y0 0, (qs 0).y0 1, (qs 0).y1 0, (qs 0).y1 1],
      u ∈ [D.q.B, D.q.B', D.q.y0 0, D.q.y0 1, z64]) →
    NoColl (fun c => V.par.bits (V.par.h c)) (V.fm.only (View.short ⟨102, [(⟨101, D.f⟩, qs)], minted 0 D.mint, D.lg, D.claims ++ D.named, []⟩))) (H) : ¬ (gm r D dv p cs Θ).ledgerGame.ShortCol H := by
  obtain ⟨a, b, c⟩ := same0 (T := T) D hp
  rw [LedgerGame.ShortCol]
  rcases gm_view r D dv hp p cs Θ sh H with e | ⟨-, qs, e, q⟩ <;> rw [show (gm r D dv p cs Θ).ledgerGame.view H = _ from e]
  · exact fwd (Z r D dv) V.par.bits D.short0
  refine fwd (Z r D dv) V.par.bits (hs qs ?_)
  rcases q with q | q <;> rw [q]
  · rw [b, c, (a 0 two_pos).1, (a 1 one_lt_two).1, (a 0 two_pos).2, (a 1 one_lt_two).2, D.tie.z1 hp 0 two_pos, D.tie.z1 hp 1 one_lt_two]
    exact fun u m => by simp only [List.mem_cons] at m ⊢; tauto
  · have z : (hshB T.sy).symm 0 = z64 := hsh_zero T
    intro u m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> exact .inr (.inr (.inr (.inr z)))
theorem no_win (H) : ¬ (gm r D dv p cs Θ).ledgerGame.use.Win H := by
  rintro ⟨⟨tr, rg⟩, -, w⟩
  obtain ⟨va, st⟩ := trail_ok (gm r D dv p cs Θ).δ ((gm r D dv p cs Θ).ops H)
  have va : Valid ((gm r D dv p cs Θ).view H).len ((gm r D dv p cs Θ).view H).ch ((gm r D dv p cs Θ).view H).ms := by
    rw [show ((gm r D dv p cs Θ).view H).ch = _ from List.map_map]
    exact va
  have cl : ((gm r D dv p cs Θ).out H).claims = D.claims := (gm_out r D dv hp p cs Θ sh H).1.2.1
  have ms : ((gm r D dv p cs Θ).chain H).2.2 = ((gm r D dv p cs Θ).view H).ms := rfl
  simp only [LedgerGame.Three, LedgerGame.Thf, Game.ledgerGame, cl] at w
  rcases gm_view r D dv hp p cs Θ sh H with e | ⟨c, qs, e, -⟩ <;> rw [e] at w va tr rg ms
  · obtain ⟨x1, x2, x3, -⟩ := Fm.four (ws := []) ⟨va, tr, nofun, D.logok⟩ rg .nil D.wide0 D.short0 (List.Subset.refl _) (List.Subset.refl _)
    rcases w with (w | w | w) | ⟨⟨_, m, -⟩, -⟩
    exacts [x1 _ (List.subset_append_left _ _) w, x2 w, x3 w, nomatch m]
  have sx := st (⟨101, D.f⟩, D.x) (by rw [show (trail _ _).2.1 = _ from c]; exact .head _)
  rw [show (trail _ _).2.1 = _ from c, show (trail _ _).2.2 = _ from ms] at sx
  obtain ⟨x1, x2, x3, -⟩ := Fm.four (V := ⟨102, [(⟨101, D.f⟩, fun _ => D.q)], minted 0 D.mint, D.lg, D.claims ++ D.named, []⟩)
    (ws := [fun _ => (V.par.Lk D.k (V.Fk D.z), D.w)]) ⟨va, tr, List.forall_mem_singleton.2 fun g l => by
      obtain rfl : g = 0 := by rw [one'] at l; omega
      exact D.tie, D.logok⟩ ⟨rg.forms, rg.log, rg.named, rg.files⟩ (.cons (fun g l => by
      obtain rfl : g = 0 := by rw [one'] at l; omega
      exact ⟨(show D.x = _ from sx) ▸ D.rel, D.rng⟩) .nil) D.wide1 D.short1 (List.Subset.refl _) (List.Subset.refl _)
  rcases w with (w | w | w) | ⟨⟨_, m, -⟩, -⟩
  exacts [x1 _ (List.subset_append_left _ _) w, x2 w, x3 w, nomatch m]
include mk rc ok
/-- The premise on work: budgets, and no finder wins. -/
theorem hyp {n : ℕ} (hn : 2 * Q ≤ n) (w0 : 0 < r.wb) {W : ℝ} {Wk} (a : 0 < W) (b : ∀ k, 0 < Wk k) : (gm r D dv p cs Θ).ledgerGame.use.Hyp Q n 3 W Wk := by
  refine hyp_of_sane ok (fun id hd c R => mat_eq r D id hd c _) (evals r D dv hp p cs Θ sh) _ (fun id hd _ R => sent (play r D dv hp id hd R))
    (fun id hd _ R q => let c := play r D dv hp id hd R default; (c.salt q, c.col q, c.path q)) (opened r D dv hp mk rc ok p cs Θ sh)
    (no_head r D dv hp mk rc ok p cs Θ sh) (no_win r D dv hp p cs Θ sh) (gm r D dv p cs Θ).run.budget (by omega) (fun s =>
      ((gm r D dv p cs Θ).run.flds_le ((Calls.lift_means _ _ _ _ _ _ _ ((told r D dv p cs).bare.reading Θ.seals Θ.call).costs le_rfl).mono
        fun _ ⟨_, _, m⟩ => Spec.two' (fun _ => one_le_two) m) s).trans hn) (fun H => ?_) (mul_pos three_pos (Nat.cast_pos.2 w0)) a b
  rcases needs r D dv hp p cs Θ sh H with e | ⟨g, a, n, t, -, e⟩
  · simp [e]
  refine Nat.cast_le_ofNat.2 ((card_le_card_of_injOn (t := {n, g, a}) (·.rc) (fun u m => ?_) fun u m u' m' x =>
    (gm r D dv p cs Θ).M.need_one _ _ m _ m' (congrArg (Rec.q · 0) x) (Subsingleton.elim (α := Fin 1) _ _)).trans card_le_three)
  rcases e u m with ⟨x, -⟩ | ⟨x | x, -⟩ <;> simp [x]
end
end MergedToy.OnCells
