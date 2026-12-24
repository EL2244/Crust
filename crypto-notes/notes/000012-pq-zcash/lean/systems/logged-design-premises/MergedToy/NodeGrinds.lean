import PayingToy.MineFromEmpty
/-! A node prover that grinds; group, approval, their name, the node over them and the block proof, by one program from the empty table. -/
open Finset Module Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys WitnessLedger Seal
namespace Spec
variable {S : Sys} (Z : Spec S)
def IsNode (n : ℕ) (w : Z.W) : Prop := ∃ x i k h d cl, i < n ∧ w = .node x i (.inl k) h d cl
variable {id : S.Ty} (nl : ¬ S.leaf id) (nu : Z.num = none) (hd : S.Hd) (nv : S.Sl → S.NV) (msg : List S.Step → ℕ → S.Dig × S.Cl) {b j : ℕ}
  (hb : ∀ i ≤ S.last id, S.b id i ≤ b) (inj : ∀ l, ∀ ν < 2 ^ (b + 1 + j), ∀ ν' < 2 ^ (b + 1 + j), msg l ν = msg l ν' → ν = ν')
include nl nu hb inj
/-- **The node prover**, from any table with no node call. -/
theorem node_reach (tr : Z.calls.Tab) (fr : ∀ x i t h d cl, tr (.node x i t h d cl) = none) :
    Wp.Reach (fun _ => Z.μ) (fun w => Z.IsCon w ∨ Z.IsNode (S.last id + 1) w) tr ((Z.tid id).sz + ((Z.ty id).sz + (S.last id + 1) * 2 ^ (b + 1 + j)))
      ((S.last id + 1 : ℕ) / 2 ^ j) fun tb => ∃ r, Made id hd nv msg (2 ^ (b + 1 + j)) r ∧ Z.Asked tb r := by
  refine ((Z.ev_reach (Z.tid id) tr).bind (fun _ => .inl) (by positivity) fun t g ⟨k, ek⟩ =>
    ((Z.ev_reach (Z.ty id) t).bind (fun _ => .inl) (by positivity) fun t0 g0 ⟨kt, et⟩ => ?_).le le_rfl (zero_add _).le).le le_rfl (zero_add _).le
  have f0 : ∀ x i t h d cl, t0 (.node x i t h d cl) = none := fun _ _ _ _ _ _ =>
    (g0.2 _ fun ⟨_, _, _, e⟩ => nomatch e).trans ((g.2 _ fun ⟨_, _, _, e⟩ => nomatch e).trans (fr ..))
  let R := fun st : ℕ → S.Step => (⟨id, hd, st, nv⟩ : S.Rec)
  let cw := fun (l : List S.Step) (z : S.Dig × S.Cl) => (Wq.node (l.head?.elim k (·.lk)) l.length (.inl kt) (l.head?.elim (some hd) fun _ => none) z.1 z.2 : Z.W)
  let Rd := fun (tb : Z.calls.Tab) (l : List S.Step) (s : S.Step) => (∃ ν < 2 ^ (b + 1 + j), (s.d, s.cl) = msg l ν) ∧
    ∃ a, tb (cw l (s.d, s.cl)) = some a ∧ Z.lk a = s.lk ∧ Z.par id l.length a = some s.ρ
  have : ∀ n ≤ S.last id + 1, Wp.Reach (fun _ => Z.μ) (Z.IsNode n) t0 (n * 2 ^ (b + 1 + j)) (n / 2 ^ j)
      fun tb => ∃ st, ∀ i < n, Rd tb ((R st).past i) (st i) := fun n => by
    induction n with
    | zero => exact fun _ => (Wp.Reach.here ⟨fun _ => ⟨(msg [] 0).1, (msg [] 0).2, k, default⟩, nofun⟩).le (Nat.zero_le _) (by simp)
    | succ n ih =>
      intro l
      refine ((ih (by omega)).bind (fun _ ⟨_, _, _, _, _, _, x, y⟩ => ⟨_, _, _, _, _, _, by omega, y⟩) (by positivity) fun t1 g1 ⟨st, h⟩ =>
        (Wp.Reach.grind (b + 1) j (fun ν => cw ((R st).past n) (msg ((R st).past n) ν))
          (fun _ a => ∃ ρ, Z.par id n a = some ρ ∧ ¬ False) (fun ν x ν' y e => inj _ ν x ν' y
          (Prod.ext (Wq.node.inj e).2.2.2.2.1 (Wq.node.inj e).2.2.2.2.2)) (fun ν _ => (g1.2 _ fun ⟨_, _, _, _, _, _, x, e⟩ =>
            x.ne' ((Rec.past_length _).symm.trans (Wq.node.inj e).2.1)).trans (f0 ..)) fun _ _ => Z.good_coin (E := fun _ => ¬ False) (by omega) (hb n (by omega))
              (by rw [Law.P_not, Law.P_false]; norm_num)).mono
          (fun _ ⟨ν, _, e⟩ => ⟨_, _, _, _, _, _, (Rec.past_length _).trans_lt n.lt_succ_self, e⟩) le_rfl le_rfl fun t2 g2 ⟨ν, x, a, y, ρ, z, _⟩ => ?_).le
        (Nat.succ_mul _ _).ge (by push_cast; rw [add_div])
      let st' := Function.update st n ⟨(msg ((R st).past n) ν).1, (msg ((R st).past n) ν).2, Z.lk a, ρ⟩
      have p : ∀ i ≤ n, (R st').past i = (R st).past i := fun i q => Rec.past_eq fun m o => Function.update_of_ne (by omega) _ _
      refine ⟨st', fun i q => ?_⟩
      rw [p i (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 q with q | rfl
      · rw [show st' i = st i from Function.update_of_ne q.ne _ _]
        exact (h i q).imp_right (.imp fun _ => .imp_left (g2.1 _ _))
      · rw [show st' i = _ from Function.update_self ..]
        exact ⟨⟨ν, x, rfl⟩, a, y, rfl, by rw [Rec.past_length]; exact z⟩
  refine (this _ le_rfl).mono (fun _ => .inr) le_rfl le_rfl fun tb g1 ⟨st, h⟩ => ?_
  let st' := fun i => if i ≤ S.last id then st i else st 0
  have s : ∀ i ≤ S.last id, st' i = st i := fun i q => if_pos q
  have h' : ∀ i ≤ S.last id, Rd tb ((R st').past i) (st' i) := fun i q => by
    rw [s i q, show (R st').past i = (R st).past i from Rec.past_eq fun m o => s m (by omega)]
    exact h i (by omega)
  have u : ∀ i, S.last id < i → st' i = st' 0 := fun i q => (if_neg q.not_ge).trans (s 0 (Nat.zero_le _)).symm
  refine ⟨R st', ⟨⟨rfl, rfl, rfl⟩, u, fun i q => (h' i q).1⟩, u, fun i q => ?_⟩
  obtain ⟨a, x, y⟩ := (h' i q).2
  have ty : Z.TyIs (Z.calls.gr tb) (.inl kt) id := by unfold TyIs; rw [nu]; exact ⟨kt, rfl, et.grow g1⟩
  simp only [cw, Rec.past_length] at x y
  refine ⟨_, a, ?_, x, y⟩
  cases i
  exacts [.n0 nl ((ek.grow g0).grow g1) ty, .n1 nl ty]
omit nl nu hb inj
theorem Asked.renv {Z : Spec S} {tr} {r : S.Rec} (h : Z.Asked tr r) (n : ¬ S.leaf r.id) (v) : Z.Asked tr {r with nv := v} := ⟨h.1, fun i l => by
  obtain ⟨w, a, c, x⟩ := h.2 i l
  refine ⟨w, a, ?_, x⟩
  cases c with
  | l0 p => exact absurd p n
  | l1 p => exact absurd p n
  | n0 p q t => exact .n0 p q t
  | n1 p t => exact .n1 p t⟩
theorem two' {Z : Spec S} (sl : ∀ id, #(S.slots id) ≤ 2) {g w q} (h : Z.Means g w q) : #{x | S.Field x q} ≤ 2 := by
  have k : ∀ {q} (a b : S.Link), (∀ x, S.Field x q → x = a ∨ x = b) → #{x | S.Field x q} ≤ 2 := fun a b e =>
    (card_le_card fun x m => by simpa using e x (mem_filter.1 m).2).trans (card_le_two (a := a) (b := b))
  cases h with
  | @l0 _ a _ _ _ _ l => exact k a a fun _ f => absurd l f.1
  | @l1 _ _ _ a => exact k a a fun _ f => .inl f.symm
  | @n0 i _ _ hd => exact (card_le_card (t := (S.slots i).image (S.nm hd)) fun x m => mem_image.2 (mem_filter.1 m).2.2).trans (card_image_le.trans (sl i))
  | @n1 _ a => exact k a a fun _ f => .inl f.symm
  | @one _ _ _ _ _ a => exact k a a fun _ f => .inl (List.mem_singleton.1 f)
  | @pair a c => exact k a c fun _ f => by simpa [Sys.Field] using f
  | @top _ a => exact k a a fun _ f => .inl (List.mem_singleton.1 f)
end Spec
variable {B K K' Yy J Bk : Type} [Field K] [Fintype K] [Algebra F2 K] [Field B] [Fintype B] [Algebra B K] [Field K'] [Fintype K']
  [Algebra F2 K'] [CharP K' 2] [Fintype Yy] [DecidableEq Yy] [Fintype J] {S : Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash}
  {Z : Reads (F.heads is) P}
/-- A node prover over a pair: header from the name; digests, clear parts and native values from the pair and the rounds before. -/
structure Np (G : Spec S) where
  id : S.Ty
  hd : S.Link → S.Hd
  msg : S.Rec → S.Rec → S.Hd → List S.Step → ℕ → S.Dig × S.Cl
  nv : S.Rec → S.Rec → S.Hd → List S.Step → S.Sl → S.NV
  node : ¬ S.leaf id
  num : G.num = none
  small : S.last id ≤ 7 ∧ (G.ty id).sz ≤ 8 ∧ (G.tid id).sz ≤ 8 ∧ ∀ i ≤ S.last id, S.b id i ≤ 32
  inj : ∀ g a hd l, Function.Injective (msg g a hd l)
def Np.Gives {G : Spec S} (N : Np G) (g a : S.Rec) (k : S.Link) (n : S.Rec) : Prop :=
  (n.id = N.id ∧ n.hd = N.hd k ∧ n.nv = N.nv g a n.hd (n.past (S.last N.id + 1))) ∧
    ∀ i ≤ S.last N.id, ∃ ν, ((n.st i).d, (n.st i).cl) = N.msg g a n.hd (n.past i) ν
theorem Lp.reach' {G : Spec S} (L : Lp G) (ν : ℕ ↪ S.Cl) (c : Fin 2) (X m) (tr : (G.wide X m).calls.Tab)
    (fr : ∀ k i p d n, tr (.leaf k i p d (ν (2 * n + c))) = none) :
    Wp.Reach (fun _ => (G.wide X m).μ) (fun w => ((G.wide X m).flds w).length ≤ 2 ∧ (∀ l, w ≠ .other l) ∧ (∀ x i t h d cl, w ≠ .node x i t h d cl) ∧
      ∀ k i p d n (c' : Fin 2), w = .leaf k i p d (ν (2 * n + c')) → c' = c) tr (2 ^ 60) (1 / 2 ^ 10)
      fun tb => ∃ r, Made L.id L.hd L.nv (fun l n => (L.dg l, ν (2 * n + c))) (2 ^ (32 + 1 + 13)) r ∧ L.Gives r ∧ (G.wide X m).Asked tb r := by
  obtain ⟨s1, s2, s3⟩ := L.small
  refine ((G.wide X m).leaf_reach L.leaf L.hd L.nv _ (j := 13) s3 (fun l a _ b _ e => by have := ν.injective (Prod.mk.inj e).2; omega)
    (own := fun z => ∃ n, z.2 = ν (2 * n + c)) (fun _ n => ⟨n, rfl⟩) L.half tr ⟨L.plain.1, fun z h => absurd (L.plain.2.1 ▸ h : z ∈ []) nofun⟩
    (by rintro k i p d _ ⟨n, rfl⟩; exact fr ..)).mono ?_ ?_ ?_ fun _ _ ⟨r, a, b, c⟩ =>
      ⟨r, a, ⟨a.1, a.2.1, fun i l => ⟨(a.2.2 i l).elim fun _ e => (Prod.mk.inj e.2).1, b i l⟩⟩, c⟩
  · rintro _ (⟨_, _, l, rfl⟩ | ⟨k, i, p, d, _, -, h, ⟨n, rfl⟩, rfl⟩)
    · exact ⟨l, nofun, nofun, nofun⟩
    · refine ⟨?_, nofun, nofun, fun _ _ _ _ _ c' e => Fin.ext (by have := ν.injective (Wq.leaf.inj e).2.2.2.2; omega)⟩
      cases p with
      | inl x => cases h x rfl; exact (congrArg (fun l : List _ => l.length + 1) L.plain.2.2).trans_le one_le_two
      | inr => exact one_le_two
  · exact (Nat.add_le_add ((Tm.sz_map _ _).trans_le s2) (Nat.mul_le_mul_right _ (Nat.succ_le_succ s1))).trans (by norm_num)
  · have : ((S.last L.id + 1 : ℕ) : ℝ) ≤ 8 := by exact_mod_cast Nat.succ_le_succ s1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
/-- **The miner.** out g a n is its output on success, idle otherwise. -/
theorem Types.mine3 (Θ : Types K B K' Yy J ℕ (List Bk) Z) (d0 : Data F) {G : Spec S} (hon : Θ.Honest') (L L' : Lp G) (N : Np G) (ν : ℕ ↪ S.Cl)
    {j} (hj : L.nv = G.nvL j ∧ L'.nv = G.nvA j) (sh : S.Rec → S.Rec → S.Rec → Θ.Sh) (met : ∀ g a k n, L.Gives g → L'.Gives a → N.Gives g a k n →
      Θ.Met (sh g a n) ∧ (GroupPlan.bits (Θ.ord (sh g a n).1.1) 5).length ≤ 2 ^ 20)
    {O : Type} (out : S.Rec → S.Rec → S.Rec → O) (idle : O) : ∃ m, let c := Θ.closer' d0 G m; let W := Θ.wide' d0 G m
    ∃ p : Wp W.W W.A O, p.Costs (fun w => (W.flds w).length) (2 ^ 101) (2 ^ 102) ∧
      p.Outs (fun o => o = idle ∨ ∃ g a k n, L.Gives g ∧ L'.Gives a ∧ N.Gives g a k n ∧ o = out g a n) ∧
      ∀ E : W.calls.Tab → O → Prop, (∀ tb g a k n, L.Gives g → L'.Gives a → N.Gives g a k n → W.Asked tb g → W.Asked tb a →
        W.Named (W.calls.gr tb) [g, a] k → W.Asked tb n → (∀ y z, Θ.At (sh g a n) y z → c.seals.V9 (tb ∘ c.call) y) → E tb (out g a n)) →
      1 - 1 / 2 ^ 8 ≤ p.val (fun _ => W.μ) (fun tb o => ind (E tb o)) fun _ => none := by
  let M := fun (L : Lp G) (c : Fin 2) => {r | Made L.id L.hd L.nv (fun l n => (L.dg l, ν (2 * n + c))) (2 ^ (32 + 1 + 13)) r ∧ L.Gives r}
  have f : ∀ L c, (M L c).Finite := fun L c => (Made.finite L.id L.hd L.nv (fun l n => (L.dg l, ν (2 * n + c))) (2 ^ (32 + 1 + 13))).subset fun _ h => h.1
  let up := fun g a (n : S.Rec) => ({n with nv := N.nv g a n.hd (n.past (S.last N.id + 1))} : S.Rec)
  have pa : ∀ g a n i, (up g a n).past i = n.past i := fun _ _ _ _ => Rec.past_eq fun _ _ => rfl
  let Mn := fun g a k => {n | Made N.id (N.hd k) L.nv (N.msg g a (N.hd k)) (2 ^ (32 + 1 + 13)) n}
  have gv : ∀ g a k, ∀ n ∈ Mn g a k, N.Gives g a k (up g a n) := fun g a k n h =>
    ⟨⟨h.1.1, h.1.2.1, by rw [pa]⟩, fun i l => (h.2.2 i l).imp fun _ e => by rw [pa]; exact e.2.trans (by rw [← h.1.2.1])⟩
  obtain ⟨m, h⟩ := Θ.shut d0 G hon (X := ⋃ g ∈ M L 0, ⋃ a ∈ M L' 1, ⋃ k, (fun n => sh g a (up g a n)) '' Mn g a k)
    ((f L 0).biUnion fun g _ => (f L' 1).biUnion fun a _ => Set.finite_iUnion fun k => (Made.finite ..).image _) (by
      simp only [Set.mem_iUnion]
      rintro _ ⟨g, x, a, y, k, n, z, rfl⟩; exact met g a k _ x.2 y.2 (gv g a k n z))
  refine ⟨m, ?_⟩
  intro c W
  let Q := fun (tb : W.calls.Tab) (z : S.Rec × S.Rec × S.Link × S.Rec) => L.Gives z.1 ∧ L'.Gives z.2.1 ∧ N.Gives z.1 z.2.1 z.2.2.1 z.2.2.2 ∧ W.Asked tb z.1 ∧
    W.Asked tb z.2.1 ∧ W.Named (W.calls.gr tb) [z.1, z.2.1] z.2.2.1 ∧ W.Asked tb z.2.2.2 ∧ ∀ y i, Θ.At (sh z.1 z.2.1 z.2.2.2) y i → c.seals.V9 (tb ∘ c.call) y
  obtain ⟨s1, s2, s3, s4⟩ := N.small
  have nd : ∀ {c' : Fin 2} {t t' : W.calls.Tab}, Wp.Ext (fun w => (W.flds w).length ≤ 2 ∧ (∀ l, w ≠ .other l) ∧ (∀ x i t h d cl, w ≠ .node x i t h d cl) ∧
      ∀ k i p d n (c'' : Fin 2), w = .leaf k i p d (ν (2 * n + c'')) → c'' = c') t t' → (∀ l, t' (.other l) = t (.other l)) ∧
      ∀ x i u h d cl, t' (.node x i u h d cl) = t (.node x i u h d cl) := fun e => ⟨fun l => e.2 _ fun x => x.2.1 l rfl, fun _ _ _ _ _ _ => e.2 _ fun x => x.2.2.1 _ _ _ _ _ _ rfl⟩
  have r : Wp.Reach (fun _ => W.μ) (fun w => (W.flds w).length ≤ 2) (fun _ => none) (2 ^ 101) (1 / 2 ^ 8) fun tb => ∃ z, Q tb z := by
    refine ((L.reach' ν 0 _ m _ fun _ _ _ _ _ => rfl).bind (fun _ => And.left) (by positivity) fun t1 g1 ⟨g, a1, a2, a3⟩ =>
      (L'.reach' ν 1 _ m t1 fun _ _ _ _ _ => g1.2 _ fun x => absurd (x.2.2.2 _ _ _ _ _ _ rfl) (by decide)).bind (fun _ => And.left) (by positivity)
        fun t2 g2 ⟨a, b1, b2, b3⟩ => Wp.Reach.ask (n := 2 ^ 60 + 2 ^ 100 + 1) (ε := 1 / 2 ^ 10 + 1 / 2 ^ 10) (.one (S.key g).1 j) one_le_two (by positivity) fun t3 x3 g3 y3 =>
          Wp.Reach.ask (.pair (W.lk x3) (S.key a).1 j) one_le_two (by positivity) fun t4 x4 g4 y4 => ?_).le (by norm_num) (by norm_num)
    refine ((W.node_reach N.node N.num (N.hd (W.lk x4)) L.nv (N.msg g a (N.hd (W.lk x4))) (j := 13) s4 (fun l _ _ _ _ e => N.inj _ _ _ l e) t4 fun x i u h d cl =>
      (g4.2 (.node x i u h d cl) nofun).trans ((g3.2 (.node x i u h d cl) nofun).trans (((nd g2).2 ..).trans ((nd g1).2 ..)))).mono
        (S' := fun w => (W.flds w).length ≤ 2 ∧ ∀ l, w ≠ .other l) ?_ ?_ ?_ fun _ _ => _root_.id).bind (fun _ => And.left) (by positivity)
      fun t5 g5 ⟨n, n1, n2⟩ => (h _ (by simp only [Set.mem_iUnion]; exact ⟨g, ⟨a1, a2⟩, a, ⟨b1, b2⟩, _, n, n1, rfl⟩) t5 fun l =>
        (g5.2 _ fun x => x.2 l rfl).trans ((g4.2 (.other l) nofun).trans ((g3.2 (.other l) nofun).trans (((nd g2).1 l).trans ((nd g1).1 l))))).mono
        (by rintro _ ⟨_, rfl⟩; exact Nat.zero_le _) le_rfl le_rfl fun t6 g6 v => ⟨(g, a, W.lk x4, up g a n), a2, b2, gv _ _ _ _ n1,
          ((((a3.grow g2).grow g3).grow g4).grow g5).grow g6, (((b3.grow g3).grow g4).grow g5).grow g6,
          .pair (a2.1.2.2.trans hj.1) (b2.1.2.2.trans hj.2) ⟨x3, g6.1 _ _ (g5.1 _ _ (g4.1 _ _ y3)), rfl⟩ ⟨x4, g6.1 _ _ (g5.1 _ _ y4), rfl⟩,
          (n2.grow g6).renv (n1.1.1 ▸ N.node) _, v⟩
    · rintro _ (⟨_, _, l, rfl⟩ | ⟨_, _, _, _, _, _, -, rfl⟩)
      exacts [⟨l, nofun⟩, ⟨le_rfl, nofun⟩]
    · exact (Nat.add_le_add ((Tm.sz_map _ _).trans_le s3) (Nat.add_le_add ((Tm.sz_map _ _).trans_le s2)
        (Nat.mul_le_mul_right _ (Nat.succ_le_succ s1)))).trans (by norm_num)
    · have : ((S.last N.id + 1 : ℕ) : ℝ) ≤ 8 := by exact_mod_cast Nat.succ_le_succ s1
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  obtain ⟨p, a, b, e⟩ := r.run fun tb => (pick (Q tb)).elim idle fun z => out z.1 z.2.1 z.2.2.2
  have om : ∀ {A A' : O → Prop}, (∀ o, A o → A' o) → ∀ p : Wp W.W W.A O, p.Outs A → p.Outs A' := fun k p => by
    induction p with
    | done => exact k _
    | coin _ _ _ ih => exact fun h i => ih i (h i)
    | ask _ _ ih => exact fun h i => ih i (h i)
  refine ⟨p, a.costs (fun _ => _root_.id) (by norm_num), om ?_ _ b, fun k hk => e k fun tb _ q => ?_⟩
  · rintro _ ⟨tb, rfl⟩
    cases x : pick (Q tb) with
    | none => exact .inl rfl
    | some z => exact .inr ⟨_, _, _, _, (pick_mem x).1, (pick_mem x).2.1, (pick_mem x).2.2.1, rfl⟩
  · rw [pick, dif_pos q]
    obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩ := q.choose_spec
    exact hk _ _ _ _ _ x1 x2 x3 x4 x5 x6 x7 x8
end LoggedLedger
