import MergedToy.PinMarks
import MergedToy.NodePlays
import MergedToy.NodeGrinds
import PayingToy.PaidJoin
/-! The three provers, the block, and what the reader of the block proof returns. -/
open Finset Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
namespace MergedToy
open LoggedLedger TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame LoggedLedger.ApprovalProof LoggedLedger.ApprovalProof.Plan WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.NarrowNodeRig GroupKit PayingToy
variable {B K' K1 K ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [Field E] [Algebra E B] [Algebra E K] [IsScalarTower E B K]
  [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] [CharP K 2]
section
variable {C : Car}
/-- The coins of earlier rounds, oldest first. -/
def cf (l : List C.Step) (i : ℕ) : C.Chal := (l.reverse.map (·.ρ)).getD i default
theorem cf_past (x : C.Rec) : ∀ n, ∀ i < n, cf (x.past n) i = (x.st i).ρ
  | n + 1, i, l => by
    rw [cf, Rec.past, List.reverse_cons, List.map_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 l with l | rfl
    · rw [List.getD_append _ _ _ _ (by simpa [past_len] using l)]; exact cf_past x n i l
    · rw [List.getD_append_right _ _ _ _ (by simp [past_len])]; simp [past_len]
/-- The value that a strategy sends after the rounds l. -/
def sent (bd : (ℕ → C.Chal) → C.Body) (l : List C.Step) : C.T := (bd (cf l)).τ l.length
theorem sent_past {bd : (ℕ → C.Chal) → C.Body} (h : ∀ ρ ρ' i, (∀ j < i, ρ j = ρ' j) → (bd ρ).τ i = (bd ρ').τ i) (x : C.Rec) (i) :
    sent bd (x.past i) = (bd fun i => (x.st i).ρ).τ i := by rw [sent, past_len]; exact h _ _ _ (cf_past x i)
end
section
variable {B K ι : Type} [Field B] [Field K] [Algebra F2 K] [Algebra B K] [Fintype B] [Fintype K] [CharP K 2] [Fintype ι] [DecidableEq ι]
  {S : CompiledLine.Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash} (Z : Reads (F.heads is) P)
/-- native_types, for lists of two items. -/
theorem native_two (k : Seal.Kp ι) (dc : Shown S → Data F) (d0 : Data F) (cB : Fintype.card B = 2 ^ 32) (cK : Fintype.card K = 2 ^ 128)
    (cι : Fintype.card ι = 320) : ∃ Θ : Types K B K ι (Fin 128) ℕ (List K) Z, (Θ.Honest' ∧ Nonempty Θ.Ex) ∧ (∀ τ, IsEmpty (Θ.pr τ).Cv) ∧
    (∀ τ y v, Θ.dec τ (Θ.key y) v = dc y) ∧ ∀ y y' : Shown S, Z.Passes (y.fill (dc y)) → Z.Passes (y'.fill (dc y')) →
      ∃ x, Θ.Met x ∧ (∃ i, Θ.At x y i) ∧ ∃ i, Θ.At x y' i := by
  obtain ⟨Y, _, Sg, κ, b, c⟩ := back_exists cB cK
  let β := finBasisOfFinrankEq F2 K (dim7 cK)
  refine ⟨{ Ty := Unit, It := Option (Shown S), Ex := Unit, pr := fun _ => .native fun ρ => ∀ y ∈ ρ, Z.Passes (y.fill (dc y)), ord := fun _ => default
            p := k, ι := .refl _
            em := .of (emb (by simp [cι])) _ _ (fun _ => rfl) fun _ => rfl, sb := emb (by simp [cι]), jb := emb (by simp), e := β, es := β.traceDual
            dual := fun j j' => by rw [β.trace_traceDual_mul]; try simp [eq_comm]
            cards := ⟨cB, cK⟩, Y := Y, Sg := Sg, built := b, κ := κ, key := some, kind := fun _ _ => True, dec := fun _ ρ _ => ρ.elim d0 dc
            eq := fun τ y v _ e => by_contra fun n => one_ne_zero ((if_neg fun h => n (h y rfl)).symm.trans (congrFun e (0 : Fin 1))) },
    ⟨c, ⟨()⟩⟩, fun _ => (inferInstance : IsEmpty Empty), fun _ _ _ => rfl, fun y y' h h' => ?_⟩
  refine (Types.fills _ () (x := [((), [y, y'])]) ⟨List.forall_mem_singleton.2 ?_, ?_⟩ (List.forall_mem_singleton.2 (List.forall_mem_cons.2
    ⟨⟨trivial, 0, funext fun _ => if_pos (by rintro _ ⟨⟩; exact h)⟩, List.forall_mem_singleton.2
      ⟨trivial, 0, funext fun _ => if_pos (by rintro _ ⟨⟩; exact h')⟩⟩))).imp fun _ => .imp_right fun a =>
        ⟨a _ (.head _) _ (.head _), a _ (.head _) _ (.tail _ (.head _))⟩
  · show Nat.clog 2 1 + Nat.clog 2 1 + Nat.clog 2 2 ≤ 32
    simp [Nat.clog_le_iff_le_pow]
  · show 2 * 1 + 0 ≤ _
    norm_num
end
variable {T : Full B K' K1 K ι E Gc Gs Cs Sp Tg} {V : Side K} (r : NRow) (D : Led V) {ek} (dv : Dev T V ek)
variable (T) in
/-- The header of the group and of its approval. -/
noncomputable def hd0 : Hd V := ⟨default, V.par.tid D.x.f.sd, D.x, 0, D.w, ⟨(D.q.y0 0).1 ++ ((D.q.y0 1).1 ++ (D.q.B.1 ++ D.q.B'.1)), by simp⟩,
  T.σ.pcw (V.par.Lk D.k (V.Fk D.z))⟩
theorem rd_left {s : Wd 64} (t : Str) (o : Fin 32) : rdS T.sy (s.1 ++ t) o = hshB T.sy s o := by
  conv_lhs => rw [← byts_rd T.sy (n := 32) s.2, rdS, syms_byts, List.getD_append _ _ _ _ (by simp)]
  exact (List.getD_eq_getElem _ _ (by simp)).trans (List.getElem_ofFn ..)
theorem rd_right {s : Wd 64} (t : Str) (n) : rdS T.sy (s.1 ++ t) (32 + n) = rdS T.sy t n := by
  conv_lhs => rw [← byts_rd T.sy (n := 32) s.2, rdS, syms_byts, List.getD_append_right _ _ _ _ (by simp)]
  simp [rdS]
theorem same0 (hp : V.par.pb D.f.l = false) : GroupKit.Same D.q (port4 T.sy (hd0 T D).outer.1) := by
  have k : ∀ {f : Fin 32 → B} {w}, (∀ o, f o = hshB T.sy w o) → (hshB T.sy).symm f = w := fun h => (Equiv.symm_apply_eq _).2 (funext h)
  refine ⟨fun j l => ⟨?_, Eq.trans ?_ (D.tie.z1 hp j l).symm⟩, k fun o => ?_, k fun o => ?_⟩
  · interval_cases j
    exacts [k fun o => (congrArg _ (Nat.zero_add _)).trans (rd_left _ o), k fun o => (rd_right _ _).trans (rd_left _ o)]
  · refine (congrArg (hshB T.sy).symm (funext fun o => ?_)).trans (hsh_zero T)
    rw [show 128 + o.1 = 32 + (32 + (32 + (32 + o))) by omega]
    exact (rd_right _ _).trans ((rd_right _ _).trans ((rd_right _ _).trans ((congrArg (rdS T.sy · _) (List.append_nil _).symm).trans (rd_right [] _))))
  · rw [show 64 + o.1 = 32 + (32 + o) by omega]; exact (rd_right _ _).trans ((rd_right _ _).trans (rd_left _ o))
  · rw [show 96 + o.1 = 32 + (32 + (32 + o)) by omega]
    exact (rd_right _ _).trans ((rd_right _ _).trans ((rd_right _ _).trans ((congrArg (rdS T.sy · _) (List.append_nil _).symm).trans (rd_left [] o))))
theorem pays (hp : V.par.pb D.f.l = false) : Pays T V (hd0 T D) := by
  refine ⟨?_, by have := D.rng.ins; rwa [show (hd0 T D).x = D.x from rfl, D.xf], D.rng.nums⟩
  rw [show parse T.σ.pcw (hd0 T D).rk.1 = _ from parse_eq _ _]
  exact (same0 D hp).rel D.rel
variable (T) in
noncomputable abbrev S := sys T V D.w r
variable (T) in
noncomputable def spec : Spec (S T r D) := @Spec.std _ (inferInstanceAs (Fintype Mt)) (.plain _) Unit none
noncomputable irreducible_def ba := (plays_app T D.w r dv (hd0 T D) D.k D.z).choose
variable (T) in
noncomputable def lg : Lp (spec T r D) := ⟨.grp, hd0 T D, 0, fun l => (std T V).w.D (hB T.sy T.P.p) .grp ((bg T D.w r (hd0 T D)).τ l.length),
  fun l => good T l.length, rfl, ⟨(by decide : 6 ≤ 7), (by decide : 2 ≤ 8), fun i _ => (by unfold bL; split <;> decide : bL i ≤ 32)⟩,
  ⟨trivial, rfl, rfl⟩, fun l _ => good_half T _⟩
noncomputable def la : Lp (spec T r D) := ⟨.app, hd0 T D, 0, fun l => (std T V).w.D (hB T.sy T.P.p) .app (sent (C := bytes (car T V)) (ba r D dv) l), fun _ _ => ¬ False,
  rfl, ⟨(by decide : 2 ≤ 7), (by decide : 2 ≤ 8), fun _ _ => Nat.zero_le _⟩, ⟨trivial, rfl, rfl⟩, fun l _ => by rw [Law.P_not, Law.P_false]; norm_num⟩
theorem ba_spec : (∀ ρ ρ' i, (∀ j < i, ρ j = ρ' j) → (ba r D dv ρ).τ i = (ba r D dv ρ').τ i) ∧
    (∀ ρ ρ', (ba r D dv ρ).col = (ba r D dv ρ').col ∧ (ba r D dv ρ).salt = (ba r D dv ρ').salt ∧ (ba r D dv ρ).path = (ba r D dv ρ').path) ∧
    (∀ ρ, (ba r D dv ρ).y.2.1 = (hd0 T D).rk.1) ∧ ∀ st nv, (∀ i ≤ 2, (st i).d = (std T V).w.D (hB T.sy T.P.p) .app ((ba r D dv fun i => (st i).ρ).τ i)) →
      Fine T V D.w r 1 ⟨.app, hd0 T D, st, nv⟩ (ba r D dv fun i => (st i).ρ) := by
  rw [ba_def]; exact (plays_app T D.w r dv (hd0 T D) D.k D.z).choose_spec
/-- g and a are records of the two leaf provers. -/
def Pair (g a : (S T r D).Rec) : Prop := (lg T r D).Gives g ∧ (la r D dv).Gives a
variable {r D dv} in
theorem Pair.fine (hp : V.par.pb D.f.l = false) {g a} (h : Pair r D dv g a) :
    Fine T V D.w r 0 g (bg T D.w r (hd0 T D)) ∧ Fine T V D.w r 1 a (ba r D dv fun i => (a.st i).ρ) := by
  obtain ⟨_, _, st, _⟩ := g
  obtain ⟨_, _, sa, _⟩ := a
  obtain ⟨⟨⟨rfl, rfl, rfl⟩, -, u⟩, ⟨rfl, rfl, rfl⟩, -, v⟩ := h
  exact ⟨fine_grp T D.w r (pays D hp) (fun i l => (u i l).1.trans (congrArg (fun n => (std T V).w.D _ Mt.grp ((bg T D.w r (hd0 T D)).τ n)) (past_len _ i)))
    (u 0 (Nat.zero_le _)).2, (ba_spec r D dv).2.2.2 sa _ fun i l => (v i l).1.trans (congrArg ((std T V).w.D (hB T.sy T.P.p) .app) (sent_past (C := bytes (car T V)) (ba_spec r D dv).1 ⟨.app, hd0 T D, sa, 0⟩ i))⟩
variable (hp : V.par.pb D.f.l = false)
include hp in
/-- What the node prover does over the content l: rows, their word, and the body for each list of coins. -/
theorem exNode (l : List (S T r D).Rec) (hd : Hd V) : ∃ (Ω : Fin (63 + 1) → Fin (402 + 1) → K) (nb : (ℕ → Cg T) → (bytes (car T V)).Body),
    (∀ ρ ρ' i, (∀ j < i, ρ j = ρ' j) → (nb ρ).τ i = (nb ρ').τ i) ∧ (∀ ρ ρ', (nb ρ).col = (nb ρ').col ∧ (nb ρ).salt = (nb ρ').salt ∧ (nb ρ).path = (nb ρ').path) ∧
    ∀ g a, l = [g, a] → Pair r D dv g a → (Same (S := S T r D) g (sl T V D.w r l 0 Ω) (bg T D.w r (hd0 T D)) ∧
      Same (S := S T r D) a (sl T V D.w r l 1 Ω) (ba r D dv fun i => (a.st i).ρ)) ∧
      ∀ x : (S T r D).Rec, x.id = .one → x.hd = hd → (∀ i ≤ 5, (x.st i).d = (std T V).w.D (hB T.sy T.P.p) .one ((nb fun i => (x.st i).ρ).τ i)) →
        (x.st 2).cl.1 = ∑ u, ∑ t, (x.st 1).ρ.1.1.2.2.1.2.1 u * Ω u t * (x.st 1).ρ.1.1.2.2.1.2.2 t →
        x.nv 0 = (S T r D).Nat .one hd 0 l (x.past (5 + 1)) → (S T r D).Check x (nb fun i => (x.st i).ρ) := by
  by_cases h : ∃ g a, l = [g, a] ∧ Pair r D dv g a
  swap; · exact ⟨0, fun _ => b0 T V, fun _ _ _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, fun g a e p => absurd ⟨g, a, e, p⟩ h⟩
  obtain ⟨g, a, rfl, p⟩ := h
  obtain ⟨fg, fa⟩ := p.fine hp
  obtain ⟨Wr, z, eq, s1, s2⟩ := rows T V D.w r p.1.1.1 p.2.1.1 fg fa ((ba_spec r D dv).2.2.1 _).symm
  obtain ⟨nb, n1, n2, n3⟩ := (is1 T V D.w r (fun _ => 0) fun _ _ _ => b0 T V).plays T.sp.2 (fun _ _ => id) hd _ Wr z eq
  refine ⟨(rebase (T.M1 T.co1) T.A.1).word Wr (0 : Fin 1), nb, n1, n2, fun g' a' e _ => ?_⟩
  obtain ⟨rfl, rfl⟩ : g = g' ∧ a = a' := by simpa using e
  have mv : ∀ {x : (bytes (car T V)).Rec} {b b' : (bytes (car T V)).Body}, Same (S := (framed (R0 T V D.w r) (std T V).w).sys) x b b' → Same (S := S T r D) x b b' :=
    fun h => by
      rw [Same, Sys.rpos, last_eq, pos_eq] at h
      rw [Same, Sys.rpos, show (S T r D).last _ = _ from last_eq T V D.w r (mix T V) (gam T V D.w r) (sl T V D.w r) _,
        show (S T r D).pos _ = _ from pos_eq T V D.w r (mix T V) (gam T V D.w r) (sl T V D.w r) _]
      exact h
  refine ⟨⟨mv s1, mv s2⟩, fun x i1 i2 d ev nv => (check_iff T V D.w r).1 (n3 x i1 i2 d ev (nv.trans ?_))⟩
  rfl
noncomputable irreducible_def om (l hd) := (exNode r D dv hp l hd).choose
noncomputable irreducible_def nb (l hd) := (exNode r D dv hp l hd).choose_spec.choose
theorem nb_spec (l hd) : let Ω := om r D dv hp l hd; let nb := nb r D dv hp l hd
    (∀ ρ ρ' i, (∀ j < i, ρ j = ρ' j) → (nb ρ).τ i = (nb ρ').τ i) ∧ (∀ ρ ρ', (nb ρ).col = (nb ρ').col ∧ (nb ρ).salt = (nb ρ').salt ∧ (nb ρ).path = (nb ρ').path) ∧
    ∀ g a, l = [g, a] → Pair r D dv g a → (Same (S := S T r D) g (sl T V D.w r l 0 Ω) (bg T D.w r (hd0 T D)) ∧
      Same (S := S T r D) a (sl T V D.w r l 1 Ω) (ba r D dv fun i => (a.st i).ρ)) ∧
      ∀ x : (S T r D).Rec, x.id = .one → x.hd = hd → (∀ i ≤ 5, (x.st i).d = (std T V).w.D (hB T.sy T.P.p) .one ((nb fun i => (x.st i).ρ).τ i)) →
        (x.st 2).cl.1 = ∑ u, ∑ t, (x.st 1).ρ.1.1.2.2.1.2.1 u * Ω u t * (x.st 1).ρ.1.1.2.2.1.2.2 t →
        x.nv 0 = (S T r D).Nat .one hd 0 l (x.past (5 + 1)) → (S T r D).Check x (nb fun i => (x.st i).ρ) := by
  rw [om_def, nb_def]; exact (exNode r D dv hp l hd).choose_spec.choose_spec
noncomputable def ln : Np (spec T r D) where
  id := .one
  hd k := {hd0 T D with nm := k}
  msg g a hd l ν := ((std T V).w.D (hB T.sy T.P.p) .one (sent (C := bytes (car T V)) (nb r D dv hp [g, a] hd) l),
    ∑ u, ∑ t, (cf (C := bytes (car T V)) l 1).1.1.2.2.1.2.1 u * om r D dv hp [g, a] hd u t * (cf (C := bytes (car T V)) l 1).1.1.2.2.1.2.2 t, ν)
  nv g a hd l _ := (S T r D).Nat .one hd 0 [g, a] l
  node := nofun
  num := rfl
  small := ⟨(by decide : 5 ≤ 7), (by decide : 2 ≤ 8), (by decide : 4 ≤ 8), fun i _ => (by unfold LoggedLedger.one; dsimp only; split <;> decide : LoggedLedger.one.b i ≤ 32)⟩
  inj _ _ _ _ _ _ e := (Prod.mk.inj (Prod.mk.inj e).2).2
/-- Records of the three provers. -/
def Trio (g a n : (S T r D).Rec) : Prop := Pair r D dv g a ∧ ∃ k, (ln r D dv hp).Gives g a k n
variable {r D dv hp} in
theorem Trio.node {g a n} (h : Trio r D dv hp g a n) : n.id = .one ∧ (S T r D).Check n (nb r D dv hp [g, a] n.hd fun i => (n.st i).ρ) ∧
    (n.st 2).cl.1 = ∑ u, ∑ t, (n.st 1).ρ.1.1.2.2.1.2.1 u * om r D dv hp [g, a] n.hd u t * (n.st 1).ρ.1.1.2.2.1.2.2 t := by
  obtain ⟨p, k, ⟨i1, -, i3⟩, m⟩ := h
  obtain ⟨s1, -, s3⟩ := nb_spec r D dv hp [g, a] n.hd
  obtain ⟨_, e⟩ := m 2 (by show 2 ≤ 5; decide)
  have ev := congrArg (·.2.1) e
  dsimp only [ln] at ev
  rw [cf_past n 2 1 one_lt_two] at ev
  exact ⟨i1, (s3 g a rfl p).2 n i1 rfl (fun i l => (m i l).elim fun _ e => (congrArg (·.1) e).trans (congrArg ((std T V).w.D (hB T.sy T.P.p) .one) (sent_past (C := bytes (car T V)) s1 n i))) ev (congrFun i3 0), ev⟩
end MergedToy
