import PaidCells.MergedMarks
import PaidCells.NodeInFormat
/-! The three provers (two leaf provers and the node prover), and what their records satisfy. -/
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
open PayingToy (Led)
variable {T : Full B K' K1 K ι E Gc Gs Cs Sp Tg} {V : Side K} (r : NRow) (D : Led V) {ek} (dv : Dev T V ek)
theorem pays (hp : V.par.pb D.f.l = false) : Pays T V D.w (hd0 T D) := MergedToy.pays D hp
variable (T) in
theorem i1 : T.IsOne (C := car T V) T.κ1 (·.1.1.2) (·.1) 0 (std T V) (SK T V D.w r) .one := is1 T V D.w r _ _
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
        x.nv 0 = (S T r D).Nat .one hd 0 l (x.past (5 + 1)) → ((i1 T r D).nf.lay rfl).Range x ∧
          (S T r D).Check x (nb fun i => (x.st i).ρ) ∧ ∃ u ys, ((i1 T r D).nf.lay rfl).Shows x u ys (nb fun i => (x.st i).ρ) := by
  by_cases h : ∃ g a, l = [g, a] ∧ Pair r D dv g a
  swap; · exact ⟨0, fun _ => b0 T V, fun _ _ _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, fun g a e p => absurd ⟨g, a, e, p⟩ h⟩
  obtain ⟨g, a, rfl, p⟩ := h
  obtain ⟨fg, fa⟩ := p.fine hp
  obtain ⟨Wr, z, eq, s1, s2⟩ := rows T V D.w r p.1.1.1 p.2.1.1 fg fa ((ba_spec r D dv).2.2.1 _).symm
  obtain ⟨nb, n1, n2, n3⟩ := (i1 T r D).plays' T.sp.2 (fun _ _ => id) hd _ Wr z eq
  refine ⟨(rebase (T.M1 T.co1) T.A.1).word Wr (0 : Fin 1), nb, n1, n2, fun g' a' e _ => ?_⟩
  obtain ⟨rfl, rfl⟩ : g = g' ∧ a = a' := by simpa using e
  have mv : ∀ {x : (bytes (car T V)).Rec} {b b' : (bytes (car T V)).Body}, Same (S := (framed (R0 T V D.w r) (std T V).w).sys) x b b' → Same (S := S T r D) x b b' :=
    fun h => by
      rw [Same, Sys.rpos, last_eq, pos_eq] at h
      rw [Same, Sys.rpos, show (S T r D).last _ = _ from last_eq T V D.w r (mix T V) (gam T V D.w r) (sl T V D.w r) _,
        show (S T r D).pos _ = _ from pos_eq T V D.w r (mix T V) (gam T V D.w r) (sl T V D.w r) _]
      exact h
  refine ⟨⟨mv s1, mv s2⟩, fun x i1 i2 d ev nv => n3 x i1 i2 d ev (nv.trans ?_)⟩
  rfl
noncomputable irreducible_def om (l hd) := (exNode r D dv hp l hd).choose
noncomputable irreducible_def nb (l hd) := (exNode r D dv hp l hd).choose_spec.choose
theorem nb_spec (l hd) : let Ω := om r D dv hp l hd; let nb := nb r D dv hp l hd
    (∀ ρ ρ' i, (∀ j < i, ρ j = ρ' j) → (nb ρ).τ i = (nb ρ').τ i) ∧ (∀ ρ ρ', (nb ρ).col = (nb ρ').col ∧ (nb ρ).salt = (nb ρ').salt ∧ (nb ρ).path = (nb ρ').path) ∧
    ∀ g a, l = [g, a] → Pair r D dv g a → (Same (S := S T r D) g (sl T V D.w r l 0 Ω) (bg T D.w r (hd0 T D)) ∧
      Same (S := S T r D) a (sl T V D.w r l 1 Ω) (ba r D dv fun i => (a.st i).ρ)) ∧
      ∀ x : (S T r D).Rec, x.id = .one → x.hd = hd → (∀ i ≤ 5, (x.st i).d = (std T V).w.D (hB T.sy T.P.p) .one ((nb fun i => (x.st i).ρ).τ i)) →
        (x.st 2).cl.1 = ∑ u, ∑ t, (x.st 1).ρ.1.1.2.2.1.2.1 u * Ω u t * (x.st 1).ρ.1.1.2.2.1.2.2 t →
        x.nv 0 = (S T r D).Nat .one hd 0 l (x.past (5 + 1)) → ((i1 T r D).nf.lay rfl).Range x ∧
          (S T r D).Check x (nb fun i => (x.st i).ρ) ∧ ∃ u ys, ((i1 T r D).nf.lay rfl).Shows x u ys (nb fun i => (x.st i).ρ) := by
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
theorem Trio.node {g a n} (h : Trio r D dv hp g a n) : n.id = .one ∧ (let b := nb r D dv hp [g, a] n.hd fun i => (n.st i).ρ
      ((i1 T r D).nf.lay rfl).Range n ∧ (S T r D).Check n b ∧ ∃ u ys, ((i1 T r D).nf.lay rfl).Shows n u ys b) ∧
    (n.st 2).cl.1 = ∑ u, ∑ t, (n.st 1).ρ.1.1.2.2.1.2.1 u * om r D dv hp [g, a] n.hd u t * (n.st 1).ρ.1.1.2.2.1.2.2 t := by
  obtain ⟨p, k, ⟨i1, -, i3⟩, m⟩ := h
  obtain ⟨s1, -, s3⟩ := nb_spec r D dv hp [g, a] n.hd
  obtain ⟨_, e⟩ := m 2 (by show 2 ≤ 5; decide)
  have ev := congrArg (·.2.1) e
  dsimp only [ln] at ev
  rw [cf_past n 2 1 one_lt_two] at ev
  exact ⟨i1, (s3 g a rfl p).2 n i1 rfl (fun i l => (m i l).elim fun _ e => (congrArg (·.1) e).trans (congrArg ((std T V).w.D (hB T.sy T.P.p) .one) (sent_past (C := bytes (car T V)) s1 n i))) ev (congrFun i3 0), ev⟩
end MergedToy.OnCells
