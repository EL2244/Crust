import MaskedHiding.LeafCompleteness
import MaskedHiding.LeafFedCongruence
import Reproof.SingleAttempt
open Finset Classical Module Polynomial
noncomputable section
namespace MaskedHiding.LeafRounds.Sched
open Reproofs Law
variable {F K : Type} [Field F] [Field K] [Algebra (ZMod 2) F] [Algebra F K] [Algebra (ZMod 2) K] {P : Prog F K}
  {L : Type} [Field L] [Algebra F L] {J Val M T Nn Sn St V : Type} [AddCommGroup V]
  (Z : Sched P L J Val M T Nn Sn St V) [Finite F] [Finite L] [Finite K] (x : Fin 8 → K)

theorem hOf_cons (a cs j) (l : j + 1 < cs.length) : Z.hOf (a :: cs) j = Z.hOf cs j := by
  simp only [hOf, List.reverse_cons]; rw [List.getElem?_append_left (by simpa)]
theorem hOf_new (a cs j) (l : cs.length = j + 1) : Z.hOf (a :: cs) j = Z.co a := by
  simp only [hOf, List.reverse_cons]; rw [List.getElem?_append_right (by simp [l])]; simp [l]
theorem xiOf_cons (a cs) (l : cs ≠ []) : Z.xiOf (a :: cs) = Z.xiOf cs := by
  simp only [xiOf, List.reverse_cons]
  rw [List.getElem?_append_left (by simpa [List.length_pos_iff] using l)]

def Ag (cs : List Val) (h : ℕ → Ans K) : Prop := ∀ j < cs.length - 1, Z.hOf cs j = h j

theorem msg_eq {h ξ} {pt : T ↪ J} (md u m) (cs) (a : Z.Ag cs h) (b : cs ≠ [] → Z.xiOf cs = ξ)
    (c : Z.tp ≤ cs.length → Z.pts (pre cs Z.tp) = pt) :
    (Z.prover x md u).msg m cs = Z.out cs (view (P.fed Z.pF x ξ h) pt md u m) := by
  by_cases e : cs = []
  · simp [prover, out, e]
  simp only [prover, b e]
  by_cases l : cs.length ≤ P.q + 24
  · simp only [out, if_neg e, if_pos l, P.sel_c a Z.pF x ξ _ pt]
  have f : P.fed Z.pF x ξ (Z.hOf cs) = P.fed Z.pF x ξ h := by
    have := P.hq
    rw [P.fed_c a Z.pF x ξ (by omega), P.lc_c a 3 23 (by omega)]; rfl
  rw [f]
  by_cases k : cs.length < Z.tp
  · simp only [out, if_neg e, if_neg l, if_pos k]; rfl
  · rw [c (by omega)]

theorem reads {h ξ} {pt : T ↪ J} (md u m) : ∀ cs, Z.Ag cs h → (cs ≠ [] → Z.xiOf cs = ξ) →
    (Z.tp ≤ cs.length → Z.pts (pre cs Z.tp) = pt) →
    msgs ((Z.prover x md u).msg m) cs = msgs (Z.out · (view (P.fed Z.pF x ξ h) pt md u m)) cs
  | [], a, b, c => by simp only [msgs, fed, Z.msg_eq x md u m [] a b c]
  | y :: cs, a, b, c => by
    have := reads (h := h) (ξ := ξ) (pt := pt) md u m cs (fun j l => by rw [← a j (by simp; omega), Z.hOf_cons _ _ _ (by omega)])
      (fun e => by rw [← b (by simp), Z.xiOf_cons _ _ e])
      fun l => by rw [← c (by simp; omega), pre_cons _ _ _ l]
    exact congrArg₂ List.cons (Z.msg_eq x md u m _ a b c) this

theorem passing : ∀ cs, (Z.iop x).InP cs → P.Passing (cs.length - 1) (Z.hOf cs)
  | [], _ => fun i l => by simp at l
  | y :: cs, p => fun i l => by
    have ih := passing cs p.1
    simp only [List.length_cons] at l
    refine P.Ok_congr (h := Z.hOf cs) (fun j k => (Z.hOf_cons _ _ _ (by omega)).symm) _ ?_
    by_cases e : cs.length = i + 1
    · rw [Z.hOf_new _ _ _ e]; exact p.2.1.2.1 i e
    · rw [Z.hOf_cons _ _ _ (by omega)]; exact ih i (by omega)

theorem ok23 (h) (c : Ans K) : P.Ok (P.q + 23) h c ↔ ∀ l, ¬ InL (c l) :=
  ⟨And.left, fun a => ⟨a, fun j e => by rw [show j = 23 by omega]; simp [Leaf.Test]⟩⟩

theorem plan (y) : ∀ cs, (Z.iop x).Plan y cs → P.q + 24 < cs.length → Z.hOf cs (P.q + 23) = Z.co y
  | [], _, l => by simp at l
  | c :: cs, p, l => by
    simp only [List.length_cons] at l
    by_cases e : cs.length = P.q + 24
    · rw [Z.hOf_new _ _ _ e, p.2 e]
    · rw [Z.hOf_cons _ _ _ (by omega), plan y cs p.1 (by omega)]

variable (hF : Nat.card F = 2 ^ 16) (hK : Nat.card K = 2 ^ 128)
include hF hK
theorem ext {cs} (p : (Z.iop x).InP cs) {c : Ans K} (hc : ∀ l, ¬ InL (c l)) : ∃ h, Z.Ag cs h ∧
    P.Good (P.q + 24) h ∧ h (P.q + 23) = if P.q + 24 < cs.length then Z.hOf cs (P.q + 23) else c := by
  have q := Z.passing x cs p
  split_ifs with l
  · exact ⟨_, fun _ _ => rfl, P.good hF le_rfl fun i k => q i (by omega), rfl⟩
  · obtain ⟨h, a, b⟩ := P.extend hF hK q (P.q + 23 - (cs.length - 1))
    rw [show cs.length - 1 + (P.q + 23 - (cs.length - 1)) = P.q + 23 by omega] at b
    exact ⟨_, fun j k => by rw [Function.update_of_ne (by omega), a j k],
      P.good hF le_rfl (b.step _ ((ok23 h c).mpr hc)), Function.update_self ..⟩

variable [IsScalarTower (ZMod 2) F K] [Fintype T] (hT : Fintype.card T ≤ 31)
include hT
omit hF in
theorem law_at {cs h} (a : Z.Ag cs h) (g : P.Good (P.q + 24) h) {md u}
    (ho : md.elim (P.Valid x (P.wit u)) fun β => h (P.q + 23) 0 = β) :
    (unif _).map (fun m => msgs ((Z.prover x md u).msg m) cs)
      = (sim (P.fed Z.pF x (Z.xiOf cs) h) (Z.pts (pre cs Z.tp))).map fun v => msgs (Z.out · v) cs := by
  have o : Ok (P.fed Z.pF x (Z.xiOf cs) h) md u := by
    rcases md with _ | β
    · exact P.complete _ _ _ _ ho (P.good_eq h g)
    · show P.lc h 3 23 0 = β
      rw [P.lc3]; exact ho
  have := view_law _ (Z.pts (pre cs Z.tp)) md u (P.good_fed Z.pF x (Z.xiOf cs) h hK g)
    (P.interp_fed _ _ _ _ hT _ (Z.pF.injective.comp (Z.pts _).injective)) o
  simp only [Z.reads x md u _ cs a (fun _ => rfl) fun _ => rfl]
  exact ext_E fun f => by simpa using congrArg (fun l => Law.E l fun v => f (msgs (Z.out · v) cs)) this

omit hF hK hT in
theorem cols (md u) : (Z.iop x).Cols (Z.prover x md u) := by
  refine ⟨fun j => P.col_unif _ _ _ _ u j, fun m cs j a e => ?_⟩
  simp only [iop, Prover.view, List.head?_cons, Option.bind_some, prover, out] at e
  split_ifs at e <;> simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq] at e
  by_cases k : ∃ t, Z.pts (pre cs Z.tp) t = j
  · obtain ⟨t, rfl⟩ := k
    rw [(Z.pts _).injective.extend_apply] at e
    exact Option.some.inj e
  · rw [Function.extend_apply' _ _ _ k] at e; cases e

theorem hypWI {m : ℝ} (hk : Universal Z.key) (hs : ∀ s, Z.salt.w s ≤ m) : (Z.iop x).HypWI m :=
  ⟨hk, hs, fun u _ => Z.cols x none u, fun u u' cs a b p _ => by
    obtain ⟨h, e, g, -⟩ := Z.ext x hF hK p Z.y0.2.2
    exact (Z.law_at x hK hT e g (md := none) a).trans (Z.law_at x hK hT e g (md := none) b).symm⟩

theorem hyp {m : ℝ} (hk : Universal Z.key) (hs : ∀ s, Z.salt.w s ≤ m)
    (hn : ∀ i < Z.n, ∀ j < Z.n, Z.num i = Z.num j → i = j) : (Z.iop x).Hyp m :=
  ⟨hk, hs, fun u _ => Z.cols x none u, fun y _ => Z.cols x _ 0, by have := Z.htp; show P.q + 24 < Z.n; omega, hn,
    fun cs (l : cs.length = P.q + 24) => funext fun y => by
      simp only [iop, l, lt_irrefl, false_imp_iff, and_true, ← ok23 (P := P) (Z.hOf cs), eq_iff_iff]
      exact and_congr_right' ⟨fun a => a _ rfl, fun a i e => by rwa [show i = P.q + 23 by omega]⟩,
    fun u y cs a b p q _ => by
      obtain ⟨h, e, g, k⟩ := Z.ext x hF hK p b.2
      refine (Z.law_at x hK hT e g (md := none) a).trans (Z.law_at x hK hT e g (md := some (Z.co y 0)) ?_).symm
      show h _ 0 = _
      rw [k]; split_ifs with l
      · rw [Z.plan x y cs q l]
      · rfl⟩

omit hF hK hT in
theorem fed_early (v : Vw P.shape F L K T) : ∀ cs : List Val, cs.length ≤ P.q + 24 →
    fed (Z.out · v) cs = fed (Z.out · ((v.1.1, 0), 0)) cs
  | [], _ => rfl
  | y :: cs, l => by
    simp only [List.length_cons] at l
    rw [fed, fed, fed_early v cs (by omega)]
    congr 1
    simp only [out, if_pos (show cs.length ≤ P.q + 24 by omega), Prog.sel,
      if_neg (show ¬ cs.length - 1 = P.q + 23 by omega)]

omit hT in
theorem e_unif (md u) {cs} (p : (Z.iop x).InP cs) (l : cs.length = P.q + 24) : UnifGiven (unif _)
    (fun m => fed ((Z.prover x md u).msg m) cs) fun m => ((Z.prover x md u).msg m cs).elim Prod.snd 0 := by
  obtain ⟨h, e, g, -⟩ := Z.ext x hF hK p Z.y0.2.2
  have r := fun m => List.cons.inj (Z.reads x md u m cs e (fun _ => rfl) fun _ => rfl)
  have n : cs ≠ [] := by rintro rfl; simp at l
  simp only [fun m => (r m).1, fun m => (r m).2.trans (Z.fed_early _ cs l.le)]
  simp only [out.eq_1 Z cs, if_neg n, if_pos l.le, Sum.elim_inl, Prog.sel, l, Nat.add_one_sub_one, if_true, le_refl]
  exact (e_given _ md u (P.good_fed Z.pF x (Z.xiOf cs) h hK g)).comp fun a => fed (Z.out · ((a, 0), 0)) cs

omit hT in
theorem mass {Wd Dg Rc : Type} (H : Hsh Z.Msg Val Nn St Wd J (Col P.shape F L K) V Dg Rc) [LinearOrder Nn]
    (hA : Z.AbsorbsE H) : Mass (Z.iop x) H (Z.iop x).s (1 / 2 ^ 384) := by
  obtain ⟨enc, he⟩ := hA
  refine ⟨fun m => enc (m.elim Prod.snd 0), he, fun u cs ms w _ p l => ?_⟩
  have := (Z.e_unif x hF hK none u p l).E fun a b => if a = ms ∧ enc b = w then (1 : ℝ) else 0
  unfold Pr
  rw [← E_mul]
  refine le_of_eq_of_le (by convert this <;> rfl) (E_mono _ fun m => ?_)
  split_ifs with k
  · have k' : fed ((Z.prover x none u).msg m) cs = ms := k
    simp only [k', true_and, mul_one]
    by_cases ex : ∃ b, enc b = w
    · obtain ⟨b, rfl⟩ := ex
      have := (unif (K × K × K)).w_eq b
      rw [w_unif, Nat.card_prod, Nat.card_prod, hK] at this
      refine le_of_eq (Eq.trans ?_ (this.symm.trans (by rw [← pow_add, ← pow_add, Nat.cast_pow, one_div]; rfl)))
      exact E_congr _ fun a => by simp
    · exact E_le _ fun b => by rw [if_neg fun e => ex ⟨b, e⟩]; positivity
  · have k' : ¬ fed ((Z.prover x none u).msg m) cs = ms := k
    simp [k']
end MaskedHiding.LeafRounds.Sched
