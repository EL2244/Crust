import ClearCoins.Proofs.GrabParts
import ClearCoins.Proofs.GrabHops
import Authority.AuthorityProofs.Join
/-! The game, for Grab. -/
open Finset Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
open TapeTheorems _root_.ByteValidator.Core CallFormat
namespace Play
variable {W : Warden} {U T N : ℕ} {P : Play W.1 U} (R : PartsI W) {ω : Tape T} {τ : Fin N → Tape T}
theorem pointI (F : P.Fair) (sd : ∀ x r, P.Ends (P.eff ω) x r → R.Sound x.c x.files) (inv : R.I T (Core.tab P.ask ω T)) (cl : CleanLinks P.ask0 (P.eff ω))
    (nf : ¬ (ifL P R.1 T).Fail P.ask (clr false) ω τ) (na : ¬ (ifA P R.1 T).Fail P.ask (clr true) ω τ) (np : ¬ P.Pairs (P.eff ω) τ) :
    P.Grab (P.eff ω) → ∃ o R, P.Ends (P.eff ω) o R ∧ Loose vk (W.hm o.files) P.Y := by
  rintro ⟨x, r, en, ft, rb⟩
  replace sd := sd x r en
  have nw : ¬ P.Wide (P.eff ω) τ true := fun y => np ⟨x, r, en, .inr (y.mono fun _ => .inr)⟩
  obtain ⟨ch, os, ⟨pa, e⟩, d, sh, led⟩ := R.glue2 _ _ _ _ _ _ en.2
  let Kn := fun s => x.N.Clear x.c x.bs s ∨ (∃ ω', P.Seen (P.eff ω) τ true ω' ∧ P.Known ω' s) ∨ Spelled 0 (P.Row (P.eff ω) τ) s
  refine (led _ Kn (P.Known (P.eff ω)) (fun s => x.N.Clear x.c x.bs s ∨ P.Known (P.eff ω) s) (P.Opens (P.eff ω) (W.hm x.files)) ft (fun o mo j l => ?_) (fun _ => .inr)
    (fun s y => ⟨y.imp_right fun y => .inl ⟨_, .inl rfl, x, r, en, .inl ⟨ch, pa, y⟩⟩, y.imp_right fun y => ⟨x, r, en, .inl ⟨ch, pa, y⟩⟩⟩)
    (fun ⟨s, s', a, b, z, u⟩ => np ⟨x, r, en, .inr ⟨s, s', a, b, z, by simpa [List.take_take] using congrArg (List.take 60) u⟩⟩) (fun y => np ⟨x, r, en, .inl y⟩) _ (rb ch pa)).elim
    fun m ⟨k, _, ⟨u, y, c⟩, l, k', l', o⟩ => ⟨_, r, en, u, k, k', l, l', y ▸ o.imp_right fun ⟨n, u', a1, a2, a3, a4⟩ => ⟨u', fun e => (c n a1).elim (· (e ▸ a2)) (· a3), a4⟩⟩
  have : Nonempty Body := ⟨⟨[], [], fun _ => [], fun _ => []⟩⟩
  choose! β bb b5 using sh T _ inv (fun p => by rcases P.tab_rel ω p T with ⟨x, y⟩ | ⟨j, x, y, -⟩ <;> rw [x, y]; exact congrArg some (P.eff_0 ω j).symm) (fun p u => by
    rcases P.tab_rel ω p T with ⟨x, y⟩ | ⟨j, x, y, rfl⟩ <;> rw [x, y]
    refine congrArg some (P.eff_free (by_contra fun v => u ?_)).symm
    obtain ⟨_, -, _, _, v, -⟩ := F.set en j.2 v
    obtain ⟨_, _, _, _, v, -⟩ := gb_abs v rQa_len
    rw [show P.pt _ _ = _ from v]; exact (by decide : (4 : Byte) < 32)) sd (P.Known (P.eff ω)) (fun s y => ⟨x, r, en, .inr (.inr y)⟩) o mo
  have b1 := fun j l => (bb j l).1
  obtain ⟨_, _, is⟩ := (d o mo).1.is
  have g : P.Good (P.eff ω) false (R.L.pub o) := ⟨⟨x, r, en, (e ▸ List.mem_map_of_mem mo : _ ∈ r.octets)⟩, fun t lt m _ => by_contra fun v => by
    obtain ⟨_, -, _, _, v, u, -⟩ := F.set en lt v
    obtain ⟨i, li, z⟩ := List.getElem_of_mem m
    rw [← List.getD_eq_getElem _ [], Leaf0.pt_eq] at z
    replace li : i < 7 := li.trans_eq ((List.length_map _).trans is.len.2)
    have := is.lens
    rw [← gb_inj' (P.G_eq (P.eff ω) T ▸ cl.one.inj T :) roles.2.2.2 rQa_len (is.stp i li).choose_spec.1 v z] at u
    simp only [List.length_append, lk_len, qs_len this.2.1 li] at u
    omega, fun i n u p m => by
    rw [Leaf0.pt_eq, P.G_eq] at u
    rw [(d o mo).1.dp] at m
    rw [P.G_eq]
    split_ifs at m with l
    exacts [(d o mo).1.early (P.G_eq (P.eff ω) T ▸ cl.one.ord :) i l p m n u, (List.not_mem_nil m).elim],
    fun j l => ⟨fun p m => ⟨_, (b1 j l).2.2.2 p m⟩, fun i u => ⟨_, (b1 j l).2.2.1 i u⟩⟩⟩
  obtain ⟨s, h⟩ := steps (R := R.1) g (d o mo).1
  have okk := (d o mo).1.2.2
  have seen : ∀ {a} j k, k.1 < Core.reads P.ask (clr false) (P.want' false) ω τ j → P.Seen (P.eff ω) τ a (P.eff (Core.rerun P.ask (clr false) ω j (τ k))) :=
    fun j k l => .inr ⟨false, Bool.false_le _, j, k, P.reads_eq ω τ _ j ▸ l, (P.rerun_eq ..).symm⟩
  obtain ⟨f, nb, big, src⟩ : (ifL P R.1 T).Known P.ask (clr false) ω τ (o, s) j (β j) := not_not.1 fun n => nf ⟨cl.one, fun j k l x => nw (x.mono fun s y =>
    .inl (y.elim (⟨_, .inl rfl, ·⟩) (⟨_, seen j k l, ·⟩))), (o, s), β, h, fun c m => ⟨b1 c (mem_range.1 m),
      (h.raw 6).symm ▸ ⟨okk 6 (by decide), (bb c (mem_range.1 m)).2.2.1⟩⟩, j, mem_range.2 l, n⟩
  let S := Core.cover P.ask (clr false) (P.want' false) ω τ (s 0) (Core.reads P.ask (clr false) (P.want' false) ω τ (s 0))
  let k := fun p => R.L.keep o.κ o.six ((β j).m 1) ((β j).m 6) p (f p)
  refine ⟨_, _, (bb j l).2.2.2, (R.L.know o.κ _ (β j).c1 (β j).rt f).run (fun i => (β j).m (i + 1)) o.an (fun i u => okk i (by omega))
    (fun i u => h.raw ⟨i, by omega⟩ ▸ nb ⟨i, by omega⟩ fun e => u.ne (congrArg Fin.val e)) {p ∈ range (2 ^ 16) | p ∈ S ∧ k p}
    (fun p m => ⟨mem_range.1 (mem_filter.1 m).1, (mem_filter.1 m).2.2⟩) (big.trans_le (Law.P_mono _ fun a x => ⟨x.2.1, fun p m =>
      mem_filter.2 ⟨mem_range.2 ((R.L.places_ok a).2 p m), x.1 m, x.2.2 p m⟩⟩)) (bb j l).2.1 Kn fun _ y => .inr <| .inr fun a m =>
      ⟨x, r, _, s 0, j, _, _, f, en, g, by rw [h.pts, h.pt]; rfl, (b1 j l).2.2.1 0 (by decide), (b1 j l).2.2.1 5 (by decide), by
        rw [reads_eq, cover_eq]
        refine ⟨fun p u => ?_, ?_⟩
        · obtain ⟨k, v, o', b', h', e', x, y, z⟩ := src p u
          refine ⟨_, seen _ k v, ?_⟩
          have := x.2.2.2 p (Gd.raw h' 6 ▸ y :)
          rw [Octet.Col, under_eq (o := R.L.pub o'.1) (o' := R.L.pub o) ((R.L.pt_eq o'.1 0).trans ((h'.pt 0).symm.trans ((congrArg (fun t : Fin T => P.pt _ t) e').trans
            (((P.eff_loc _ _ _ (same_rerun ω (s 0) (τ k))).pt (ask := P.ask0)).symm.trans ((h.pt 0).trans (R.L.pt_eq o 0).symm)))))] at this
          exact z ▸ this
        · have := y a m
          rwa [show ((({p ∈ range (2 ^ 16) | p ∈ S ∧ k p} : Finset ℕ)) : Set ℕ) = {p ∈ S | W.keep x.files (R.L.pub o) ((β j).m 1) ((β j).m 6) p (f p)} from
            Set.ext fun p => by
              rw [(d o mo).2, mem_coe, mem_filter]
              exact and_iff_right_of_imp fun ⟨⟨_, _, u⟩, _⟩ => mem_range.2 u.1.1] at this⟩, fun lt => ?_⟩
  obtain ⟨a, ⟨a1, a2, a3, a4⟩, _, a5, a6, a7, a8⟩ := b5 j l lt
  exact a1 ▸ a8 ▸ opens R.1 F cl na nw en a2 a3 a4 ⟨a1 ▸ a5, a6, a7⟩
theorem oneI (F : P.Fair) (N0 : 0 < N) : let μ := Core.U (Tape T × (Fin N → Tape T))
    μ.P (fun z => P.Grab (P.eff z.1)) ≤ μ.P (fun z => ∃ x r, P.Ends (P.eff z.1) x r ∧ ¬ R.Sound x.c x.files) + μ.P (fun z => ∃ o R, P.Ends (P.eff z.1) o R ∧ Loose vk (W.hm o.files) P.Y) +
      (T / 2 ^ 130 + 28 * (T + 1) ^ 2 / 2 ^ 256 + T / (4 * N) + (T * mA + T * 1024 / N)) + μ.P fun z => P.Pairs (P.eff z.1) z.2 := by
  intro μ
  have fst : ∀ E : Tape T → Prop, μ.P (fun z => E z.1) = (Core.U (Tape T)).P E := fun E => (E_pair _).trans (Law.E_congr _ fun ω => Law.E_const _ (ind (E ω)))
  have a := (fst _).trans_le ((keeps (ask := P.ask) R.I R.start R.old (fun _ => by positivity) R.new).trans
    (sum_le_card_nsmul _ _ (1 / 2 ^ 133 + (4 * T + 3) / 2 ^ 256 : ℝ) fun j _ => by have : (j.1 : ℝ) ≤ T := Nat.cast_le.2 j.2.le; gcongr))
  have c := (fst _).trans_le (cleanLinks_le P.ask0 P.eff_loc P.eff_0)
  have d := (ifL P R.1 T).bound (ask := P.ask) mL0 N0 (P.reads_le false)
  have e := (ifA P R.1 T).bound (ask := P.ask) mA0 N0 (P.reads_le true)
  have := (μ.P_mono (A := fun z => P.Grab (P.eff z.1)) fun z y => by_contra fun n => by
    simp only [not_or, not_not] at n
    exact n.1.1.2 (pointI R F (fun x r e => not_not.1 fun u => n.1.1.1 ⟨x, r, e, u⟩) (not_not.1 fun u => n.1.2.1.1.1 ⟨T, le_rfl, u⟩) n.1.2.1.1.2 n.1.2.1.2 n.1.2.2 n.2 y)).trans
    ((μ.P_or _ fun z => P.Pairs (P.eff z.1) z.2).trans (add_le_add ((μ.P_or _ _).trans (add_le_add (μ.P_or (fun z => ∃ x r, P.Ends (P.eff z.1) x r ∧ ¬ R.Sound x.c x.files)
      fun z => ∃ o R, P.Ends (P.eff z.1) o R ∧ Loose vk (W.hm o.files) P.Y) ((μ.P_or _ _).trans (add_le_add ((μ.P_or _ _).trans (add_le_add ((μ.P_or _ _).trans (add_le_add a c)) d)) e)))) le_rfl))
  refine this.trans (add_le_add (add_le_add le_rfl (add_le_add ?_ le_rfl)) le_rfl)
  rw [card_fin, nsmul_eq_mul, mL, if_neg Bool.false_ne_true]
  have t : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have := mul_nonneg t t
  ring_nf at this ⊢
  nlinarith
end Play
theorem gameI : GameI := fun W R hW dz lk ev => ⟨ev, fun U X M N0 m => by
  intro T p
  have t : 0 ≤ T := Nat.cast_nonneg _
  have u : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have b : p 6 ≤ 1 / 2 ^ 110 + (M * U / 2 ^ 119 + T / 2 ^ 256) + (T / 2 ^ 130 + 28 * (T + 1) ^ 2 / 2 ^ 256 + T / (4 * X.N) + (T * mA + T * 1024 / X.N)) +
      X.avg 6 fun P ω τ => if P.Pairs ω τ then 1 else 0 := by
    have f := X.unsound 6 R.1
    have g := lk U X M m
    simp only [p, World.pr, World.avg_eq] at f g ⊢
    refine (Law.E_mono _ fun r => Law.E_mono _ fun k => Law.E_mono _ fun σ => Play.oneI R (X.fair 6 r k σ) N0).trans ?_
    simp only [Law.E_add, Law.E_const]
    exact add_le_add (add_le_add (add_le_add f g) le_rfl) le_rfl
  have n0 : 0 ≤ T / X.N := by positivity
  have s1 : (T + 1) ^ 2 / 2 ^ 256 ≤ (T + U + 1) ^ 2 / 2 ^ 256 := by gcongr; linarith
  have s2 : T ^ 2 / 2 ^ 256 ≤ (T + U + 1) ^ 2 / 2 ^ 256 := by gcongr; linarith
  have s3 : 0 ≤ T ^ 2 / 2 ^ 256 := by positivity
  have c1 : p 0 ≤ p 1 + _ := grab01 W hW U X
  have c2 : p 2 ≤ p 3 + _ + _ := grab23 U X
  have c4 : p 4 = p 5 := grab45 dz U X
  have := le_abs_self (p 1 - p 2)
  have := le_abs_self (p 3 - p 4)
  have := le_abs_self (p 5 - p 6)
  rw [mA, show T / (4 * X.N) = T / X.N / 4 by rw [div_div, mul_comm], mul_comm _ (1024 : ℝ)] at b
  simp only [mul_div_assoc] at *
  linarith⟩
end ByteValidator
#print axioms ByteValidator.gameI
