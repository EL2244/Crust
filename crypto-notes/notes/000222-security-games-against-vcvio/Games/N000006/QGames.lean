import Potluck.Spec.QuantumStatic
import Games.N000006.QFaest
import Games.N000006.QComplex
/-! Note 000006. Budgets and bounds for forgers with complex amplitudes; the threshold game; the way back from the note's forgers. -/
open Sylvanite Sylvanite.Quantum Faest Faest.Ctx Finset
namespace Games.N000006
section
variable {m d N : ℕ} {α Y : Type} {RY : Y → Type} {M : Reg Query}

theorem atMost_approx (w : Y → Bool) (w' : Query → Bool) (a : Bool) (ha : ∀ q, w' q → a) (v : Y → Bool) (hv : ∀ y, w y → v y)
    (c : QDice m M Y RY α) (ε n) (h : (dice c).Cost (weight a.toNat fun y => (v y).toNat) n) : (approx N c ε).AtMost w w' n :=
  atMost_near _ _ (atMost_steps w w' _ (fun q => by have := ha q; revert this; cases w' q <;> cases a <;> simp) _
    (fun y => by have := hv y; revert this; cases w y <;> cases v y <;> simp) c _ n h)

/-- The rational form has gates that shrink the state, so theorems for unitary programs do not apply to it. -/
theorem approx_not_unitary (c : QDice m M Y RY α) {ε : ℝ} (hε : 0 < ε) (h6 : ε < 6) : ¬ (approx N c ε).Unitary := by
  have one : nrm (emb N M.init.1) = 1 := (nrm_emb N _).trans M.init.2
  have pos : 0 < dim M N := Nat.pos_of_ne_zero fun z => by
    rw [nrm, sum_eq_zero fun i _ => (i.cast z).elim0] at one; exact zero_ne_one one
  have two : 1 < dim M N := by
    have : dim M N = Fintype.card M.W * 2 * (N + 1) := by simp [dim]
    have h : 0 < Fintype.card M.W := Nat.pos_of_ne_zero fun z => by rw [this, z] at pos; simp at pos
    rw [this]; nlinarith
  have first (v) : app (prepare N M) v = fun i => v ⟨0, pos⟩ * emb N M.init.1 i := funext fun i => by
    rw [app, sum_eq_single ⟨0, pos⟩] <;> simp +contextual [prepare, mul_comm, Fin.ext_iff]
  have short (v) : nrm (app (prepare N M) v) ≤ nrm v := by
    have : nrm (app (prepare N M) v) = v ⟨0, pos⟩ * v ⟨0, pos⟩ * nrm (emb N M.init.1) := by
      simp only [first, nrm, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [this, one, mul_one]
    exact single_le_sum (f := fun w => v w * v w) (fun _ _ => mul_self_nonneg _) (mem_univ _)
  have hδ : 0 < ε / 6 := by positivity
  rw [approx, near, dif_pos ⟨short, hδ⟩]
  intro h
  let ψ : QState (dim M N) := fun w => if w = ⟨1, two⟩ then 1 else 0
  have n1 : nrm (cast ψ) = 1 := by rw [nrm, sum_eq_single ⟨1, two⟩] <;> simp +contextual [cast, ψ]
  have G := (exists_gate _ short hδ).choose_spec.2 (cast ψ)
  have z : cast ψ ⟨0, pos⟩ = 0 := by simp [cast, ψ]
  simp only [first, z, zero_mul, sub_zero] at G
  have e' : nrm (app (fun i w => ((exists_gate _ short hδ).choose i w : ℝ)) (cast ψ)) = 1 := by
    rw [app_cast, nrm_cast, h.1 ψ, ← nrm_cast, n1]
  rw [n1] at G
  have : (1 : ℝ) ≤ (ε / 6) ^ 2 * 1 := e' ▸ G
  nlinarith

def tags : List Tag := [.H0, .H1, .H20, .H21, .H22, .H23, .H3, .H4, .H5, .H7, .Hlbl]

/-- Budgets for each hash add up to a budget for all hash queries. -/
theorem atMost_total {S : Faest.Sig} (isRO : Tag → S.Q → Bool) (w : S.Q → Bool) (hw : ∀ y, w y → ∃ t, isRO t y) (p : QProg S m (d + 1) α)
    (q : Tag → ℕ) (h : ∀ t, p.AtMost (isRO t) (·.tag = t) (q t)) : p.AtMost w (fun _ => true) (tags.map q).sum := by
  have drop (q : Tag → ℕ) (b : Tag → Bool) (t) (ht : b t) (h1 : ∀ t, b t → 1 ≤ q t) :
      (tags.map fun t => if b t then q t - 1 else q t).sum + 1 ≤ (tags.map q).sum := by
    have le (t) : (if b t then q t - 1 else q t) ≤ q t := by split <;> omega
    have lt : (if b t then q t - 1 else q t) + 1 ≤ q t := by have := h1 t ht; rw [if_pos ht]; omega
    have := le .H0; have := le .H1; have := le .H20; have := le .H21; have := le .H22; have := le .H23; have := le .H3
    have := le .H4; have := le .H5; have := le .H7; have := le .Hlbl
    simp only [tags, List.map, List.sum_cons, List.sum_nil]
    cases t <;> omega
  have keep (q : Tag → ℕ) (b : Tag → Bool) : (tags.map fun t => if b t then q t - 1 else q t).sum ≤ (tags.map q).sum :=
    List.sum_le_sum fun t _ => by split <;> omega
  induction p generalizing q with
  | pure a => trivial
  | unif _ k ih => exact fun i => ih i q fun t => h t i
  | gate U _ k ih => exact ih q h
  | measure b k ih => exact fun i => ih i q fun t => h t i
  | query y k ih =>
    have h1 (t) (e : isRO t y) : 1 ≤ q t := by have := h t; rw [QProg.AtMost, if_pos e] at this; exact this.1
    have h2 (r) := ih r (fun t => if isRO t y then q t - 1 else q t) fun t => by
      have := h t; rw [QProg.AtMost] at this; split <;> rename_i e
      exacts [((if_pos e).mp this).2 r, (if_neg e).mp this r]
    rw [QProg.AtMost]; split <;> rename_i e
    · obtain ⟨t, ht⟩ := hw y e
      have := drop q (isRO · y) t ht h1
      exact ⟨by omega, fun r => qAtMost_mono (h2 r) (by omega)⟩
    · exact fun r => qAtMost_mono (h2 r) (keep q (isRO · y))
  | qquery x put _ k ih =>
    let b (t : Tag) := (List.finRange (d + 1)).any fun w => (x w).tag = t
    have h1 (t) (e : b t) : 1 ≤ q t := by have := h t; rw [QProg.AtMost, if_pos e] at this; exact this.1
    have h2 := ih (fun t => if b t then q t - 1 else q t) fun t => by
      have := h t; rw [QProg.AtMost] at this; split <;> rename_i e
      exacts [((if_pos e).mp this).2, (if_neg e).mp this]
    have := drop q b (x 0).tag (List.any_eq_true.2 ⟨0, List.mem_finRange _, by simp⟩) h1
    rw [QProg.AtMost, if_pos (List.any_eq_true.2 ⟨0, List.mem_finRange _, rfl⟩)]
    exact ⟨by omega, qAtMost_mono h2 (by omega)⟩

/-- A program whose queries are translated and not served is a game of the form that `complex_eq` and `approx_near` treat. -/
theorem lift_eq_close (g : ∀ y : Y, Prog (RO m) (RY y)) (p : QProg ⟨Y, RY⟩ m d Bool) :
    p.lift (S := ⟨Y, RY⟩) g = close (fun y (s : Unit) => (g y).bind fun r => .pure (r, s)) (fun r => .pure r.1) p () := by
  induction p <;> simp_all only [close, QProg.lift, QProg.simulate, QProg.bind, QProg.ofProg, ofProg_bind, qbind_assoc, Option.getD_none]

theorem qsim_sim {S S' S'' : Faest.Sig} {σ τ} (g : ∀ q : S.Q, σ → Prog S' (S.R q × σ)) (h : ∀ q : S'.Q, τ → Prog S'' (S'.R q × τ))
    (p : QProg S m d α) (s t) : (p.simulate g (fun _ _ => none) s).simulate h (fun _ _ => none) t =
      (p.simulate (fun q (u : σ × τ) => ((g q u.1).simulate h u.2).bind fun o => .pure (o.1.1, o.1.2, o.2)) (fun _ _ => none) (s, t)).bind
        fun o => .pure ((o.1, o.2.1), o.2.2) := by
  induction p generalizing s t <;>
    simp_all only [QProg.simulate, QProg.bind, QProg.ofProg, qsim_bind, qsim_ofProg, ofProg_bind, qbind_assoc, Option.getD_none]

theorem sim_pair {Q Q' Q'' σ τ} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (g : ∀ q, σ → Comp Q' R' (R q × σ))
    (h : ∀ q, τ → Comp Q'' R'' (R' q × τ)) (c : Comp Q R α) (s t) : (c.sim g s).sim h t =
      (c.sim (fun q (u : σ × τ) => ((g q u.1).sim h u.2).bind fun o => .pure (o.1.1, o.1.2, o.2)) (s, t)).bind fun o => .pure ((o.1, o.2.1), o.2.2) := by
  induction c generalizing s t <;> simp_all only [Comp.sim, Comp.bind, sim_bind, bind_assoc]

theorem den_map {β} (hash : Query → Comp Y RY (BitVec m)) (c : QDice m M Y RY α) (f : α → β) :
    den hash (dice (c.bind fun a => .pure (f a))) = (den hash (dice c)).bind fun a => .pure (f a) := by
  simp only [den, dice_bind, dice, Functor.map, sim_bind, bind_assoc, Function.comp, Comp.bind, Comp.sim]
end

variable (C : Ctx) (det : Bool) {M : Reg Query} (N : ℕ)

/-- At most `qrep` signing queries for each message carry over. -/
theorem rational_repeats (A : QuantumForger C M) (qrep : ℕ)
    (hA : ∀ pk msg, (dice (A pk)).Cost (weight 0 fun y => (y.elim (fun _ => false) (· == msg)).toNat) qrep) (ε : ℝ) :
    C.QRepeats (rational C N A ε) qrep := fun pk msg =>
  qAtMost_lift (S := Std C) (S' := C.WSig) (Sum.elim .ro .sign)
    (fun | .inl q => Prog.ask (S := C.WSig) (.ro q) | .inr m => Prog.ask (S := C.WSig) (.sign m)) (fun | .inl _ => id | .inr _ => id)
    (fun q => by cases q <;> rfl) _ _ (fun o : Bits × Option Bits => (o.1, o.2.getD [])) (approx N (A pk) ε) _
    (atMost_approx _ _ false (by simp) _ (by rintro (x | x) <;> exact id) _ _ _ (hA pk msg))

/-- The note's bounds for randomised signing and for strong forgery hold for forgers with complex amplitudes, up to any `ε`. -/
theorem qfaest_bounds (s : ParamSet) (T : Tables s.params) (b : Bool) (hT : (faest s T b).TablesOK) (A : QuantumForger (faest s T b) M)
    (hA : ∀ pk, Plain N (A pk)) (q qs qrep : ℕ) (hq : ∀ pk, (dice (A pk)).Cost (weight 1 hashes) q ∧ (dice (A pk)).Cost (weight 0 signs) qs)
    (hr : ∀ pk msg, (dice (A pk)).Cost (weight 0 fun y => (y.elim (fun _ => false) (· == msg)).toNat) qrep) (mode : TreeMode)
    (hm : mode = .prp → (faest s T b).P.tau * qs * (faest s T b).muBlocks ^ 2 < 2 ^ 128)
    (η g : ℚ) (h0 : 0 ≤ η) (h8 : η ≤ 1 / 8) (hg : (faest s T b).Unguessable g) (rt) (hrt : IsRoot rt) {ε : ℝ} (hε : 0 < ε) :
    let C := faest s T b
    let B := rational C N A ε
    let bound (ω : ℚ) : ℝ := ε + (C.qEpsColl rt (fun _ => q) qs + ω ^ 2 : ℚ)
    let ζ := 2 * q * rt (qrep / 2 ^ C.P.lam)
    let pick := ζ * C.qOmega rt (fun _ => q) qs mode η g (C.famPick B q) C.finBit 0
    let find := rt q * C.qOmega rt (fun _ => q) qs mode η g (C.famFind B) C.finBit 0
    wins C ((scheme C false).euf (meaning C A)) ≤ bound (C.qOmegaEuf rt (fun _ => q) qs mode η g (C.famRand B) + min ζ pick) ∧
    wins C ((scheme C false).suf (meaning C A)) ≤ bound (C.qOmegaSuf rt (fun _ => q) qs mode η g (C.famRand B) + min ζ pick) ∧
    wins C ((scheme C true).euf (meaning C A)) ≤ bound (C.qOmegaEuf rt (fun _ => q) qs mode η g (C.famPunct B) + find) ∧
    wins C ((scheme C true).suf (meaning C A)) ≤ bound (C.qOmegaSuf rt (fun _ => q) qs mode η g (C.famPunct B) + find) := by
  intro C B bound ζ pick find
  have hB := rational_bounded C N A q qs hq ε
  have hR := rational_repeats C N A qrep hr ε
  have step {a r : ℚ} {w : ℝ} (h : |a - w| ≤ ε) (le : a ≤ r) : w ≤ ε + r := by
    have := (Rat.cast_le (K := ℝ)).2 le; linarith [(abs_le.1 h).1]
  have least {a e ω : ℚ} (h : a ≤ e + (ω + ζ) ^ 2 ∧ a ≤ e + (ω + pick) ^ 2) : a ≤ e + (ω + min ζ pick) ^ 2 := by
    rcases min_choice ζ pick with c | c <;> rw [c]; exacts [h.1, h.2]
  exact ⟨step (qeuf_near C false N A hA hε) (least (qEufCma s T b hT B _ qs hB mode hm η g h0 h8 hg rt hrt qrep hR)),
    step (qsuf_near C false N A hA hε) (least (qSufCma s T b hT B _ qs hB mode hm η g h0 h8 hg rt hrt qrep hR)),
    step (qeuf_near C true N A hA hε) (qEufCmaDet s T b hT B _ qs hB mode hm η g h0 h8 hg rt hrt 0),
    step (qsuf_near C true N A hA hε) (qSufCmaDet s T b hT B _ qs hB mode hm η g h0 h8 hg rt hrt 0)⟩

/-- In the game with presignatures, `q` hash queries in all give `q` for each hash, and the other budgets stay. -/
theorem qpre_bounded (A : PK C.P → QDice C.P.M M C.PreSig.Q C.PreSig.R (Bits × Bits)) (q qs qp : ℕ)
    (hA : ∀ pk, (dice (A pk)).Cost (weight 1 fun y => (y matches .ro _).toNat) q ∧ (dice (A pk)).Cost (weight 0 fun y => y.isSign.toNat) qs ∧
      (dice (A pk)).Cost (weight 0 fun y => y.isPre.toNat) qp) (ε : ℝ) : C.QPreBounded ⟨dim M N, fun pk => approx N (A pk) ε⟩ q qs qp := fun pk =>
  ⟨fun _ => atMost_approx _ _ true (by simp) _ (fun y => by cases y <;> simp [PreQ.isRO]) _ _ _ (hA pk).1,
    atMost_approx _ _ false (by simp) _ (fun _ => id) _ _ _ (hA pk).2.1, atMost_approx _ _ false (by simp) _ (fun _ => id) _ _ _ (hA pk).2.2⟩

/-- The threshold game with adaptive corruptions: the rational form wins as often, up to `ε`. -/
theorem qgroup_near (G : Group) (strong : Bool) (A : PK G.C.P → QDice G.C.P.M M G.Api.Q G.Api.R (Bits × List Bits))
    (hA : ∀ pk, Plain N (A pk)) {ε : ℝ} (hε : 0 < ε) :
    |probQROM (G.quantumGame strong ⟨dim M N, fun pk => approx N (A pk) ε⟩) - wins G.C ((dice (S := G.C.O) G.C.keyGen).bind fun k =>
      (dice (S := G.C.O) (G.deal ⟨k.1⟩)).bind fun share => (dice (S := G.C.O) (Prog.vec (Prog.vec (Prog.bits _) _) _)).bind fun keys =>
      ((den (fun q => Comp.ask (R := G.Api.R) (.ro q)) (dice (A k.2))).sim (fun y s => dice (G.oracles k.1 k.2 share keys y s)) {}).bind fun r =>
        dice ((Prog.mapList (G.C.verifyBits' k.2 r.1.1) r.1.2).bind fun oks => .pure (G.wins (G.singleUse r.2) strong r.2 r.1.1 r.1.2 oks)))| ≤ ε := by
  have := approx_near (fun q => Comp.ask (R := G.Api.R) (.ro q))
    ((G.C.keyGen (S := G.C.O)).bind fun k => (G.deal ⟨k.1⟩).bind fun share => (Prog.vec (Prog.vec (Prog.bits _) _) _).bind fun keys : G.PairKeys => .pure (k, share, keys))
    (fun k => G.oracles k.1.1 k.1.2 k.2.1 k.2.2)
    (fun k r => (Prog.mapList (G.C.verifyBits' k.1.2 r.1.1) r.1.2).bind fun oks => .pure (G.wins (G.singleUse r.2) strong r.2 r.1.1 r.1.2 oks))
    (fun _ _ _ => rfl) (fun k => A k.1.2) (fun _ => hA _) {} hε
  simp only [ofProg_bind, qbind_assoc, dice_bind (G.C.keyGen), dice_bind (G.deal _), dice_bind (Prog.vec _ _), bind_assoc, QProg.ofProg, QProg.bind,
    dice, Comp.bind] at this
  exact this

/-- The same for the game with static corruptions and a fixed PRF. -/
theorem qstatic_near (G : Group) (E : Static.Setup G) (F : Static.Prf G) (strong : Bool)
    (A : PK G.C.P → (G.Party → Option G.Triple) → QDice G.C.P.M M (Static.Api G).Q (Static.Api G).R (Bits × List Bits))
    (hA : ∀ pk sh, Plain N (A pk sh)) {ε : ℝ} (hε : 0 < ε) :
    |probQROM (Static.quantumGame E F strong ⟨dim M N, fun pk sh => approx N (A pk sh) ε⟩) - wins G.C
      ((((dice (S := Static.PrfSig G) G.C.keyGen).bind fun k => (dice (Static.hashing (G.C.label k.2))).bind fun lbl =>
        (dice (S := Static.PrfSig G) (G.deal ⟨k.1⟩)).bind fun share =>
        ((den (fun q => Comp.ask (R := (Static.Api G).R) (.ro q)) (dice (A k.2 (E.leak share)))).sim
          (fun y s => dice (Static.oracles E k.1 k.2 lbl share y s)) {}).bind fun r =>
          let s : G.State := { corrupt := E.corrupt, sessions := r.2.sessions, votes := r.2.votes, signed := r.2.signed }
          (dice (Static.hashing (Prog.mapList (G.C.verifyBits' k.2 r.1.1) r.1.2))).bind fun oks =>
            .pure (G.wins (G.singleUse s) strong s r.1.1 r.1.2 oks)).sim (fun q t => dice (Static.realPrf F q t)) []).bind
        fun o => .pure o.1)| ≤ ε := by
  have := approx_near_from (fun q => Comp.ask (R := (Static.Api G).R) (.ro q))
    (((G.C.keyGen (S := Static.PrfSig G)).bind fun k => (Static.hashing (G.C.label k.2)).bind fun lbl => (G.deal ⟨k.1⟩).bind fun share =>
      .pure (k, lbl, share)).simulate (Static.realPrf F) [])
    (fun k y u => ((Static.oracles E k.1.1.1 k.1.1.2 k.1.2.1 k.1.2.2 y u.1).simulate (Static.realPrf F) u.2).bind fun o => .pure (o.1.1, o.1.2, o.2))
    (fun k r => let s : G.State := { corrupt := E.corrupt, sessions := r.2.1.sessions, votes := r.2.1.votes, signed := r.2.1.signed }
      (((Static.hashing (Prog.mapList (G.C.verifyBits' k.1.1.2 r.1.1) r.1.2)).bind fun oks =>
        .pure (G.wins (G.singleUse s) strong s r.1.1 r.1.2 oks)).simulate (Static.realPrf F) r.2.2).bind fun o => .pure o.1)
    (fun _ _ _ => rfl) (fun k => A k.1.1.2 (E.leak k.1.2.2)) (fun _ => hA _ _) (fun k => ({}, k.2)) hε
  convert this using 4
  · simp only [Static.quantumGame, Static.qWithPrf, Static.quantumExperiment, Static.quantumPlay, QProg.against, close, ← qsim_ofProg _ fun _ _ => none,
      ofProg_bind, qsim_bind, qsim_sim, qbind_assoc, QProg.bind, QProg.simulate, QProg.ofProg, bind, pure]
  · simp only [wins, dice_bind, dice_sim, sim_bind, sim_pair, bind_assoc, Comp.bind, Comp.sim, dice]

/-- A forger of the note as a forger with complex amplitudes. An abort becomes the output `none`. -/
noncomputable def complexForger {d} (D : Finset Query) (A : PK C.P → QProg C.WSig C.P.M (d + 1) (Bits × Bits)) : QuantumForger C (reg d D) := fun pk =>
  (complex D ((A pk).lift (S := C.WSig) (S' := Std C) fun
    | .ro q => Prog.ask (S := Std C) (.inl q) | .sign m => Prog.ask (S := Std C) (.inr m))).bind
      fun o => .pure (o.elim ([], none) fun o => (o.1, some o.2))

theorem game_complex {σ d} (O : C.Key → PK C.P → ∀ q : WQ, σ → Prog C.O (C.WSig.R q × σ)) (f : List (Bits × Option Bits) → σ)
    (hro : ∀ k pk q s, O k pk (.ro q) s = .query q fun r => .pure (r, s))
    (hsign : ∀ k pk m l, O k pk (.sign m) (f l) = (C.signBits det k pk m).bind fun s => .pure (s, f ((m, s) :: l)))
    (fresh) (new : σ → Bits → Bits → Bool) (e : ∀ l m s, fresh l (m, some s) = new (f l) m s)
    (A : PK C.P → QProg C.WSig C.P.M (d + 1) (Bits × Bits)) : ∃ D,
    (probQROM ((QProg.ofProg C.keyGen).bind fun k : C.Key × PK C.P => ((A k.2).simulate (O k.1 k.2) (fun _ _ => none) (f [])).bind
        fun r => .ofProg ((C.verifyBits k.2 r.1.1 r.1.2).bind fun ok => .pure (ok && new r.2 r.1.1 r.1.2))) : ℝ) =
      wins C ((scheme C det).forge fresh (meaning C (complexForger C D A))) := by
  let h (k : C.Key × PK C.P) : ∀ q : (Std C).Q, σ → Prog C.O ((Std C).R q × σ)
    | .inl q, s => O k.1 k.2 (.ro q) s | .inr m, s => O k.1 k.2 (.sign m) s
  let p (k : C.Key × PK C.P) := (A k.2).lift (S := C.WSig) (S' := Std C) fun
    | .ro q => Prog.ask (S := Std C) (.inl q) | .sign m => Prog.ask (S := Std C) (.inr m)
  let J (k : C.Key × PK C.P) (r : (Bits × Bits) × σ) := (C.verifyBits k.2 r.1.1 r.1.2).bind fun ok => .pure (ok && new r.2 r.1.1 r.1.2)
  obtain ⟨D, hD⟩ := exists_addresses ((QProg.ofProg C.keyGen).bind fun k => close (h k) (J k) (p k) (f []))
  refine ⟨D, ((congrArg (fun a : ℚ => (a : ℝ)) (congrArg probQROM (congrArg _ ?_))).trans
    (complex_eq (fun q => Comp.ask (R := (Std C).R) (.inl q)) C.keyGen h J
      (fun k q s => by simp [h, hro, Comp.ask, Comp.sim, dice, Comp.bind]) D p (f []) hD)).trans (congrArg (wins C) ?_)⟩
  · funext k
    simp only [close, p, qsim_lift]
    congr; funext q s; rcases q with q | m <;> exact (Prog.bind_pure' _).symm
  · simp only [Scheme.forge, scheme, bind_assoc, Comp.bind, meaning, complexForger, den_map, sim_bind, Comp.sim]
    congr; funext k
    rw [sim_map f ((scheme C det).signer k.2 k.1), bind_assoc]
    · congr; funext ⟨o, l⟩
      cases o with
      | none => simp [dice, Comp.bind]
      | some o => simp [J, e, Bool.and_comm, dice_bind, dice, Comp.bind]
    · rintro (q | m) l
      · simp only [h, hro]; rfl
      · simp only [h, hsign, dice_bind, Scheme.signer, scheme, bind_assoc]; rfl

/-- Every forger of the note with a register wins the note's games as often as its complex form wins the standard games. -/
theorem qforge_complex {d} (A : PK C.P → QProg C.WSig C.P.M (d + 1) (Bits × Bits)) :
    (∃ D, ((if det then C.advQEUFDet 0 ⟨_, A⟩ else C.advQEUF ⟨_, A⟩ : ℚ) : ℝ) = wins C ((scheme C det).euf (meaning C (complexForger C D A)))) ∧
    ∃ D, ((if det then C.advQSUFDet 0 ⟨_, A⟩ else C.advQSUF ⟨_, A⟩ : ℚ) : ℝ) = wins C ((scheme C det).suf (meaning C (complexForger C D A))) := by
  obtain ⟨D, h⟩ := game_complex C det (C.qOracles (C.pickRho det)) (·.map (·.1)) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => by simp [qOracles, signBits, bind, pure]) (fun l o => @decide (o.1 ∉ l.map Prod.fst) (Classical.propDecidable _))
    (fun l m _ => !l.contains m) (by simp) A
  obtain ⟨D', h'⟩ := game_complex C det (C.qSufOracles (C.pickRho det)) id (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => by simp [qSufOracles, signBits, bind, pure]) (fun l o => @decide (o ∉ l) (Classical.propDecidable _))
    (fun l m s => !l.contains (m, some s)) (by simp) A
  refine ⟨⟨D, ?_⟩, D', ?_⟩
  · cases det <;> convert h <;> first | rfl | simp [Scheme.euf]
  · cases det <;> convert h' <;> first | rfl | simp [Scheme.suf]

/-- The complex form makes at most the sum of the budgets for the hashes, and the same signing queries. -/
theorem complexForger_cost {d} (D) (A : PK C.P → QProg C.WSig C.P.M (d + 1) (Bits × Bits)) (q qs) (h : C.QBounded ⟨_, A⟩ q qs) (pk) :
    (dice (complexForger C D A pk)).Cost (weight 1 hashes) (tags.map q).sum ∧ (dice (complexForger C D A pk)).Cost (weight 0 signs) qs := by
  have lift (w : (Std C).Q → Bool) (a : Bool) (n) (h : (A pk).AtMost (fun y : WQ => match y with | .ro q => w (.inl q) | .sign m => w (.inr m)) (fun _ => a) n) :
      (dice (complexForger C D A pk)).Cost (weight a.toNat fun y => (w y).toNat) n := by
    rw [complexForger, dice_bind]
    refine cost_bind (m := 0) (complex_cost D w a _ n ?_) fun _ => .pure _ _
    generalize A pk = p at h
    induction p generalizing n with
    | pure a => trivial
    | unif _ k ih => exact fun i => ih i n (h i)
    | gate U _ k ih => exact ih n h
    | measure b k ih => exact fun i => ih i n (h i)
    | query y k ih =>
      cases y <;> simp only [QProg.lift, Prog.ask, QProg.ofProg, QProg.bind, QProg.AtMost] at h ⊢ <;> split <;>
        simp only [*, if_true, Bool.false_eq_true, if_false] at h
      exacts [⟨h.1, fun r => ih _ _ (h.2 _)⟩, fun r => ih _ _ (h _), ⟨h.1, fun r => ih _ _ (h.2 _)⟩, fun r => ih _ _ (h _)]
    | qquery x put _ k ih =>
      simp only [QProg.lift, QProg.AtMost] at h ⊢; split <;> simp only [*, if_true, Bool.false_eq_true, if_false] at h
      exacts [⟨h.1, ih _ h.2⟩, ih _ h]
  constructor
  · convert lift Sum.isLeft true _ (atMost_total WQ.isRO _ (by rintro (x | x) <;> simp [WQ.isRO]) _ q (h pk).1) using 2
    exacts [rfl, funext fun y => by cases y <;> rfl]
  · convert lift Sum.isRight false qs (by convert (h pk).2 using 2 with y; cases y <;> rfl) using 2
    exacts [rfl, funext fun y => by cases y <;> rfl]

end Games.N000006
