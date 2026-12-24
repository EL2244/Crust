import Faest.Spec.IdealForgery
import Potluck.Spec.StaticGame
import Games.N000006.Potluck
import Games.N000008.Cipher
/-! Note 000006: games for a fixed hash function and for an ideal cipher. -/
open Sylvanite Faest Faest.Ctx
namespace Games.N000006
variable (C : Ctx) (det : Bool)

/-- `probWith` answers the queries by a function. -/
theorem probWith_eq {m} (H : Query → BitVec m) (p : Prog (RO m) Bool) : (probWith H p : ℝ) = ((dice p).eval H true).toReal := by
  rw [probWith, prob_eq, law_fixed]

/-- `collisionGame` is the standard game for the function `H₂⁰`. -/
theorem collision_eq (H : Query → C.Ans) (B : Prog C.O (Bits × Bits)) : (probWith H (C.collisionGame B) : ℝ) =
    (collision (fun x => (H ⟨.H20, x⟩).setWidth (2 * C.P.lam)) ((dice B).eval H) true).toReal := by
  rw [probWith_eq, collisionGame, collision]
  simp only [bind, pure, dice_bind, eval_bind, Ctx.hash, Prog.ask, dice, Comp.eval, PMF.pure_bind, PMF.map]
  congr; funext p; congr 1; rw [Bool.eq_iff_iff]; simp

/-- `icm` is the mean over a uniform family of permutations. -/
theorem icm_eq {κ n} (f : Cipher κ n → ℚ) (g : Cipher κ n → PMF Bool) (h : ∀ E, (f E : ℝ) = (g E true).toReal) : (icm f : ℝ) =
    (((idealCipher (BitVec κ) (BitVec n)).bind fun π => g ⟨fun k => π k, fun k => (π k).symm⟩) true).toReal := by
  rw [icm, N000008.expect_real, N000008.cipher_eq']
  simp only [h]
  rw [N000008.mean_map, N000008.bind_toReal]

/-- `advIdeal` is the standard game for the scheme whose PRG uses a uniform family of permutations. The one-way function stays AES, and
the forger is the note's, given the family. -/
theorem advIdeal_eq (strong : Bool) (A : C.IForger) : (C.advIdeal det strong A : ℝ) =
    (((idealCipher C.Key (BitVec 128)).bind fun π =>
      let E : C.Ciph := ⟨fun k => π k, fun k => (π k).symm⟩
      let X := scheme (C.withE E) det
      rom (unif _) ((if strong then X.suf else X.euf) fun pk => dice (forth (C.withE E) (fun pk => (A pk).given E) pk))) true).toReal := by
  refine icm_eq _ (fun E => rom (unif _) ((if strong then (scheme (C.withE E) det).suf else (scheme (C.withE E) det).euf)
    fun pk => dice (forth (C.withE E) (fun pk => (A pk).given E) pk))) fun E => ?_
  have e := euf_eq (C.withE E) det (forth (C.withE E) fun pk => (A pk).given E)
  have s := suf_eq (C.withE E) det (forth (C.withE E) fun pk => (A pk).given E)
  rw [back_forth] at e s
  cases strong; exacts [e, s]

/-- A standard forger in the game against static corruptions. -/
def toStatic (G : Group) (A : DiceForger G.C) : Static.Forger G := fun pk _ =>
  (through G.C det (fun q => Prog.ask (S := Static.Api G) (.ro q)) (fun m ρ => Prog.ask (S := Static.Api G) (.sign m ρ)) A pk).bind
    fun o => .pure (o.1, [o.2])

theorem sim_hashing {G : Group} {α} (F : Static.Prf G) (p : Prog G.C.O α) (s) :
    (dice (Static.hashing p)).sim (fun q s => dice (Static.realPrf F q s)) s = (dice p).bind fun a => .pure (a, s) := by
  rw [Static.hashing, dice_lift, sim_subst]; exact sim_pass ..

/-- For each hash function, a standard forger wins that game as often as the standard existential game. -/
theorem static_eq (G : Group) (E : Static.Setup G) (F : Static.Prf G) (H : Query → G.C.Ans) (A : DiceForger G.C) :
    (probWith H (Static.game E F false (toStatic det G A)) : ℝ) = (((scheme' G.C det).euf fun pk => dice (A pk)).eval H true).toReal := by
  let up (q : Query) : Comp (Static.PrfSig G).Q (Static.PrfSig G).R G.C.Ans := dice (Prog.ask (S := Static.PrfSig G) (.ro q))
  have deal (k) : Quiet (S := Static.PrfSig G) (G.deal k) := Quiet.bind (Quiet.bind (Quiet.bits _) fun _ => Quiet.pure _) fun _ =>
    Quiet.bind (Quiet.vec (Quiet.vec (Quiet.bind (Quiet.bits _) fun _ => Quiet.pure _) _) _) fun _ => Quiet.pure _
  have run (k pk lbl sh) : (dice (through G.C det (fun q => Prog.ask (S := Static.Api G) (.ro q)) (fun m ρ => Prog.ask (S := Static.Api G) (.sign m ρ)) A pk)).sim
      (fun q s => dice (Static.oracles E k pk lbl sh q s)) {} =
      (((dice (A pk)).sim (mid G.C det k pk) []).subst up).bind fun o => .pure ((o.1.1, o.1.2.getD []), { signed := o.2 }) := by
    simp only [through, dice_bind, dice_lift, sim_bind, sim_subst, subst_sim]
    rw [show ({} : Static.State G) = (fun l => { signed := l }) [] from rfl, sim_map _ fun q l => (mid G.C det k pk q l).subst up, bind_assoc]
    · rfl
    · rintro (q | m) l
      · rfl
      · cases det <;> simp [mid, dice_bind, pickRho, Prog.bits, Prog.ask, Static.oracles, Static.hashing, dice_lift, bind, pure, subst_bind, bind_assoc,
          Comp.bind, dice, Comp.sim, Comp.subst, up]
  have same : Same (dice (Static.experiment E false (toStatic det G A))) (((dice (S := G.C.O) G.C.keyGen).bind fun k => (dice (G.C.label k.2)).bind fun _ =>
      ((dice (A k.2)).sim (mid G.C det k.1 k.2) []).bind fun o => (dice (G.C.verifyBits' k.2 o.1.1 (o.1.2.getD []))).bind fun v =>
        .pure (v && decide (o.1.1 ∉ (encoded G.C o.2).map Prod.fst))).subst up) := by
    simp only [Static.experiment, Static.play, toStatic, bind, pure, dice_bind, dice_sim, sim_bind, run, bind_assoc, Comp.bind, dice, Comp.sim,
      Prog.mapList, Static.hashing, dice_lift, subst_bind, Comp.subst]
    refine (Same.refl _).bind fun k => (Same.refl _).bind fun _ => (deal _ _).trans ((Same.refl _).bind fun o => (Same.refl _).bind fun v => ?_)
    refine congrArg Comp.pure (Bool.eq_iff_iff.2 ?_) ▸ .refl _
    rw [Bool.and_eq_true v, @decide_eq_true_iff _ (_)]
    simp [Group.wins, Group.singleUse, Group.complete, Group.timesSigned, encoded]
    grind
  rw [probWith_eq, Static.game, Static.withPrf, Scheme.euf, forge_mid]
  simp only [bind, pure, dice_bind, dice_sim, eval_bind]
  rw [(same.sim (fun _ _ => .refl _) _).eval, sim_subst]
  erw [sim_pass]
  simp only [eval_bind, Ctx.label, Ctx.hash, Prog.ask, Prog.bind, dice, Comp.eval, PMF.pure_bind, PMF.bind_bind]
  congr!

/-- The embedded forger keeps its budgets and makes no other calls. -/
theorem static_bounded (G : Group) (A : DiceForger G.C) (q : Tag → ℕ) (qs : ℕ)
    (hA : ∀ pk, (∀ t, (dice (A pk)).Cost (tagged t) (q t)) ∧ (dice (A pk)).Cost signs qs) :
    Static.Bounded (toStatic det G A) ⟨q, qs, 0, 0, 0, 0⟩ := fun pk _ => by
  have h (w : Static.Call G → Bool) (v : Query ⊕ Bits → ℕ) (h : ∀ q, v (.inl q) = (w (.ro q)).toNat)
      (h' : ∀ m ρ, v (.inr m) = (w (.sign m ρ)).toNat) (n) (hA : (dice (A pk)).Cost v n) (sh) : (toStatic det G A pk sh).AtMost w n := by
    have := atMost_through G.C det (T := Static.Api G) .ro .sign (fun _ => id) (fun _ _ => id) w v h h' A pk n hA
    rw [toStatic, ← lift_ask (through ..)]
    exact (atMost_lift (S := Static.Api G) (S' := Static.Api G) id Prog.ask (fun _ => .refl _) (fun _ => rfl) w
      (fun o : Bits × Bits => (o.1, [o.2])) _ n).2 this
  have z (w : Static.Call G → Bool) (h1 : ∀ q, w (.ro q) = false) (h2 : ∀ m ρ, w (.sign m ρ) = false) :=
    h w (fun _ => 0) (fun _ => by rw [h1]; rfl) (fun _ _ => by rw [h2]; rfl) 0 (cost_zero _)
  exact ⟨fun t => h _ _ (fun q => by simp only [tagged, Static.Call.isRO, Sum.elim_inl]; split <;> simp [*]) (fun _ _ => rfl) _ ((hA pk).1 t) _,
    h _ _ (fun _ => rfl) (fun _ _ => rfl) _ (hA pk).2 _, z _ (fun _ => rfl) (fun _ _ => rfl) _, z _ (fun _ => rfl) (fun _ _ => rfl) _,
    z _ (fun _ => rfl) (fun _ _ => rfl) _, z _ (fun _ => rfl) (fun _ _ => rfl) _⟩

end Games.N000006
