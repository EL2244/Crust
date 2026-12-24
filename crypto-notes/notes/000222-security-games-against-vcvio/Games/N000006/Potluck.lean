import Potluck.Main
import Games.N000006.Faest
/-! Note 000006: the games with presignatures and the threshold game contain the standard games for FAEST′. -/
open Sylvanite Faest Faest.Ctx
namespace Games.N000006
variable (C : Ctx) (det : Bool)

/-- FAEST′ on bit strings, with `ρ` zero or uniform. -/
noncomputable def scheme' : Scheme Query (fun _ => C.Ans) Bits (PK C.P) C.Key (Option Bits) where
  keygen := (dice (S := C.O) C.keyGen).bind fun k => .pure (k.2, k.1)
  sign pk k m := dice ((C.pickRho det).bind fun ρ => (C.sign' k pk m ρ).bind fun σ => .pure (σ.map Signature.toBits))
  verify pk m s := s.elim (.pure false) fun s => dice (C.verifyBits' pk m s)

/-- A standard forger over an interface with a hash query `ro` and a signing query `sign` that takes `ρ`. -/
def through {T : Faest.Sig} (ro : Query → Prog T C.Ans) (sign : Bits → C.Key → Prog T (Option (Signature C.P))) (A : DiceForger C)
    (pk : PK C.P) : Prog T (Bits × Bits) :=
  ((A pk).lift (S := Std C) (S' := T) fun
    | .inl q => ro q
    | .inr m => (C.pickRho det).bind fun ρ => (sign m ρ).bind fun σ => .pure (σ.map Signature.toBits)).bind fun o => .pure (o.1, o.2.getD [])

/-- In the game with presignatures. -/
def toPre (A : DiceForger C) : C.PreForger :=
  through C det (fun q => Prog.ask (S := C.PreSig) (.ro q)) (fun m ρ => Prog.ask (S := C.PreSig) (.sign m ρ)) A

/-- In the threshold game. -/
def toGroup (G : Group) (A : DiceForger G.C) : G.Forger := fun pk =>
  (through G.C det (fun q => Prog.ask (S := G.Api) (.ro q)) (fun m ρ => Prog.ask (S := G.Api) (.sign m ρ)) A pk).bind fun o => .pure (o.1, [o.2])

/-- The signer that keeps the signatures before encoding. -/
noncomputable def mid (k : C.Key) (pk : PK C.P) :
    ∀ q : Query ⊕ Bits, C.Signed → Comp Query (fun _ => C.Ans) (SumR (fun _ => C.Ans) (fun _ => Option Bits) q × C.Signed)
  | .inl q, l => .query q fun r => .pure (r, l)
  | .inr m, l => (dice (S := C.O) (C.pickRho det)).bind fun ρ => (dice (C.sign' k pk m ρ)).bind fun σ => .pure (σ.map Signature.toBits, (m, σ) :: l)

def encoded (l : C.Signed) : List (Bits × Option Bits) := l.map fun e => (e.1, e.2.map Signature.toBits)

theorem forge_mid (fresh) (A : DiceForger C) : (scheme' C det).forge fresh (fun pk => dice (A pk)) =
    (dice (S := C.O) C.keyGen).bind fun k => ((dice (A k.2)).sim (mid C det k.1 k.2) []).bind fun o =>
      (dice (C.verifyBits' k.2 o.1.1 (o.1.2.getD []))).bind fun v => .pure (v && fresh (encoded C o.2) (o.1.1, some (o.1.2.getD []))) := by
  simp only [Scheme.forge, scheme', bind_assoc, Comp.bind]
  congr; funext k
  rw [show ([] : List (Bits × Option Bits)) = encoded C [] from rfl, sim_map (encoded C) (mid C det k.1 k.2), bind_assoc]
  · congr; funext ⟨⟨m, s⟩, l⟩
    cases s with
    | none =>
      have : Signature.parse C.P [] = none := if_neg (by simp [Params.sigLen])
      simp [verifyBits', this, dice, Comp.bind]
    | some s => simp [Comp.bind, Bool.and_comm]
  · rintro (q | m) l
    · rfl
    · simp [Scheme.signer, mid, dice_bind, bind_assoc, Comp.bind, dice, encoded]

theorem sim_pickRho {T : Faest.Sig} {σ} (h : ∀ q, σ → Comp Query (fun _ => C.Ans) (T.R q × σ)) (s : σ) :
    (dice (S := T) (C.pickRho det)).sim h s = (dice (S := C.O) (C.pickRho det)).bind fun ρ => .pure (ρ, s) := by
  cases det <;> rfl

theorem through_sim {T : Faest.Sig} {σ} (ro sign) (k pk) (h : ∀ q, σ → Comp Query (fun _ => C.Ans) (T.R q × σ)) (g : C.Signed → σ)
    (hro : ∀ q l, (dice (ro q)).sim h (g l) = .query q fun r => .pure (r, g l))
    (hsign : ∀ m ρ l, (dice (sign m ρ)).sim h (g l) = (dice (C.sign' k pk m ρ)).bind fun s => .pure (s, g ((m, s) :: l))) (A : DiceForger C) :
    (dice (through C det (T := T) ro sign A pk)).sim h (g []) =
      ((dice (A pk)).sim (mid C det k pk) []).bind fun o => .pure ((o.1.1, o.1.2.getD []), g o.2) := by
  simp only [through, dice_bind, dice_lift, sim_bind, sim_subst]
  rw [sim_map g (mid C det k pk), bind_assoc]
  · rfl
  · rintro (q | m) l
    · exact hro q l
    · simp [mid, dice_bind, sim_bind, sim_pickRho, hsign, bind_assoc, Comp.bind, dice, Comp.sim]

/-- A standard forger wins the game with presignatures as often as the standard game, weak or strong. -/
theorem pre_eq (strong : Bool) (A : DiceForger C) : dice (C.preGame strong (toPre C det A)) =
    (if strong then (scheme' C det).suf else (scheme' C det).euf) fun pk => dice (A pk) := by
  have h := fun k pk => through_sim C det (T := C.PreSig) (fun q => Prog.ask (S := C.PreSig) (.ro q)) (fun m ρ => Prog.ask (S := C.PreSig) (.sign m ρ))
    k pk (fun q s => dice (C.preOracles k pk q s)) (fun l => { signed := l }) (fun _ _ => rfl)
    (fun _ _ _ => by simp [Prog.ask, dice, Comp.sim, preOracles, bind, pure, dice_bind, bind_assoc, Comp.bind]) A
  cases strong <;> simp only [Scheme.euf, Scheme.suf, forge_mid, preGame, toPre, bind, pure, dice_bind, dice_sim, h, bind_assoc, Comp.bind, dice,
    if_true, if_false, Bool.false_eq_true] <;> congr <;> funext k <;> congr <;> funext o <;> congr <;> funext v <;> congr 2 <;>
    rw [Bool.eq_iff_iff] <;> refine Iff.trans ?_ (@decide_eq_true_iff _ (_)).symm <;> simp [isFresh, encoded]
  all_goals grind

/-- A standard forger wins the threshold game as often as the standard existential game. -/
theorem group_same (G : Group) (A : DiceForger G.C) :
    Same (dice (G.game false (toGroup det G A))) ((scheme' G.C det).euf fun pk => dice (A pk)) := by
  have h := fun k pk sh ks => through_sim G.C det (T := G.Api) (fun q => Prog.ask (S := G.Api) (.ro q)) (fun m ρ => Prog.ask (S := G.Api) (.sign m ρ))
    k pk (fun q s => dice (G.oracles k pk sh ks q s)) (fun l => { signed := l }) (fun _ _ => rfl)
    (fun _ _ _ => by simp [Prog.ask, dice, Comp.sim, Group.oracles, bind, pure, dice_bind, bind_assoc, Comp.bind]) A
  have deal (k) : Quiet (S := G.C.O) (G.deal k) := Quiet.bind (Quiet.bind (Quiet.bits _) fun _ => Quiet.pure _) fun _ =>
    Quiet.bind (Quiet.vec (Quiet.vec (Quiet.bind (Quiet.bits _) fun _ => Quiet.pure _) _) _) fun _ => Quiet.pure _
  simp only [Scheme.euf, forge_mid, Group.game, Group.play, toGroup, bind, pure, dice_bind, dice_sim, sim_bind, h, bind_assoc, Comp.bind, dice,
    Comp.sim, Prog.mapList]
  refine (Same.refl _).bind fun k => .trans ((Same.refl _).bind fun _ => Quiet.vec (Quiet.vec (Quiet.bits _) _) _ _) (.trans (deal _ _) ?_)
  refine (Same.refl _).bind fun o => (Same.refl _).bind fun v => ?_
  refine congrArg Comp.pure (Bool.eq_iff_iff.2 ?_) ▸ .refl _
  rw [Bool.and_eq_true v, @decide_eq_true_iff _ (_)]
  simp [Group.wins, Group.singleUse, Group.complete, Group.timesSigned, encoded]
  grind

theorem atMost_through {T : Faest.Sig} (ro : Query → T.Q) (sign : Bits → C.Key → T.Q) (e : ∀ q, T.R (ro q) → C.Ans)
    (e' : ∀ m ρ, T.R (sign m ρ) → Option (Signature C.P)) (w : T.Q → Bool) (v : Query ⊕ Bits → ℕ)
    (h : ∀ q, v (.inl q) = (w (ro q)).toNat) (h' : ∀ m ρ, v (.inr m) = (w (sign m ρ)).toNat) (A : DiceForger C) (pk n)
    (hA : (dice (A pk)).Cost v n) :
    (through C det (fun q => .query (ro q) fun r => .pure (e q r)) (fun m ρ => .query (sign m ρ) fun r => .pure (e' m ρ r)) A pk).AtMost w n := by
  rw [dice_cost, through, dice_bind, dice_lift]
  generalize dice (A pk) = c at hA
  induction hA with
  | pure a n => exact .pure _ _
  | sample p k n _ ih => exact .sample _ _ _ ih
  | query q k n _ ih =>
    rcases q with q | m
    · rw [h]; exact .query _ _ _ fun r => ih _
    · cases det
      · exact .sample _ _ _ fun ρ => by rw [h' m]; exact .query _ _ _ fun r => ih _
      · rw [h' m]; exact .query _ _ _ fun r => ih _

/-- The bound for a single signer holds for the standard games of FAEST′ and all forgers with dice. -/
theorem faest'_bound (s : ParamSet) (T : Tables s.params) (b strong : Bool) (hT : (faest s T b).TablesOK) (A : DiceForger (faest s T b))
    (Q qs : ℕ) (hA : ∀ pk, (∀ t, (dice (A pk)).Cost (tagged t) Q) ∧ (dice (A pk)).Cost signs qs) (hs : qs ≤ 2 ^ 64) (η : ℚ) (hη : 0 ≤ η) :
    let C := faest s T b
    wins C ((if strong then (scheme' C det).suf else (scheme' C det).euf) fun pk => dice (A pk)) ≤
      C.preBoundWith strong (toPre C det A) η ((if C.P.em then 9 else 25) * (Q + 1024 * (qs + 1) : ℕ) / 2 ^ C.P.lam) := by
  intro C
  rw [← pre_eq, wins, ← probROM_eq, Rat.cast_le]
  have h := atMost_through C det (T := C.PreSig) .ro .sign (fun _ => id) (fun _ _ => id)
  exact (preUnforgeableClosed s T b strong hT _ (fun _ => Q) qs 0 (fun pk =>
    ⟨fun t => h _ _ (fun q => by simp only [tagged, PreQ.isRO, Sum.elim_inl]; split <;> simp [*]) (fun _ _ => rfl) A pk _ ((hA pk).1 t),
      h _ _ (fun _ => rfl) (fun _ _ => rfl) A pk _ (hA pk).2, h _ _ (fun _ => rfl) (fun _ _ => rfl) A pk _ (cost_zero _)⟩)
    η hη Q hs fun _ => le_rfl).1

/-- The threshold game under the random oracle, and the budgets of the embedded forger. -/
theorem group_eq (G : Group) (A : DiceForger G.C) (q : Tag → ℕ) (qs : ℕ)
    (hA : ∀ pk, (∀ t, (dice (A pk)).Cost (tagged t) (q t)) ∧ (dice (A pk)).Cost signs qs) :
    (probROM (G.game false (toGroup det G A)) : ℝ) = wins G.C ((scheme' G.C det).euf fun pk => dice (A pk)) ∧
      G.Bounded (toGroup det G A) ⟨q, 0, qs, 0, 0, 0⟩ := by
  refine ⟨by rw [probROM_eq, (group_same det G A).rom], fun pk => ?_⟩
  have h (w : Group.Call G → Bool) (v : Query ⊕ Bits → ℕ) (h : ∀ q, v (.inl q) = (w (.ro q)).toNat)
      (h' : ∀ m ρ, v (.inr m) = (w (.sign m ρ)).toNat) (n) (hA : (dice (A pk)).Cost v n) : (toGroup det G A pk).AtMost w n := by
    have := atMost_through G.C det (T := G.Api) .ro .sign (fun _ => id) (fun _ _ => id) w v h h' A pk n hA
    rw [toGroup, ← lift_ask (through ..)]
    exact (atMost_lift (S := G.Api) (S' := G.Api) id Prog.ask (fun _ => .refl _) (fun _ => rfl) w (fun o : Bits × Bits => (o.1, [o.2])) _ n).2 this
  have z (w : Group.Call G → Bool) (h1 : ∀ q, w (.ro q) = false) (h2 : ∀ m ρ, w (.sign m ρ) = false) :=
    h w (fun _ => 0) (fun _ => by rw [h1]; rfl) (fun _ _ => by rw [h2]; rfl) 0 (cost_zero _)
  exact ⟨fun t => h _ _ (fun q => by simp only [tagged, Group.Call.isRO, Sum.elim_inl]; split <;> simp [*]) (fun _ _ => rfl) _ ((hA pk).1 t),
    z _ (fun _ => rfl) fun _ _ => rfl, h _ _ (fun _ => rfl) (fun _ _ => rfl) _ (hA pk).2, z _ (fun _ => rfl) fun _ _ => rfl,
    z _ (fun _ => rfl) fun _ _ => rfl, z _ (fun _ => rfl) fun _ _ => rfl⟩

end Games.N000006
