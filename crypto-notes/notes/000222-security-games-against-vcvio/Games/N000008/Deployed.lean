import Selection.Proof.Mqom.Deployed
import Selection.Proof.MqomOne.Deployed
import Selection.Proof.Sdith.Deployed
import Games.N000008.Cipher
import Games.N000008.Selection
/-! In note 000008 the game with the box and the callers contains existential forgery, and its bounds over an ideal cipher hold for standard forgers. -/
open Sylvanite Faest Selection Games.N000006
namespace Games.N000008
variable (G : Protocol) (B : Protocol.Box) (A : G.S.PK → Prog (Std G) (Bits × G.S.Signature))

/-- A standard forger in that game: it calls the functions, the cipher among them, and the owner. -/
def toBox : G.BoxForger B := fun pk _ =>
  (A pk).lift (S := Std G) fun | .inl q => Prog.ask (S := G.BoxApi B) (.fn q) | .inr m => Prog.ask (S := G.BoxApi B) (.sign m)

/-- It wins as often as in the standard game against the owner. -/
theorem deployed_same (rule f) : Same (dice (G.deployed B rule f (toBox G B A))) ((owner G).euf fun pk => dice (A pk)) := by
  have deal (w) : Quiet (S := G.PrfSig) (G.deal B w) := Quiet.bind (Quiet.bind (Quiet.bits _) fun _ => Quiet.pure _) fun _ =>
    Quiet.bind (Quiet.vec (Quiet.vec (Quiet.bind (Quiet.bits _) fun _ => Quiet.pure _) _) _) fun _ => Quiet.pure _
  let st (l : List (Bits × G.S.Signature)) : Protocol.State G := { owned := l.map (·.1), hashed := l.map (·.1) }
  let h (k : G.S.PK × G.S.Key) (q : (Std G).Q) (l) : Comp G.PrfSig.Q G.PrfSig.R ((Std G).R q × List (Bits × G.S.Signature)) :=
    ((owner G).signer k.1 k.2 q l).subst fun q => Comp.ask (R := G.PrfSig.R) (.fn q)
  have run (k : G.S.PK × G.S.Key) (sh l) : (dice (((toBox G B A k.1 (G.leak sh)).simulate (G.boxCallers B rule k.1) []).bind fun o => .pure o.1)).sim
      (fun q s => dice (G.boxOracles B k.1 k.2 sh q s)) ([], st l) = ((dice (A k.1)).sim (h k) l).bind fun o => .pure (o.1, [], st o.2) := by
    simp only [toBox, dice_bind, dice_sim, dice_lift, sim_bind, sim_subst, dice, Comp.sim]
    induction dice (A k.1) generalizing l with
    | pure => rfl
    | sample p c ih => exact congrArg _ (funext fun b => ih b l)
    | query q c ih =>
      rcases q with q | m
      · exact congrArg _ (funext fun r => ih r l)
      · simp only [h, Comp.sim, Prog.ask, dice, Comp.bind, Protocol.boxCallers, Protocol.boxOracles, Protocol.oracles, bind, pure, dice_bind, bind_assoc,
          Protocol.call, dice_lift, Scheme.signer, subst_bind, Comp.subst, owner] at ih ⊢
        exact congrArg _ (funext fun r => ih r ((m, r) :: l))
  have play : Same (dice (G.boxPlay B fun pk sh => ((toBox G B A pk sh).simulate (G.boxCallers B rule pk) []).bind fun o => .pure o.1))
      ((dice (G.call (G.S.others G.S.gen))).bind fun k => ((dice (A k.1)).sim (h k) []).bind fun o => .pure (k.1, o.1, st o.2)) := by
    rw [Protocol.boxPlay]; simp only [bind, pure]; rw [dice_bind]
    refine (Same.refl _).bind fun k => ?_
    rw [dice_bind]
    refine .trans ((Same.refl _).bind fun sh => ?_) (deal _ _)
    rw [dice_bind, dice_sim]
    exact (congrArg (Comp.bind · _) (run k sh [])).trans (bind_assoc ..) ▸ .refl _
  simp only [Protocol.deployed, Protocol.withPrf, bind, pure]
  rw [dice_bind, dice_bind, dice_sim, bind_assoc]
  refine ((play.sim (fun _ _ => .refl _) _).bind fun _ => .refl _).trans ?_
  rw [sim_bind, sim_call, bind_assoc, bind_assoc, Scheme.euf, Scheme.forge]
  refine (Same.refl _).bind fun k => ?_
  simp only [Comp.bind]
  rw [sim_bind, sim_sim (h k) _ ((owner G).signer k.1 k.2) [] fun q l => by rw [sim_subst]; exact sim_pass .., bind_assoc, bind_assoc]
  refine (Same.refl _).bind fun o => ?_
  simp only [Comp.bind, Comp.sim, dice, Protocol.forged, bind, pure, dice_bind, bind_assoc, owner]
  refine (Same.refl _).bind fun μ => (Same.refl _).bind fun v => congrArg Comp.pure (Bool.eq_iff_iff.2 ?_) ▸ .refl _
  rw [Bool.and_eq_true _ v, @decide_eq_true_iff _ (_)]
  simp [st, Protocol.signed, and_comm]

theorem toBox_atMost (w : Protocol.BoxCall G → Bool) (pk sh n) :
    (toBox G B A pk sh).AtMost w n ↔ (dice (A pk)).Cost (fun q => (w (q.elim .fn .sign)).toNat) n := by
  rw [← dice_cost, toBox, ← Prog.bind_pure' (Prog.lift ..)]
  exact atMost_lift (S := Std G) (S' := G.BoxApi B) _ _ (fun | .inl _ | .inr _ => Equiv.refl _) (by rintro (_ | _) <;> rfl) w id _ n

/-- At most `q` calls of the hashes, `qc` calls of other functions that `p` selects, and `qs` signing queries. -/
def Budgeted (p : G.S.O.Q → Bool) (q qc qs : ℕ) : Prop := ∀ pk, (dice (A pk)).Cost (Sum.elim (fun q => q.isHash.toNat) fun _ => 0) q ∧
  (dice (A pk)).Cost (Sum.elim (fun q => (Scheme.Query.otherIn p q).toNat) fun _ => 0) qc ∧ (dice (A pk)).Cost signs qs

theorem toBox_bounded {p q qc qs} (h : Budgeted G A p q qc qs) : Protocol.BoxBounded (toBox G B A) 0 ⟨q, qs, 0, 0, 0⟩ ∧
    ∀ pk sh, (toBox G B A pk sh).AtMost (Protocol.BoxCall.leadsTo (Protocol.Call.isFn (Scheme.Query.otherIn p))) qc := by
  simp only [Protocol.BoxBounded, toBox_atMost]
  refine ⟨fun pk _ => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun pk _ => ?_⟩
  any_goals (convert cost_zero _ using 2 with q; rcases q with _ | _ <;> rfl)
  · convert (h pk).1 using 2 with q; rcases q with _ | _ <;> rfl
  · convert (h pk).2.2 using 2 with q; rcases q with _ | _ <;> rfl
  · convert (h pk).2.1 using 2 with q; rcases q with _ | _ <;> rfl

/-- The standard game against the owner, with random oracles for the hashes and a uniform family of permutations under the other functions. -/
noncomputable def cipherGame {κ n} (fns : Selection.Cipher κ n → G.S.Others) : PMF Bool :=
  (idealCipher (BitVec κ) (BitVec n)).bind fun π => rom (unif _) (((owner G).euf fun pk => dice (A pk)).subst (fix G.S (fns (ofPerms π))))

theorem cipherGame_eq {κ n} (fns : Selection.Cipher κ n → G.S.Others) (rule f) :
    (cipherGame G A fns true).toReal = (Selection.icm fun E => G.S.probROM (fns E) (G.deployed B rule f (toBox G B A)) : ℚ) := by
  have same {α} {c c' : Comp G.S.Query G.S.All.R α} (h : Same c c') (o) : Same (c.subst (fix G.S o)) (c'.subst (fix G.S o)) :=
    fun _ _ _ => by rw [run_subst, run_subst, h]
  rw [Selection.icm, expect_real, cipher_eq]
  simp only [probROM_eq, wins, (same (deployed_same G B A rule f) _).rom]
  rw [mean_map, bind_toReal, cipherGame]

/-- Theorem 12(a) with the protocol: MQOM with correlated trees. -/
theorem mqom_bound (seeded) [DecidableEq (Mqom.PK .fast)] (n t point corrupt mu digest) :
    let G : Protocol := ⟨Mqom.withOwner .fast seeded, n, t, point, corrupt, 256, mu, digest⟩
    G.Valid → corrupt.length < t → (∀ msg, (mu msg).AtMost Mqom.Call.counts 0) → (∀ pk msg, (digest pk msg).AtMost Mqom.Call.counts 0) →
    ∀ rule (H : Mqom.Hashes .fast) f A (q qc qs : ℕ), Budgeted G A Mqom.Call.counts q qc qs → qs ≤ 2 ^ 64 →
    let A' := G.behind rule (G.ofBox _ (toBox G ⟨5, 128⟩ A))
    let pr (game : Prog G.S.All Bool) := Selection.icm fun E => G.S.probROM ((Mqom.cipherIn H).fns E) game
    (cipherGame G A (Mqom.cipherIn H).fns true).toReal ≤
      (pr (G.S.nmaGame (G.S.nmaForger Mqom.sim (G.reduction A'))) + Mqom.advPgow H (Mqom.reduction 4 qs (G.S.distinguisher Mqom.sim (G.reduction A'))) +
        pr (G.crGame (G.collisionFinder A')) + (pr (G.withPrf f (G.experiment A')) - pr (G.withRandom (G.experiment A'))) +
        (if seeded then 8 else 4) * (qc + 4352 * qs + 2 * 4288 + 26078 : ℕ) / 2 ^ 128 + qs / 2 ^ 111 + (q + 4 * qs : ℕ) / 2 ^ 190 : ℚ) ∧
    ∀ pk, (Mqom.reduction 4 qs (G.S.distinguisher Mqom.sim (G.reduction A')) pk).AtMost Mqom.GuessQ.isGuess (8 * (qc + 4352 * qs + 2 * 4288 + 26078 + 26078 * qs)) := by
  intro G hG hc hm hd rule H f A q qc qs h hs A' pr
  rw [cipherGame_eq G ⟨5, 128⟩ A _ rule f, Rat.cast_le]
  simpa only [zero_add, mul_zero, add_zero, Nat.cast_zero, zero_div] using Mqom.deployedIdeal seeded n t point corrupt mu digest hG hc hm hd rule H f _ 0 qc _
    (toBox_bounded G _ A h).1 (toBox_bounded G _ A h).2 (by simpa using hs)

/-- The same for MQOM with one tree and the compact table. -/
theorem mqomOne_bound [DecidableEq (Mqom.PK .fast)] (n t point corrupt mu digest) :
    let G : Protocol := ⟨MqomOne.compact .fast, n, t, point, corrupt, 256, mu, digest⟩
    G.Valid → corrupt.length < t → (∀ msg, (mu msg).AtMost Mqom.Call.counts 0) → (∀ pk msg, (digest pk msg).AtMost Mqom.Call.counts 0) →
    ∀ rule (H : Mqom.Hashes .fast) f A (q qc qs : ℕ), Budgeted G A Mqom.Call.counts q qc qs → qs ≤ 2 ^ 64 →
    let A' := G.behind rule (G.ofBox _ (toBox G ⟨5, 128⟩ A))
    let pr (game : Prog G.S.All Bool) := Selection.icm fun E => G.S.probROM ((Mqom.cipherIn H).fns E) game
    (cipherGame G A (Mqom.cipherIn H).fns true).toReal ≤
      (pr (G.S.nmaGame (G.S.nmaForger MqomOne.compactSim (G.reduction A'))) +
        pr (G.crGame (G.collisionFinder A')) + (pr (G.withPrf f (G.experiment A')) - pr (G.withRandom (G.experiment A'))) +
        8 * (qc + 61033 * qs + 2 * 4288 + 26111 : ℕ) / 2 ^ 128 + qs / 2 ^ 110 + (q + 4 * qs : ℕ) / 2 ^ 190 : ℚ) := by
  intro G hG hc hm hd rule H f A q qc qs h hs A' pr
  rw [cipherGame_eq G ⟨5, 128⟩ A _ rule f, Rat.cast_le]
  simpa only [zero_add, mul_zero, add_zero, Nat.cast_zero, zero_div] using MqomOne.deployedIdeal n t point corrupt mu digest hG hc hm hd rule H f _ 0 qc _
    (toBox_bounded G _ A h).1 (toBox_bounded G _ A h).2 (by simpa using hs)

/-- The same for SDitH, where the remaining functions are drawn from `hashes`. -/
theorem sdith_bound (P) (T) (hT : T ∈ Sdith.tables P) [DecidableEq Sdith.PK] (n t point corrupt keyBits mu digest) :
    let G : Protocol := ⟨T.scheme, n, t, point, corrupt, keyBits, mu, digest⟩
    G.Valid → corrupt.length < t → (∀ msg, (mu msg).AtMost Sdith.Call.isCipher 0) → (∀ pk msg, (digest pk msg).AtMost Sdith.Call.isCipher 0) →
    ∀ hashes : Prog Sig.empty (Sdith.Hashes P), (P.cipher → hashes.expect Sdith.selCalls ≤ 2 ^ 14) →
    ∀ rule f A (q qc qs : ℕ), Budgeted G A Sdith.Call.isCipher q qc qs → qs ≤ 2 ^ 64 →
    let A' := G.behind rule (G.ofBox _ (toBox G ⟨7, 128⟩ A))
    let pr (game : Prog G.S.All Bool) := Sdith.mean hashes fun o => G.S.probROM o game
    (((law hashes).bind fun H => cipherGame G A (Sdith.cipherIn H).fns) true).toReal ≤
      (pr (G.S.nmaGame (G.S.nmaForger T.sim (G.reduction A'))) + pr (G.crGame (G.collisionFinder A')) +
        (pr (G.withPrf f (G.experiment A')) - pr (G.withRandom (G.experiment A'))) + T.terms qc 0 ⟨q, qs, 0, 0, 0⟩ : ℚ) := by
  intro G hG hc hm hd hashes hsel rule f A q qc qs h hs A' pr
  have := Sdith.deployedIdeal P T hT n t point corrupt keyBits mu digest _ qc 0 _
    ⟨hG, hc, hm, hd, (toBox_bounded G ⟨7, 128⟩ A h).1, by simpa using hs, (toBox_bounded G _ A h).2⟩ hashes hsel rule f
  rw [← bind_toReal]
  simp only [cipherGame_eq G ⟨7, 128⟩ A _ rule f]
  exact (expect_real ..).symm.trans_le (Rat.cast_le.2 this)

end Games.N000008
