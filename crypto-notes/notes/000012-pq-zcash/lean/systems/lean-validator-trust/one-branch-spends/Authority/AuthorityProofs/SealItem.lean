import Validator.ValidatorProofs.Seals
import Validator.ValidatorProofs.Leaf
import Validator.ValidatorProofs.Top
import Validator.ValidatorProofs.FrontTop
import Validator.ValidatorProofs.RefStrings
import Authority.AuthorityProofs.Items
import Authority.AuthorityProofs.LeafRelation
import Authority.AuthorityProofs.ApprovalEquations
import Authority.AuthorityProofs.ApprovalInterface
/-! What the seals show of an item, with its approval. -/
open Finset
set_option linter.deprecated false
namespace ByteValidator
open SealFront
/-- The approval on (m, g) with digests as and coins ac has a body d in S that meets the checks; its port is pc. -/
def ApI.Shows {T hm} (I : ApI T hm) (S : Str → Prop) (as m : Str) (g : ℕ) (ac pc : Str) : Prop := let pl := ((apPlaces (ac.drop 1232)).getD · 0)
  ∃ d : ABody, d.Sp S as pl ∧ (I.chk (ac.take 1232) d.rt d.m2 d.m3 ∧ ∀ q < 37, I.keep (ac.take 1232) d.m2 d.m3 (pl q) (d.col q)) ∧
    (sl d.rt 0 112 = pc ∧ d.rt.length = 4215) ∧ d.c1 = frame 30 (g * 2 ^ 36 + 2 ^ 32) (sl d.c1 0 32 ++ m ++ H d.rt)
variable {fl : Files Lib} (k : fl.tb.Ok) {hm : Str} (I : ApI fl.x.ap hm)
def ShowsOct (S : Str → Prop) (i : Item) : Prop := let o := i.oct fl.tb; ∃ b : Body, (o.Sp S (i.st.g % 8) b ∧
  Tables.Chk k i.st.norm o.ctx b.c1 b.rt (b.ms 6) ∧ (∀ p ∈ o.places, fl.tb.keep o.ctx (b.m 1) (b.m 6) p (b.col p)) ∧ Tie S i.st (portsAt b.c1)) ∧
  (i.pair → I.Shows S i.st.as i.st.m i.st.g i.ac (pcOf b.c1 b.rt))
attribute [local irreducible] Tables.gw ApTab.words GW.w5 ApW.a5 Tables.keep Tables.pre Tables.okW Tables.ok Tables.census Prog.wf PFile.agree
theorem W2 {t : Item} (p : t.pair) (j k) : fl.W t j (4 * k + 2) = (fl.x.ap.words t.st.as t.st.m t.st.g t.ac).a2[k]! := by
  simp only [Files.W, Files.wd, p, word4, show (4 * k + 2) % 4 = 2 by omega, show (4 * k + 2) / 4 = k by omega, if_true, Nat.reduceEqDiff, if_false]
theorem provesMods (e2 : EqB2) (M : Mods Lib) (mv : M.ver = Files.ver) (mp : M.pass = SealLevels.pass) (ok : fl.fixed)
    (f1 : fl.x.pair.P.fixedOk fl.x.pair.fw fl.fa fl.tb) (f2 : fl.x.full.P.fixedOk fl.x.full.fw fl.fa fl.tb)
    (a1 : fl.x.pair.P.Agree fl.x.pair.fw fl.tb) (a2 : fl.x.full.P.Agree fl.x.full.fw fl.tb)
    (f3 : fl.x.pair.P.fixedA fl.x.pair.fw fl.fa fl.tb) (a3 : fl.x.pair.P.AgreeA fl.x.pair.fw fl.fa fl.tb) : Proves M fl (ShowsOct k I) := by
  simp only [Files.fixed, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨-, w1, w2⟩, -⟩, -⟩ := ok
  intro l lo
  rw [mv]
  unfold Files.ver XP.test
  split <;> [skip; trivial]
  rename_i u
  obtain ⟨g1, g2, g3⟩ := groups_ok fl.x.pair fl.x.full (l.filter (·.pair)).toArray (l.filter (!·.pair)).toArray
  refine (back_safe M mp _ _ _ (front_ok _ _ (fl.groups l) fl.wlin fun g m => (g1 g m).elim (· ▸ w1) (· ▸ w2))).mono fun z Us ⟨In, R, H⟩ i m => ?_
  have io := lo.1 i m
  have ow := all_task u i m
  have v1 : ∀ j k, 40 ≤ j → fl.W i j (4 * k + 1) = 0 := fun j k v => by rw [Files.W, if_pos (by omega), if_neg (by omega)]
  have dg : ∀ k < 7, (((i.oct fl.tb).pts.getD k []).drop 64).take 60 = sl i.st.stub (60 * k) 60 := fun k v => by simp [Item.oct, v, sl, List.take_take]
  have kp : ∀ {m1 m6 t u}, (∃ q < 40, (i.oct fl.tb).places.getD q 0 = t ∧ ColOk fl.tb (fun j => (fl.tb.gw fl.tb.pre i).w[fl.tb.PC + 64 * fl.tb.NB * q + j]!)
      (fun k => fl.W i q (4 * k + 1)) m1 m6 u) → fl.tb.keep (i.oct fl.tb).ctx m1 m6 t u := by
    rintro _ _ _ _ ⟨q, k1, rfl, k2⟩
    have := Tables.keep_of k ow k1 ((congrArg (ColOk _ _ · _ _ _) (funext fun d => by
      rw [Files.W, if_pos (by omega), if_pos (by omega), Nat.sub_zero, show (4 * d + 1) / 4 = d by omega])).mp k2)
    simpa [Item.pl, Item.oct] using this
  cases e : i.pair
  · obtain ⟨g, x, h, y⟩ := g3 i (by simp [m, e])
    obtain ⟨n, b, r⟩ := R g x i y
    rw [h] at b r
    obtain ⟨N, q, q1, q2, q3, q4, q5⟩ := eqB _ _ _ _ _ _ (fl.W i) _ i.st (i.oct fl.tb) f2 a2 (fun k v => H _ (by omega)) r (fl.W0 i) v1
      (fun j k _ => by rw [Files.W, if_neg (by omega), if_pos (by omega), if_neg (by simp [e])]) io.1 (Tables.low' ow) (placesOf_len _ _) dg
    exact ⟨q, ⟨q1, Tables.chk k N i q q2 (by omega), fun t v => kp (q5 t v), q4⟩, fun p => by simp [e] at p⟩
  · obtain ⟨g, x, h, y⟩ := g2 i (by simp [m, e])
    obtain ⟨n, b, r⟩ := R g x i y
    rw [h] at b r
    have s := io.1.2.1
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at s
    have la : i.st.as.length = 180 := io.2.2.2.1.trans (if_pos e)
    obtain ⟨lw, wd⟩ := I.words _ _ i.st.g _ la s.2.1 (io.2.2.2.2.trans (if_pos e))
    obtain ⟨N, q, ⟨q1, q2, q3, q4, q5⟩, d, d1, d2, ⟨d3, d4, d5⟩, d6⟩ := e2 _ _ _ _ _ _ (fl.W i) _ i.st (i.oct fl.tb) _ _ f1 a1 (fun k v => H _ (by omega)) r
      (fl.W0 i) v1 (fun j k v => by rw [Files.W, if_neg (by omega), if_pos (by omega), if_pos e, if_neg (by omega)]) io.1 (Tables.low' ow) (placesOf_len _ _) dg
      f3 a3 (W2 e) la lw
    refine ⟨q, ⟨q1, Tables.chk k N i q q2 (by omega), fun t v => kp (q5 t v), q4⟩, fun _ => ⟨d, d1, wd _ _ _ _ ⟨d2.1, d2.2, d2.3, d2.4, d2.5, fun a u b v => ?_⟩,
      ⟨d3.trans (pcOf_eq (by omega) (by omega)).symm, d4⟩, d6⟩⟩
    have w : ∀ k, fl.W i (fl.fa + (5 * a + b)) (4 * k + 3) = (fl.x.ap.words i.st.as i.st.m i.st.g i.ac).p5 (5 * a + b) k := fun k => by
      rw [Files.W, if_neg (by omega), if_pos (by omega), if_pos e, if_pos (by omega), Nat.add_sub_cancel_left, show (4 * k + 3) / 4 = k by omega]
    simpa only [w] using d2.c a u b v
end ByteValidator
#print axioms ByteValidator.provesMods
