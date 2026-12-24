import Validator.ValidatorProofs.Seals
import Validator.ValidatorProofs.LeafKeepTest
import Validator.ValidatorProofs.WordChecks
import Validator.ValidatorProofs.Top
import Validator.ValidatorProofs.FrontTop
import Validator.ValidatorProofs.RefEquation
import Validator.ValidatorProofs.Glue
import Authority.AuthorityProofs.LeafRelation
import Authority.AuthorityProofs.ApprovalReference
import Authority.AuthorityProofs.ApprovalTop
/-! What the seals show of an item, with its approval. -/
open Finset
set_option linter.deprecated false
namespace ByteValidator
open SealFront
attribute [local irreducible] Tables.gw ApTab.words GW.w5 ApW.a5 Tables.keep Tables.pre Tables.okW Tables.ok Tables.census Tables.censusFacts Prog.wf PFile.agree
  PFile.agreeA PFile.fixedA PFile.fixedOk ApTab.can ApTab.test
/-- The checks of a group, for any tables; of an approval, for any hm. -/
def chk0 (T : Tables) (x : Stmt) (co c1 rt : Str) (ms : List Str) : Prop := ∃ h : T.ok ∧ T.census ∧ T.nO ≤ 160, Tables.Chk (Tables.ok_of _ h.1) x co c1 rt ms
noncomputable def apI {hm} (h : (ApTab.can hm).test hm) : ApI (.can hm) hm := (apV _ _ h).some
def achk (hm co rt m2 m3 : Str) : Prop := 112 ≤ rt.length ∧ ∃ h, (apI (hm := hm) h).chk co rt m2 m3
def akeep (hm co m2 m3 : Str) (p : ℕ) (u : Str) : Prop := ∀ h, (apI (hm := hm) h).keep co m2 m3 p u
def ApShows (hm : Str) (S : Str → Prop) (as ac pc : Str) : Prop := ∃ d : ABody, let pl := ((apPlaces (ac.drop 1232)).getD · 0)
  d.Sp S as pl ∧ achk hm (ac.take 1232) d.rt d.m2 d.m3 ∧ (∀ q < 37, akeep hm (ac.take 1232) d.m2 d.m3 (pl q) (d.col q)) ∧ sl d.rt 0 112 = pc
def Shows (T : Tables) (hm : Str) (S : Str → Prop) (i : Item) : Prop := let o := i.oct T; ∃ b : Body, (o.Sp S (i.st.g % 8) b ∧
  chk0 T i.st.norm o.ctx b.c1 b.rt (b.ms 6) ∧ (∀ p ∈ o.places, T.keep o.ctx (b.m 1) (b.m 6) p (b.col p)) ∧ Tie S i.st (portsAt b.c1)) ∧
  (i.pair → ApShows hm S i.st.as i.ac (pcOf b.c1 b.rt))
variable {fl : Files Lib}
theorem W2 {t : Item} (p : t.pair) (j k) : fl.W t j (4 * k + 2) = (fl.x.ap.words t.st.as t.st.m t.st.g t.ac).a2[k]! := by
  simp only [Files.W, Files.wd, p, word4, show (4 * k + 2) % 4 = 2 by omega, show (4 * k + 2) / 4 = k by omega, if_true, Nat.reduceEqDiff, if_false]
/-- The files of one step pass the tests and agree with the reference rows. -/
def Files.Fine (fl : Files Lib) : Prop := (fl.fixed ∧ fl.x.pair.P.fixedOk fl.x.pair.fw fl.fa fl.tb ∧ fl.x.full.P.fixedOk fl.x.full.fw fl.fa fl.tb ∧
  fl.x.pair.P.fixedA fl.x.pair.fw fl.fa fl.tb) ∧ fl.x.pair.P.Agree fl.x.pair.fw fl.tb ∧ fl.x.full.P.Agree fl.x.full.fw fl.tb ∧ fl.x.pair.P.AgreeA fl.x.pair.fw fl.fa fl.tb
def Files.Good (f : Files Lib) : Prop := f.fixedCan ∧ ∀ s ≤ f.x.two.toNat, (f.on s).Fine
theorem shows (F : fl.Fine) {hm} (ap : fl.x.ap = .can hm) (ts : (ApTab.can hm).test hm) {i : Item} {n} (io : i.Ok n) (ow : fl.tb.okW i) {Kn : St → Prop} {In : ℕ → St}
    (G : Prog) (e : G = if i.pair then fl.x.pair else fl.x.full) (H : ∀ m < G.P.ncall, Kn (mid (In m) 3)) (r : ∀ j < G.P.nr, G.P.row G.fw (xOf In) (fl.W i j) j = 0) :
    Shows fl.tb hm (Spelled 3 Kn) i := by
  obtain ⟨⟨ok, f1, f2, f3⟩, a1, a2, a3⟩ := F
  simp only [Files.fixed, Bool.and_eq_true, decide_eq_true_eq] at ok
  replace ok := and_assoc.1 ok.1.1.1
  have k := Tables.ok_of _ ok.1
  have v1 : ∀ j k, 40 ≤ j → fl.W i j (4 * k + 1) = 0 := fun j k v => by rw [Files.W, if_pos (by omega), if_neg (by omega)]
  have dg : ∀ k < 7, (((i.oct fl.tb).pts.getD k []).drop 64).take 60 = sl i.st.stub (60 * k) 60 := fun k v => by simp [Item.oct, v, sl, List.take_take]
  have kp : ∀ {m1 m6 t u}, (∃ q < 40, (i.oct fl.tb).places.getD q 0 = t ∧ ColOk fl.tb (fun j => (fl.tb.gw fl.tb.pre i).w[fl.tb.PC + 64 * fl.tb.NB * q + j]!)
      (fun k => fl.W i q (4 * k + 1)) m1 m6 u) → fl.tb.keep (i.oct fl.tb).ctx m1 m6 t u := by
    rintro _ _ _ _ ⟨q, k1, rfl, k2⟩
    have := Tables.keep_of k ow k1 ((congrArg (ColOk _ _ · _ _ _) (funext fun d => by
      rw [Files.W, if_pos (by omega), if_pos (by omega), Nat.sub_zero, show (4 * d + 1) / 4 = d by omega])).mp k2)
    simpa [Item.pl, Item.oct] using this
  cases p : i.pair <;> rw [p] at e <;> subst e
  · obtain ⟨N, q, q1, q2, q3, q4, q5⟩ := eqB _ _ _ _ _ _ (fl.W i) _ i.st (i.oct fl.tb) f2 a2 H r (fl.W0 i) v1
      (fun j k _ => by rw [Files.W, if_neg (by omega), if_pos (by omega), if_neg (by simp [p])]) io.1 (Tables.low' ow) (placesOf_len _ _) dg
    exact ⟨q, ⟨q1, ⟨ok, Tables.chk k N i q q2 (by omega)⟩, fun t v => kp (q5 t v), q4⟩, fun e => by simp [p] at e⟩
  · have s := io.1.2.1
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at s
    have la : i.st.as.length = 180 := io.2.2.2.1.trans (if_pos p)
    obtain ⟨lw, wd⟩ := (apI ts).words _ _ i.st.g _ la s.2.1 (io.2.2.2.2.trans (if_pos p))
    obtain ⟨N, q, ⟨q1, q2, q3, q4, q5⟩, d, d1, d2, ⟨d3, d4, d5⟩, -⟩ := eqB2 _ _ _ _ _ _ (fl.W i) _ i.st (i.oct fl.tb) _ _ f1 a1 H r
      (fl.W0 i) v1 (fun j k v => by rw [Files.W, if_neg (by omega), if_pos (by omega), if_pos p, if_neg (by omega)]) io.1 (Tables.low' ow) (placesOf_len _ _) dg
      f3 a3 (fun j k => ap ▸ W2 p j k) la lw
    obtain ⟨w1, w2⟩ := wd _ _ _ _ ⟨d2.1, d2.2, d2.3, d2.4, d2.5, fun a u b v => by
      have w : ∀ k, fl.W i (fl.fa + (5 * a + b)) (4 * k + 3) = ((ApTab.can hm).words i.st.as i.st.m i.st.g i.ac).p5 (5 * a + b) k := fun k => by
        rw [Files.W, if_neg (by omega), if_pos (by omega), if_pos p, if_pos (by omega), Nat.add_sub_cancel_left, show (4 * k + 3) / 4 = k by omega, ap]
      simpa only [w] using d2.c a u b v⟩
    exact ⟨q, ⟨q1, ⟨ok, Tables.chk k N i q q2 (by omega)⟩, fun t v => kp (q5 t v), q4⟩, fun _ => ⟨d, d1, ⟨by omega, ts, w1⟩, fun q l _ => w2 q l,
      d3.trans (pcOf_eq (by omega) (by omega)).symm⟩⟩
theorem on_ap (f : Files Lib) (s) : (f.on s).x.ap = f.x.ap := by unfold Files.on; dsimp only; split <;> rfl
theorem proves {f0 : Files Lib} (ok : f0.Good) : Proves theM f0 fun S i => Shows (f0.at i.st.step).tb f0.x.ap.hm S i := by
  intro l lo
  show (f0.ver l).Safe _ _
  unfold Files.ver XP.test
  split <;> [skip; trivial]
  rename_i u
  have u := fun i m => Bool.and_eq_true_iff.1 (all_task u i m)
  obtain ⟨g1, g2⟩ := groups_ok ([0, 1].flatMap fun s => let u := l.filter (·.st.step = s)
    [((f0.on s).x.pair, (u.filter (·.pair)).toArray), ((f0.on s).x.full, (u.filter (!·.pair)).toArray)])
  refine (back_safe theM rfl _ _ _ (front_ok _ (fun t => (f0.on t.st.step).W t) (f0.groups l) (fun t => ?_) fun g m => ?_)).mono fun z Us ⟨In, R, H⟩ i m => ?_
  · rw [← apply_ite Tables.pre]; exact (f0.on _).wlin t
  · obtain ⟨z, m, e, n⟩ := g1 g m
    obtain ⟨s, -, m⟩ := List.mem_flatMap.1 m
    obtain ⟨i, v⟩ := Array.exists_mem_of_size_pos n
    have v : i ∈ l.filter (·.st.step = s) := by
      rcases List.mem_pair.1 m with rfl | rfl <;> exact (List.mem_filter.1 (List.mem_toArray.1 v)).1
    have x := (ok.2 s (of_decide_eq_true (List.mem_filter.1 v).2 ▸ of_decide_eq_true (u i (List.mem_filter.1 v).1).1)).1.1
    simp only [Files.fixed, Bool.and_eq_true] at x
    rcases List.mem_pair.1 m with rfl | rfl
    exacts [e ▸ x.1.1.2.1, e ▸ x.1.1.2.2]
  have io := lo.1 i m
  have g2 := fun z v => g2 z (List.mem_flatMap.2 ⟨i.st.step, by have := io.2.1.1; simp; omega, v⟩) i
  obtain ⟨a, ts⟩ := Bool.and_eq_true_iff.1 ok.1
  have a := (of_decide_eq_true a).2
  obtain ⟨g, x, h, y⟩ : ∃ g ∈ f0.groups l, g.G = (if i.pair then (f0.on i.st.step).x.pair else (f0.on i.st.step).x.full) ∧ i ∈ g.its := by
    cases e : i.pair
    exacts [g2 _ (.tail _ (.head _)) (by simp [m, e]), g2 _ (.head _) (by simp [m, e])]
  obtain ⟨n, b, r⟩ := R g x i y
  exact shows (ok.2 _ (of_decide_eq_true (u i m).1)) ((on_ap _ _).trans a) ((congrArg (·.test f0.x.ap.hm) a).symm.trans ts) io (u i m).2 _ h (fun k v => H _ (by omega)) r
theorem tests_few (fl : Files Lib) : Pr (fun r => fl.tests r ∧ ¬ fl.Fine) ≤ 3 / 2 ^ 125 := by
  refine (Pr_or fun r x => ?_).trans ((add_le_add (eqATest fl.x.pair.P fl.x.pair.fw fl.fa fl.tb) ((Pr_or fun _ => id).trans
    (add_le_add (eqA fl.x.pair.P fl.x.pair.fw fl.fa fl.tb) (eqA fl.x.full.P fl.x.full.fw fl.fa fl.tb)))).trans (by norm_num))
  have o := x.1
  simp only [Files.tests, Bool.and_eq_true] at o
  by_contra n
  simp only [not_or, not_and, not_not] at n
  exact x.2 ⟨⟨o.1.1.1.1, (Bool.and_eq_true_iff.1 o.1.1.2).1, (Bool.and_eq_true_iff.1 o.1.2).1, (Bool.and_eq_true_iff.1 o.2).1⟩, n.2.1 o.1.1.2, n.2.2 o.1.2, n.1 o.2⟩
theorem ok_on {c r} (h : theM.ok c fl r) : fl.fixedCan ∧ ∀ s ≤ fl.x.two.toNat, (fl.on s).tests r := by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).1
  refine (Bool.and_eq_true_iff.1 a).imp_right fun a s l => ?_
  cases e : fl.x.two <;> simp only [e, Bool.toNat_false, Bool.toNat_true, Bool.not_true, Bool.false_or] at l b <;> interval_cases s <;> assumption
theorem ok_armed {c r} (h : theM.ok c fl r) : fl.testHonest r ∧ ∀ s ≤ fl.x.two.toNat, let T := (fl.at s).tb; (T.blind ∧ T.NPW = 113) ∧ T.censusWide :=
  (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).2).imp_right fun a s l => by
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using List.all_eq_true.1 a s (List.mem_range.2 (Nat.lt_succ_of_le l))
theorem good_few (c) (fl : Files Lib) : Pr (fun r => theM.ok c fl r ∧ ¬ fl.Good) ≤ 1 / 2 ^ 122 := by
  refine (Pr_or fun r x => ?_).trans ((add_le_add (tests_few (fl.on 0)) (tests_few (fl.on 1))).trans (by norm_num))
  obtain ⟨a, b⟩ := ok_on x.1
  refine by_contra fun n => x.2 ⟨a, fun s l => by_contra fun y => n ?_⟩
  have := b s l
  obtain rfl | rfl : s = 0 ∨ s = 1 := by have := fl.x.two.toNat_le; omega
  exacts [.inl ⟨this, y⟩, .inr ⟨this, y⟩]
end ByteValidator
#print axioms ByteValidator.proves
