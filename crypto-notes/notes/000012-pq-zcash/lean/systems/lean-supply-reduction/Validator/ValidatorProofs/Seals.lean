import Validator.ValidatorParts.Validator
import Validator.ValidatorProofs.LeafIface
import Validator.ValidatorProofs.FrontIface
import Validator.ValidatorProofs.EqIface
import Validator.ValidatorProofs.Appr
/-! The seals of theV are sound, from front, back, eq and leaf. -/
open Finset
set_option linter.deprecated false
namespace ByteValidator
open SealFront
attribute [local irreducible] Tables.gw ApTab.words GW.w5 ApW.a5 Tables.keep Tables.pre Tables.okW Tables.ok Tables.census Prog.wf PFile.agree
theorem sum_win (nu : V) (o n : ℕ) (p : ℕ → F) :
    ∑ j ∈ range n, nu[o + j]! * p j = ∑ j ∈ range nu.size, nu[j]! * if o ≤ j ∧ j < o + n then p (j - o) else 0 := by
  rw [sum_subset (range_subset_range.2 (Nat.le_add_left nu.size (o + n))) fun j _ h => by rw [get_ge (by simpa using h), zero_mul],
    sum_range_add, sum_range_add, sum_eq_zero (s := range o) fun j m => by rw [if_neg (by have := mem_range.1 m; omega), mul_zero],
    sum_eq_zero (s := range nu.size) fun j m => by rw [if_neg (by omega), mul_zero], zero_add, add_zero]
  exact sum_congr rfl fun j m => by rw [if_pos (by have := mem_range.1 m; omega), Nat.add_sub_cancel_left]
theorem word4 (a b c d : V) (k) : word #[a, b, c, d] k = (if k % 4 = 0 then a else if k % 4 = 1 then b else if k % 4 = 2 then c else d)[k / 4]! := by
  have h : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  unfold word
  rcases h with h | h | h | h <;> rw [h] <;> rfl
namespace Files
variable (fl : Files Lib)
/-- The words of item t for row j. -/
noncomputable def W (t : Item) (j k : ℕ) : F :=
  if k % 4 = 1 then if 0 ≤ j ∧ j < 0 + 40 then (fl.tb.gw fl.tb.pre t).p (j - 0) (k / 4) else 0
  else if k % 4 = 3 then if t.pair then if fl.fa ≤ j ∧ j < fl.fa + 185 then (fl.x.ap.words t.st.as t.st.m t.st.g t.ac).p5 (j - fl.fa) (k / 4) else 0 else 0
  else word (fl.wd fl.tb.pre t #[]) k
theorem wlin : WLin (fl.wd fl.tb.pre) fl.W := fun t nu k => by
  have h : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  simp only [W, wd, apply_ite (word · k), word4]
  rcases h with h | h | h | h <;> simp only [h, if_true, Nat.reduceEqDiff, if_false, ite_self] <;> refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> try omega
  · exact fun _ => trivial
  · simp only [← sum_win nu 0 40 ((fl.tb.gw fl.tb.pre t).p · (k / 4)), GW.w5_get]; simp only [zero_add]
  · exact fun _ => trivial
  · split
    · rw [← sum_win nu fl.fa 185 (ApW.p5 _ · (k / 4)), ApW.a5_get]
    · simp
theorem W0 (t j k) : fl.W t j (4 * k) = (fl.tb.gw fl.tb.pre t).w[k]! := by
  simp only [W, wd, apply_ite (word · (4 * k)), word4, Nat.mul_mod_right, if_true, Nat.reduceEqDiff, if_false, ite_self, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
end Files
theorem placesOf_len : ∀ n s, (placesOf n s).length = n
  | 0, _ => rfl
  | n + 1, _ => congrArg (· + 1) (placesOf_len n _)
theorem all_task {α : Type} {f : α → Bool} {l : List α} (h : ((l.map fun i => Task.spawn fun _ => f i).map Task.get).all id) : ∀ i ∈ l, f i :=
  fun _ m => List.all_eq_true.1 h _ (List.mem_map_of_mem (List.mem_map_of_mem m))
theorem sealed (bk : Back) (fr : FrontV) (gr : GroupsV) (eb : EqB) (lf : LeafV) (M : Mods Lib) (c) {fl} (mv : M.ver = Files.ver) (mp : M.pass = SealLevels.pass)
    (mk : M.keep = fun fl => fl.tb.keep) (ok : fl.fixed) (f1 : fl.x.pair.P.fixedOk fl.x.pair.fw fl.fa fl.tb) (f2 : fl.x.full.P.fixedOk fl.x.full.fw fl.fa fl.tb)
    (a1 : fl.x.pair.P.Agree fl.x.pair.fw fl.tb) (a2 : fl.x.full.P.Agree fl.x.full.fw fl.tb) : ∃ L : LeafI M c fl, L.Sealed := by
  simp only [Files.fixed, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, w1, w2⟩, -⟩, fa⟩ := ok
  have f3 := f1
  simp only [PFile.fixedOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at f3
  obtain ⟨L, p, h⟩ := lf M c fl (congrFun mk fl) t1 t2 t3 f3.1.1.1.1.1.1 f3.1.1.1.1.1.2
  refine ⟨L, fun l lo => ?_⟩
  rw [mv]
  unfold Files.ver XP.test
  split <;> [skip; trivial]
  rename_i u
  obtain ⟨g1, g2, g3⟩ := gr fl.x.pair fl.x.full (l.filter (·.pair)).toArray (l.filter (!·.pair)).toArray
  refine (bk M mp _ _ _ (fr _ _ (fl.groups l) fl.wlin fun g m => (g1 g m).elim (· ▸ w1) (· ▸ w2))).mono fun z Us ⟨In, R, H⟩ i m => ?_
  have io := lo.1 i m
  obtain ⟨l1, l2, l3⟩ := h i io (all_task u i m)
  have key : ∀ G : Prog, G.P.fixedOk G.fw fl.fa fl.tb → G.P.Agree G.fw fl.tb → (i.pair → fl.fa + 185 ≤ G.P.az.size) →
      (∃ g ∈ fl.groups l, g.G = G ∧ i ∈ g.its) → L.Shows (Spelled 3 (z.Holds (mkV M) (z.cols Us))) i := by
    rintro _ f a s ⟨g, x, rfl, y⟩
    obtain ⟨n, b, e⟩ := R g x i y
    obtain ⟨-, q, q1, q2, q3, q4, q5⟩ := eb _ _ _ _ _ _ (fl.W i) _ i.st (i.oct fl.tb) f a (fun k v => H _ (by omega)) e
      (fl.W0 i)
      (fun j k v => by rw [Files.W, if_pos (by omega), if_neg (by omega)])
      (fun j k v => by
        rw [Files.W, if_neg (by omega), if_pos (by omega)]
        split; exacts [if_neg (by have := s ‹_›; omega), rfl])
      io.1 l1 (placesOf_len _ _) fun k v => by simp [Item.oct, v, sl, List.take_take]
    refine ⟨q, q1, l2 q q2 q3, fun t v => ?_, p ▸ q4⟩
    obtain ⟨k, k1, rfl, k2⟩ := q5 t v
    rw [mk]
    refine l3 k k1 _ _ _ ((congrArg (ColOk _ _ · _ _ _) (funext fun d => ?_)).mp k2)
    rw [Files.W, if_pos (by omega), if_pos (by omega), Nat.sub_zero, show (4 * d + 1) / 4 = d by omega]
  cases e : i.pair
  · exact key _ f2 a2 (by simp [e]) (g3 i (by simp [m, e]))
  · exact key _ f1 a1 (fun _ => fa) (g2 i (by simp [m, e]))
theorem Pr_or {Ω : Type} [Fintype Ω] {E A B : Ω → Prop} (h : ∀ x, E x → A x ∨ B x) : Pr E ≤ Pr A + Pr B := by
  unfold Pr mean
  rw [← add_div, ← sum_add_distrib]
  gcongr with x
  have := h x
  by_cases E x <;> by_cases A x <;> by_cases B x <;> simp_all
/-- The soundness statement, Sound theM. -/
theorem sound (bk : Back) (fr : FrontV) (gr : GroupsV) (ea : EqA) (eb : EqB) (lf : LeafV) (c fl) :
    Pr (fun r => theM.ok c fl r ∧ ¬ ∃ L : LeafI theM c fl, L.Sealed) ≤ 1 / 2 ^ 120 := by
  refine (Pr_or fun r x => ?_).trans ((add_le_add (ea fl.x.pair.P fl.x.pair.fw fl.fa fl.tb) (ea fl.x.full.P fl.x.full.fw fl.fa fl.tb)).trans (by norm_num))
  have o := x.1
  simp only [theM, Bool.and_eq_true] at o
  exact (not_and_or.1 fun y => x.2 (sealed bk fr gr eb lf theM c rfl rfl rfl o.1.1 (Bool.and_eq_true_iff.1 o.1.2).1 (Bool.and_eq_true_iff.1 o.2).1 y.1 y.2)).imp (⟨o.1.2, ·⟩) (⟨o.2, ·⟩)
end ByteValidator
#print axioms ByteValidator.sound
