import Hiding.HidingStatement
import Hiding.Code.BundleCloser
import NextBlock.Proofs.ListOrder
import Acceptance.AcceptanceProofs.Takes
/-! What the load test gives the prover and the closer. -/
set_option linter.deprecated false
namespace ByteValidator
attribute [local irreducible] Tables.full Tables.blind Tables.ok Tables.census Tables.censusFacts Files.testHonest ApTab.test ApTab.can Raws.of Raws.check
variable {c : Cfg} {g : Log} {r : Coin} {D}
theorem roomy_of {f : Raws} (h : f.check c g = some D) : Roomy c f.load :=
  let ⟨_, e, _⟩ := (roomy_ok h).2.2 _ (.head _); (Option.ite_none_right_eq_some.1 e).1.1
theorem lim_at {f : Raws} (h : f.check c g = some D) {i z} (e : (c.b0 :: c.brs)[i]? = some z) : let st := f.load.net.steps.getD i []
    c.no z.bd = i ∧ 2 ^ 16 + 257300 ≤ (f.load.kit i).rules.r[9]! ∧ (∃ u ∈ st.getLast?, u.1 = z.K) ∧ ∀ u ∈ st.zipIdx, u.1.1 = ((f.load.kit i).at u.2).tb.K := by
  obtain ⟨-, ⟨⟨-, n⟩, -⟩, l⟩ := roomy_ok h
  obtain ⟨y, l, -, a, -, b⟩ := l _ (List.mem_of_getElem? e)
  obtain ⟨u, rfl⟩ := List.getElem?_eq_some_iff.1 e
  have o : c.no (c.b0 :: c.brs)[i].bd = i := (List.findIdx_eq u).2 ⟨decide_eq_true rfl, fun j v => decide_eq_false fun x =>
    v.ne ((List.Nodup.getElem_inj_iff n (hi := by simpa using v.trans u) (hj := by simpa using u)).1 (by simpa only [List.getElem_map] using x))⟩
  simp only [limL, o] at l
  obtain ⟨⟨-, -, ⟨s, -⟩, t⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 l
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast s] at b
  exact ⟨o, by dsimp only at a; omega, ⟨_, List.getLast?_eq_some_getLast s, b⟩, fun u m => (t u m).1⟩
theorem kit_at {f : Raws} (h : f.check c g = some D) (ok : f.load.ok theM c r) {i} (l : i ≤ f.bs.length) : let k := f.load.kit i
    theM.ok c k r ∧ k.x.ap.hm = f.b0.k.hm ∧ (f.load.net.steps.getD i []).length ≤ k.x.two.toNat + 1 ∧ k.rules.r[9]! ≤ 2 ^ 28 := by
  obtain ⟨x, e⟩ : ∃ x, (f.b0 :: f.bs)[i]? = some x := ⟨_, List.getElem?_eq_getElem (Nat.lt_succ_of_le l)⟩
  have m := List.mem_of_getElem? e; have s := (roomy_ok h).1.2
  obtain ⟨⟨⟨-, a, -⟩, -⟩, n, -⟩ := (check_ok h e).1
  simp only [Raws.sane, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at s
  rw [kit_eq e, Raws.load, List.getD_eq_getElem?_getD, List.getElem?_map, e]
  refine ⟨List.all_eq_true.1 (Bool.and_eq_true_iff.1 ok).2 _ (List.mem_map_of_mem (f := (·.files)) m), (lib_eq _).1.trans (hm_eq h e), ?_,
    by simpa [Br0.files, Kit0.files] using (s.2 x m).1.1.1.2.2.2.1⟩
  rw [show x.files.x.two = _ from (lib_eq _).2]
  simp only [Option.map_some, Option.getD_some, Br0.steps, List.length_map, List.length_zipIdx, n]
  generalize x.k.ns = y at a
  revert y; decide
theorem ok_at {fl} (h : (Raws.of fl).check c g = some D) (ok : (Raws.of fl).load.ok theM c r) {b s : ℕ} {u} (e : ((Raws.of fl).load.net.steps.getD b [])[s]? = some u) :
    Mk.okB fl [b, s, u.1] := by
  have l : b ≤ (Raws.of fl).bs.length := by_contra fun n => by rw [List.getD_eq_default _ _ (by simp [Raws.load]; omega)] at e; cases e
  have k := (lim_at h (List.getElem?_eq_getElem (Nat.lt_succ_of_le (l.trans_eq (roomy_ok h).1.1)))).2.2.2 _ (List.mk_mem_zipIdx_iff_getElem?.2 e)
  have t := fun {u v : Bool} (h : (u && v) = true) => Bool.and_eq_true_iff.1 h
  have x := kit_at h ok l; have n := Nat.le_of_lt_succ ((List.getElem?_eq_some_iff.1 e).1.trans_le x.2.2.1)
  have a := t (t (t (t (t (t (t (t ((ok_on x.1).2 s n)).1).1).1).1).1).1).1; have d := (ok_armed x.1).2 s n
  have w := fun {u v : Bool} (a : u = true) (b : v = true) => Bool.and_eq_true_iff.2 ⟨a, b⟩
  exact w (w (w (w (w (t a.1).1 a.2) (decide_eq_true d.1.2)) (decide_eq_true k.symm)) (x.2.1 ▸ (test3_ok (ok_armed x.1).1).2 s n)) d.1.1
theorem armed : Armed (W := theN) theB := fun c fl r g bs n => by
  obtain ⟨⟨D, h⟩, ok, a, -⟩ := ok0 (f := Raws.of fl) n
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 a
  refine ⟨?_, fun z m => ?_⟩
  · exact (congrArg₂ ApTab.test ((of_decide_eq_true a).2.trans (congrArg _ (lib_eq _).1)) (lib_eq _).1).symm.trans b
  have m := List.mk_mem_zipIdx_iff_getElem?.1 m
  obtain ⟨o, y, ⟨u, e, k⟩, -⟩ := lim_at h m
  have l := (Nat.le_of_lt_succ (List.getElem?_eq_some_iff.1 m).1).trans_eq (roomy_ok h).1.1.symm
  obtain ⟨p, -, q⟩ := kit_at h ok l
  rw [List.getLast?_eq_getElem?] at e
  exact ⟨⟨_, k ▸ ok_at h ok e, fun i j => ⟨_, ok_at h ok (List.getElem?_eq_getElem (by omega))⟩⟩, _,
    if_pos (o.symm ▸ ⟨⟨l.trans_eq (List.length_map _).symm, q⟩, (ok_armed p).1⟩), o.symm ▸ y⟩
end ByteValidator
