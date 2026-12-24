import UnprovedHeights.Proofs.RunInvariants
import UnprovedHeights.Proofs.PartsLink
/-! Code for heights A: the theorem. -/
set_option linter.deprecated false
namespace ByteValidator
open TakenAlike ExecLedger
variable {c : Cfg} {x : (ℕ → Bool) × List ByteArray} {r : Coin} {g : Log} {bs : List Str}
theorem laxO_iff : laxO c x r g bs ≠ none ↔ (Raws.of x.2).check c g ≠ none ∧ ∃ v, afterO theM c (Raws.of x.2).load g x.1 r bs = some v := by
  rw [laxO]; cases (Raws.of x.2).check c g <;> cases afterO theM c (Raws.of x.2).load g x.1 r bs <;> simp
theorem parse_like {bs'} (l : List.Forall₂ Like bs' bs) (ch) : parse c bs' = some ch → parse c bs = some ch := fold_like Like.add l _ _
theorem otherIn : OtherIn := fun _ _ _ _ _ _ e => by
  obtain ⟨D, a, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨v, d, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨o, _, _, t, l, G⟩ := after_inv d
  exact ⟨D, _, ⟨a, rfl, o⟩, _, _, _, t, parse_like l, G⟩
theorem alwaysO : Always (theN.other laxO).1 := fun c x _ _ bs _ e => by
  obtain ⟨D, ck, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨v, y, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨⟨-, n⟩, _, _, t, l, -⟩ := after_inv y
  obtain ⟨⟨-, z⟩, ⟨-, a, d⟩, -⟩ := roomy_ok ck
  simp only [Raws.sane, Bool.and_eq_true, decide_eq_true_eq] at z
  refine ⟨n.imp_right (.imp (List.length_map _).trans_le (List.length_map _).trans_le), (ledgerV_always t).imp fun ch u => ⟨parse_like l _ u.1, ⟨a, u.2.1, ?_⟩, u.2.2⟩⟩
  obtain ⟨p, p1, m1, m2, m3, m4⟩ := money _ _ _ _ _ _ a z.1.1.1 d t ch u.1
  refine ⟨p, p1, (Option.ne_none_iff_exists'.1 m1).elim fun _ o => (fold_like Like.announce l _ _ o).trans_ne nofun, l.length_eq ▸ m2, m3, fun s w k => ?_, m4⟩
  obtain ⟨bs, rfl⟩ := List.getLast?_eq_some_iff.1 k
  have i := (own _ y (parse_like l _ u.1)).1
  obtain ⟨_, -, h⟩ := snoc_inv y
  obtain ⟨_, _, ⟨-, j⟩, -, h, -⟩ := either_inv h
  exact h (by rw [← step_len j, i.1, ← i.2, s])
theorem other : Other theN laxO := other_of otherIn alwaysO fun c A f r g bs => ⟨fun h => by
    obtain ⟨_, h⟩ := Option.ne_none_iff_exists'.1 h
    obtain ⟨_, _, ck, h, -⟩ := run_in h
    obtain ⟨_, h, -⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨v, i, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, l, -⟩ := (roomy_ok ck).2.2 _ (.head _)
    exact laxO_iff.2 ⟨Option.ne_none_iff_exists'.2 ⟨_, ck⟩, (fold_sub (Option.ite_none_right_eq_some.1 l).1.1 ⟨⟨rfl, rfl⟩, le_rfl, le_rfl, le_rfl⟩ (opt_ok.1 h)).imp
      fun _ e => Option.bind_eq_some_iff.2 ⟨v, i, opt_ok.2 e⟩⟩, fun h => by
  obtain ⟨ck, _, y⟩ := laxO_iff.1 h
  refine ⟨fun us u => ?_, fun ch p => ?_⟩
  · obtain ⟨v, i, e⟩ := Option.bind_eq_some_iff.1 y
    have n : v.s.len = 0 := after_len (bs := []) ((after_nil ..).trans i)
    exact (strip (n ▸ u) (opt_ok.1 e)).imp fun _ => .imp_right fun e => laxO_iff.2 ⟨ck, _, Option.bind_eq_some_iff.2 ⟨v, i, opt_ok.2 e⟩⟩
  obtain ⟨-, -, l, el, f1, f2⟩ := own _ y p
  refine ⟨ClearSideFacts.even f2, fun N ft t0 gr => by_contra fun n => ?_⟩
  obtain ⟨-, _, _, t, lk, -⟩ := after_inv y
  obtain ⟨ok, _, q, -, J, -⟩ := ExecLedger.all_ok t
  cases p.symm.trans (parse_like lk _ q)
  obtain ⟨a, am, -, -, -, -, -, -, -, -, _, d, -⟩ := ClearSideFacts.rob (no_of n) ok ft (fresh (no_of n) _ J.purse.1.choose_spec.1 J.mv.2
    fun z m s v => .inr (.chain (.inl (.move m v)))).1 el f1 (fun _ => .inl) gr
  exact Nat.not_lt_zero _ (t0 a am ▸ d)⟩
end ByteValidator
#print axioms ByteValidator.other
