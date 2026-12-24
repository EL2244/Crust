import Plants.SeparateLosses
import Plants.KeyedInterpreter
/-! The signature binds its message; End is blind to header and clear part. -/
open Classical
set_option linter.deprecated false
namespace ReadStatement.Planted
attribute [local irreducible] real keyOf setId
theorem sig_binds {T : Set Call} {c k m g} (h : On real T (verify c · k m g)) : ∃ u ∈ T, u.q = m := by
  let o : W := ⟨~~~0, ~~~0, ~~~0, ~~~0⟩
  have := h (fun u => if u ∈ T then real u else (o, o)) fun _ m => if_pos m
  generalize e : (fun u => if u ∈ T then real u else (o, o)) = f at this
  have a : ∀ (a b d : Bool) (u : Call), (a && decide (val ((f u).1.bytes.drop 8 ++ (f u).2.bytes.take 8) / 2 ^ 208 % 2 ^ 11 = 0) && b && d) = true → u ∈ T := fun a b d u h =>
    by_contra fun n => by
      rw [show f u = (o, o) from e ▸ if_neg n] at h
      exact absurd (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).1).1).2 (by decide +kernel)
  exact ⟨_, a _ _ _ _ this, rfl⟩
theorem ext_run {V : Validator} {r fl ad} : ∀ {L}, Ext {V with run := r} fl ad L → Ext V fl ad L
  | [], h => h
  | _ :: _, h => ⟨h.1, h.2.1, ext_run h.2.2⟩
/-- A validator that first rewrites header and clear part of each block (who is paid in the clear, who funds) keeps End. -/
theorem blind {V : Validator} (e : End V) (g : List Str → List Str) (k : ∀ b, (g b).drop 2 = b.drop 2) : End {V with run := fun c fl ad bs => V.run c fl ad (bs.map g)} :=
  fun c fl ad bs r m => by
    obtain ⟨t, ch, p, e⟩ := e c fl ad _ r m
    have a : ∀ b, (g b).getD 2 [] = b.getD 2 [] := fun b => by simpa using congrArg (·.getD 0 []) (k b)
    have d : ∀ b, (g b).drop 3 = b.drop 3 := fun b => by simpa using congrArg (·.drop 1) (k b)
    refine ⟨t, ch, ?_, fun L N n x o => e L N n (ext_run x) ?_⟩
    · rw [parse, List.foldlM_map] at p
      simp only [Chain.add, a] at p; exact p
    · simp only [List.flatMap_map, d]; exact o
/-- A deliberate fault: any V, plus one item s (refused by V, false as a fold of kind i) that is accepted on the real answer at u. The graft accepts all that V
accepts, with the same report, and also every chain that parses with one empty proof. So runs on honest chains cannot detect it. -/
def graft (V : Validator) (u : Call) (s : Item) (i : Fin 512) : Validator := {V with
  acc := fun f κ fl y => if y = s then if lo (f u).1 = lo (real u).1 then some ⟨i, [], []⟩ else none else V.acc f κ fl y
  run := fun c fl ad bs => (V.run c fl ad bs).or (if bs.flatMap (·.drop 3) = [[]] ∧ ¬ V.sat fl ⟨s, i, []⟩ then take s [u] c fl ad bs else none)}
theorem graft_meets {V u s i} (d : MainClaim V) (n : ∀ f κ fl, V.acc f κ fl s = none) (l : s.length ≤ 16) (t : ∀ (P : Two) (Q : ℕ), (Nat.card {x : Ω // ∃ o ∈ (P.log x.1 Q).2,
    let C := (P.log x.1 Q).1 ∪ ((o.2 x.2).log x.1 Q).1; ¬ (C.InjOn (cmp (x.1 ·) · |>.1) ∧ Sure V (cmp (x.1 ·)) C x.2 o.1)} : ℝ) ≤ (Q / 2 ^ 121 + Q ^ 2 / 2 ^ 240) * Nat.card Ω) :
    MainClaim (graft V u s i) ∧ ∀ c fl ad bs, ∀ r ∈ V.run c fl ad bs, r ∈ (graft V u s i).run c fl ad bs := by
  have r : ∀ {c fl ad bs r}, r ∈ (graft V u s i).run c fl ad bs → r ∈ V.run c fl ad bs ∨ (bs.flatMap (·.drop 3) = [[]] ∧ ¬ V.sat fl ⟨s, i, []⟩) ∧ r ∈ take s [u] c fl ad bs := fun h =>
    (Option.or_eq_some_iff.1 h).imp_right fun h => by have h := h.2; split at h; exacts [⟨by assumption, h⟩, nomatch h]
  have rd : ∀ f C z l j v, Reads V f C z l j v → Reads (graft V u s i) f C z l j v := fun f C z l => by
    induction l with
    | nil => exact fun _ _ h => h
    | cons _ _ ih => exact fun _ _ ⟨w, h, a, b⟩ => ⟨w, h, ih _ _ a, b⟩
  have su : ∀ f C κ fl, Sure V f C κ fl → Sure (graft V u s i) f C κ fl ∨ u ∈ C ∧ lo (f u).1 = lo (real u).1 := fun f C κ fl h => or_iff_not_imp_right.2 fun x y z a => by
    by_cases e : y = s
    · have k : ∀ g, (graft V u s i).acc g κ fl y = some z → lo (g u).1 = lo (real u).1 := fun g h => by
        simp only [graft, if_pos e] at h; split at h; exacts [by assumption, nomatch h]
      exact (x ⟨on_mem a.1 fun g g' p q => (k g p).trans (k g' q).symm, k f (a.1 f fun _ _ => rfl)⟩).elim
    · exact (h y z ⟨fun g q => (if_neg e).symm.trans (a.1 g q), a.2⟩).imp fun v => .imp_left (rd _ _ _ _ _ _)
  have ow : ∀ {C fl l L}, Owed (graft V u s i) C fl l L → Owed V C fl l L := fun o y m z a =>
    o y m z ⟨fun g q => (if_neg fun e : y = s => by have := a.1 g q; simp [e, n] at this).trans (a.1 g q), a.2⟩
  have ex : ∀ {fl ad L}, Ext (graft V u s i) fl ad L → Ext V fl ad L := fun {_ _ L} => by
    induction L with
    | nil => exact id
    | cons _ _ ih => exact fun h => ⟨h.1, ow h.2.1, ih h.2.2⟩
  obtain ⟨-, b, w, f, -, e⟩ := d
  refine ⟨⟨fin, ⟨fun c fl ad bs x m => (r m).elim (b.1 _ _ _ _ _) fun m => shortLists (V := {V with run := take s [u]}) rfl l (by simp) c fl ad bs x m.2, b.2⟩, w, f, fun P Q => ?s,
    fun c fl ad bs x m => ?e⟩, fun c fl ad bs x m => Option.or_eq_some_iff.2 (.inl m)⟩
  case e =>
    rcases r m with m | ⟨⟨p, q⟩, m⟩
    · exact (e _ _ _ _ _ m).imp_right (.imp fun ch => .imp_right fun e L N n x o => e L N n (ex x) (ow o))
    · obtain ⟨rfl, ⟨t, ch, m⟩, -⟩ := take_inv m
      refine ⟨t, ch, m, fun L _ _ _ o => (q ?_).elim⟩
      rw [p] at o
      exact o s (by simp [limbs]) ⟨i, [], []⟩ ⟨fun g e => (if_pos rfl).trans (if_pos (by rw [e (.head _)])), nofun⟩
  rcases Q with _ | Q
  · exact (card_mono fun E ⟨o, m, n⟩ => ⟨o, m, fun a => n ⟨a.1, (su _ _ _ _ a.2).resolve_right fun x => by simpa [log0] using x.1⟩⟩).trans ((t P 0).trans (by simp))
  refine (card_or fun E ⟨o, m, n⟩ => or_iff_not_imp_right.2 fun a => ⟨o, m, fun b => n ⟨b.1, (su _ _ _ _ b.2).resolve_right fun x => a x.2⟩⟩).trans
    ((add_le_add (t P (Q + 1)) (rare u (lo (real u).1))).trans ?_)
  rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ pos.le
  have : (1 : ℝ) ≤ (Q + 1 : ℕ) := by simp
  linarith
#print axioms graft_meets
#print axioms sig_binds
#print axioms blind
end ReadStatement.Planted
