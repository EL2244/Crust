import Vrf.Hash.OneInput.Proof.Real
import Vrf.Hash.OneInput.Proof.Rows
/-! An attacker seldom meets a search that gives up. The second game replaces each row of digests that fails. -/
noncomputable section
namespace Vrf.Hash.OneInput
open Classical Common Common.Ahead Vrf.Core Vrf.View Function
open scoped ENNReal
variable {Msg X α : Type} {s : Shape Msg} (e : s.Pt ↪ X) {n : ℕ}

abbrev Row (s : Shape Msg) := Key × Ix × Str s.n × Msg
def rowPt (a : Row s) (t : Fin s.tries) : X := e (.digest a.1 a.2.1 a.2.2.1 a.2.2.2 (ix t))
theorem rowPt_inj (ok : s.Ok) : Injective fun u : Row s × Fin s.tries => rowPt e u.1 u.2 := fun ⟨⟨_, _, _, _⟩, _⟩ ⟨⟨_, _, _, _⟩, _⟩ h => by
  have := e.injective h
  simp only [Point.digest.injEq] at this
  obtain ⟨rfl, rfl, rfl, rfl, k⟩ := this
  rw [ok.counter k]
abbrev Spare (s : Shape Msg) := {r : Fin s.tries → Node // ¬ Fails s r ∨ ∀ r', Fails s r'}
instance : Nonempty (Spare s) := by
  by_cases h : ∀ r, Fails s r
  · exact ⟨⟨fun _ => 0, .inr h⟩⟩
  · obtain ⟨r, h⟩ := not_forall.1 h; exact ⟨⟨r, .inl h⟩⟩
abbrev Wide (s : Shape Msg) (X : Type) (n : ℕ) := Real X n × (Row s → Spare s)
variable (ω : Wide s X n)
def rowOf (a : Row s) (t : Fin s.tries) : Node := ω.1.1 (rowPt e a t)
def shown (a : Row s) : Spare s := if h : Fails s (rowOf e ω a) then ω.2 a else ⟨rowOf e ω a, .inl h⟩
/-- The table of the second game. -/
def mended : X → Node := extend (fun u : Row s × Fin s.tries => rowPt e u.1 u.2) (fun u => (shown e ω u.1).1 u.2) ω.1.1
def putRow (a : Row s) (w : Fin s.tries → Node) : Wide s X n :=
  if h : Fails s w then ((extend (rowPt e a) w ω.1.1, ω.1.2), update ω.2 a (shown e ω a))
  else ((extend (rowPt e a) (shown e ω a).1 ω.1.1, ω.1.2), update ω.2 a ⟨w, .inl h⟩)
section
variable {e ω} (ok : s.Ok) {a b : Row s}
include ok
theorem rowPt_one (a : Row s) : Injective (rowPt e a) := fun _ _ h => (Prod.ext_iff.1 (rowPt_inj e ok (a₁ := (a, _)) (a₂ := (a, _)) h)).2
theorem extend_row (w) (H : X → Node) (t) : extend (rowPt e a) w H (rowPt e b t) = if b = a then w t else H (rowPt e b t) := by
  split
  · subst b; exact (rowPt_one ok a).extend_apply ..
  · exact extend_apply' _ _ _ fun ⟨t', h⟩ => ‹¬ _› (Prod.ext_iff.1 (rowPt_inj e ok (a₁ := (a, _)) (a₂ := (b, _)) h)).1.symm
theorem spare_ok {w} (h : ¬ Fails s w) (r : Spare s) : ¬ Fails s r.1 := r.2.resolve_right fun k => h (k w)
theorem rowOf_put (w) : rowOf e (putRow e ω a w) b = if b = a then (if Fails s w then w else (shown e ω a).1) else rowOf e ω b := by
  funext t; unfold putRow; split <;> split <;> simp only [rowOf, extend_row ok, *, if_true, if_false]
theorem spare_put (w) (h : b ≠ a) : (putRow e ω a w).2 b = ω.2 b := by unfold putRow; split <;> exact update_of_ne h ..
theorem shown_put (w) : shown e (putRow e ω a w) b = shown e ω b := by
  by_cases h : b = a
  · subst h
    by_cases k : Fails s w
    · rw [shown, dif_pos (by simpa only [rowOf_put ok, if_true, k])]; simp [putRow, k]
    · rw [shown, dif_neg (by simpa only [rowOf_put ok, if_true, k, if_false] using spare_ok ok k _)]
      exact Subtype.ext (by simp only [rowOf_put ok, if_true, k, if_false])
  · simp only [shown, rowOf_put ok, h, if_false, spare_put ok w h]
theorem table_put (w) {x} (h : ∀ t, rowPt e a t ≠ x) : (putRow e ω a w).1.1 x = ω.1.1 x := by
  unfold putRow; split <;> exact extend_apply' _ _ _ fun ⟨t, k⟩ => h t k
theorem mended_put (w) : mended e (putRow e ω a w) = mended e ω := funext fun x => by
  by_cases h : ∃ u : Row s × Fin s.tries, rowPt e u.1 u.2 = x
  · obtain ⟨u, rfl⟩ := h
    rw [mended, mended, (rowPt_inj e ok).extend_apply, (rowPt_inj e ok).extend_apply, shown_put ok]
  · rw [mended, mended, extend_apply' _ _ _ h, extend_apply' _ _ _ h, table_put ok w fun t k => h ⟨(a, t), k⟩]
/-- The row of a that the second game does not show. -/
def rowLens (a : Row s) : Lens (Wide s X n) (Fin s.tries → Node) where
  get ω := if Fails s (rowOf e ω a) then rowOf e ω a else (ω.2 a).1
  put ω := putRow e ω a
  get_put ω w := by
    by_cases k : Fails s w
    · simp only [rowOf_put ok, if_true, k]
    · simp only [rowOf_put ok, if_true, k, if_false, spare_ok ok k]; simp [putRow, k]
  back ω w := by
    have tab (v) (hv : v = rowOf e ω a) : extend (rowPt e a) v (putRow e ω a w).1.1 = ω.1.1 := funext fun x => by
      by_cases h : ∃ t, rowPt e a t = x
      · obtain ⟨t, rfl⟩ := h; rw [hv]; exact (rowPt_one ok a).extend_apply ..
      · rw [extend_apply' _ _ _ h, table_put ok w fun t k => h ⟨t, k⟩]
    have sp (v) (hv : v = ω.2 a) : update (putRow e ω a w).2 a v = ω.2 := funext fun b => by
      by_cases h : b = a
      · subst h; rw [hv, update_self]
      · rw [update_of_ne h, spare_put ok w h]
    have sd : (putRow e ω a w).1.2 = ω.1.2 := by unfold putRow; split <;> rfl
    by_cases k : Fails s (rowOf e ω a)
    · rw [if_pos k, putRow, dif_pos k, tab _ rfl, sp _ (by rw [shown_put ok, shown, dif_pos k]), sd]
    · rw [if_neg k, putRow, dif_neg (spare_ok ok k _), tab _ (by rw [shown_put ok, shown, dif_neg k]), sp _ rfl, sd]
theorem mended_row (t) : mended e ω (rowPt e a t) = (shown e ω a).1 t := (rowPt_inj e ok).extend_apply _ _ (a, t)
theorem mended_ne {x} (h : ω.1.1 x ≠ mended e ω x) : ∃ a t, rowPt e a t = x ∧ Fails s (rowOf e ω a) := by
  by_cases k : ∃ u : Row s × Fin s.tries, rowPt e u.1 u.2 = x
  · obtain ⟨u, rfl⟩ := k
    exact ⟨u.1, u.2, rfl, by_contra fun f => h (by rw [mended_row ok, shown, dif_neg f]; rfl)⟩
  · exact absurd (extend_apply' _ _ _ k).symm h
theorem mended_off : Off (ω.1.1 ∘ e) (mended e ω ∘ e) := fun p hp => by_contra fun h =>
  let ⟨_, _, k, _⟩ := mended_ne ok h; hp _ _ _ _ _ (e.injective k).symm
end
variable [Fintype X] [Fintype Msg]
instance : Fintype (Row s → Spare s) := .ofFinite _
theorem rare_row (ok : s.Ok) (ω₀ : Wide s X n) (a : Row s) :
    Seldom (fun ω => (mended e ω, ω.1.2) = (mended e ω₀, ω₀.1.2)) (fun ω => Fails s (rowOf e ω a)) (.ofReal ((1 - share s) ^ s.tries)) :=
  (rowLens ok a).rare_of (fun ω w h => Eq.trans (Prod.ext (mended_put ok w) (by show (putRow e ω a w).1.2 = _; unfold putRow; split <;> rfl)) h)
    (fun _ w => Fails s w) (fun ω w _ h => by_contra fun k => spare_ok ok k (shown e ω a) (by
      have : Fails s (rowOf e (putRow e ω a w) a) := h
      simpa only [rowOf_put ok, if_true, k, if_false] using this)) fun _ _ => (mean_fails s).le

variable (χ : PMF (Fin n → Half)) (corrupt : Bool) (salt : Fin n → Half)
local notation "S" => system s e χ corrupt
omit [Fintype X] [Fintype Msg] in
/-- The input that a request names. -/
def named : (S).Ask → Option (S).Entry | .output a => some a | .act (.prove u x _) => some (u, x) | _ => none
omit [Fintype X] [Fintype Msg] in
def asked (l : (S).Log) : List (S).Entry := l.filterMap fun c => named e χ corrupt c.1
omit [Fintype X] [Fintype Msg] in
/-- The search for this input gives up. -/
def Lost (ω : Real X n) (a : Fin n × s.Slot × Msg) : Prop :=
  pickI s (ω.1 ∘ e) (realPub e salt ω a.1) a.2.1 (randI s (ω.1 ∘ e) (ω.2 a.1) a.2.1) a.2.2 = none
omit [Fintype X] [Fintype Msg] in
theorem ans_mended (ok : s.Ok) (ω : Wide s X n) (c : (S).Ask) (h : ∀ a ∈ named e χ corrupt c, ¬ Lost e salt ω.1 a) (hg : ∀ m, s.given m = none) :
    ansI e χ corrupt salt (mended e ω ∘ e) ω.1.2 c = ansI e χ corrupt salt (ω.1.1 ∘ e) ω.1.2 c := by
  have off := mended_off (e := e) (ω := ω) ok
  have pick (a : Fin n × s.Slot × Msg) (h : ¬ Lost e salt ω.1 a) : let r := randI s (ω.1.1 ∘ e) (ω.1.2 a.1) a.2.1
      pickI s (ω.1.1 ∘ e) (realPub e salt ω.1 a.1) a.2.1 r a.2.2 = pickI s (mended e ω ∘ e) (realPub e salt ω.1 a.1) a.2.1 r a.2.2 := by
    intro r
    refine congrArg (chooseI s · a.2.2) (funext fun t => Eq.symm ?_)
    refine (mended_row (a := (realPub e salt ω.1 a.1, ix a.2.1, r, a.2.2)) ok t).trans ?_
    have : ¬ Fails s (rowOf e ω (realPub e salt ω.1 a.1, ix a.2.1, r, a.2.2)) := fun f => h ((choose_none s).2 ⟨f, hg _⟩)
    rw [shown, dif_neg this]; rfl
  rcases c with a | (⟨u, x, _⟩ | u) | p
  · exact ((off.eval (pick a (h a rfl))).trans (congrArg (evalI s _ _ · _ _) (off.key ..))).symm
  · exact congrArg (·, ()) ((off.prove (pick (u, x) (h _ rfl))).trans (congrArg (proveI s _ _ · _ _) (off.key ..))).symm
  · rfl
  · rfl
theorem lost_bound (ok : s.Ok) {q d c N k : ℕ} {A : (S).Player α} (hA : Plays Sum.isLeft q d c A) (hN : Sends Sum.isLeft A N)
    (last : α → List (S).Entry) (hk : ∀ a, (last a).length ≤ k) :
    realChance e χ corrupt salt A (fun a l ω => ∃ b ∈ last a ++ asked e χ corrupt l, Lost e salt ω b) ≤
      .ofReal (work q d (c + (N + k : ℕ)) * miss s) := by
  by_cases hg : ∀ m, s.given m ≠ none
  · refine (mean_le _ fun ω _ => val_most _ (c := 0) (fun _ _ => (ind_neg ?_).le) _ _).trans zero_le
    rintro ⟨b, -, h⟩; exact hg _ ((choose_none s).1 h).2
  have hg' : ∀ m, s.given m = none := by
    rcases ok.kind with k | k
    · exact k.2.2
    · exact absurd (fun m h => by obtain ⟨d, a, -⟩ := k.2.2 m; simp [h] at a) hg
  set p := (1 - share s) ^ s.tries with hp
  have p0 : 0 ≤ p := pow_nonneg (sub_nonneg.2 (share_le s)) _
  let E (a : α) (l : (S).Log) (ω : Wide s X n) := ∃ b ∈ last a ++ asked e χ corrupt l, Lost e salt ω.1 b
  let h (b : Bool) (ω : Wide s X n) :=
    host e χ corrupt (fun _ => if b then ω.1.1 else mended e ω) (ansI e χ corrupt salt (mended e ω ∘ e) ω.1.2)
  let pub (ω : Wide s X n) := pubI salt (mended e ω ∘ e) ω.1.2
  let view (_ : (S).Log) (ω : Wide s X n) := (mended e ω, ω.1.2)
  have V : Views (h false) view fun _ _ => True := ⟨fun _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun ω ω' x l _ k =>
    ⟨by simp only [h, show mended e ω' = mended e ω from (Prod.ext_iff.1 k).1, show ω'.1.2 = ω.1.2 from (Prod.ext_iff.1 k).2, Bool.false_eq_true, if_false], k⟩⟩
  have hpub (l ω ω') (k : view l ω' = view l ω) : pub ω' = pub ω := by
    simp only [pub, show mended e ω' = mended e ω from (Prod.ext_iff.1 k).1, show ω'.1.2 = ω.1.2 from (Prod.ext_iff.1 k).2]
  have close := hide hA h pub [] (fun ω _ x => ∃ y, x = .inl y ∧ ω.1.1 y ≠ mended e ω y)
    (fun b ω x l k => by cases x <;> first | rfl | cases k)
    (fun ω x l k => by
      cases x with
      | inl y => exact congrArg (·, l) (by_contra fun f => k ⟨rfl, y, rfl, f⟩)
      | inr c => rfl) V (fun _ => trivial) hpub p0 (fun l ω₀ x _ _ =>
      (Seldom.one (E := fun (a : Row s) ω => (∃ t, x = .inl (rowPt e a t)) ∧ Fails s (rowOf e ω a))
        (fun a => (rare_row e ok ω₀ a).mono (fun _ _ => And.right) le_rfl) fun a b _ _ _ _ ⟨⟨_, u⟩, _⟩ ⟨⟨_, v⟩, _⟩ =>
          (Prod.ext_iff.1 (rowPt_inj e ok (a₁ := (a, _)) (a₂ := (b, _)) (Sum.inl.inj (u.symm.trans v)))).1).mono
        (fun ω _ ⟨y, u, v⟩ => let ⟨a, t, i, j⟩ := mended_ne ok v; ⟨a, ⟨t, u.trans (congrArg _ i.symm)⟩, j⟩) le_rfl) E
  have one : realChance e χ corrupt salt A (fun a l ω => ∃ b ∈ last a ++ asked e χ corrupt l, Lost e salt ω b) ≤
      View.chance (h true) pub [] A E := by
    rw [View.chance, mean_unif_prod]
    refine mean_mono _ fun ω _ => le_mean _ fun B _ => ?_
    let Bad (l : (S).Log) := ∃ b ∈ asked e χ corrupt l, Lost e salt ω b
    have e' : pub (ω, B) = realPub e salt ω := funext fun u => ((mended_off (ω := (ω, B)) ok).key ..).symm
    refine ((val_until (g := h true (ω, B)) (y := fun a l => ind (E a l (ω, B) ∧ ¬ Bad l)) (· = ·) Bad ?_
      (fun _ _ => ind_le_one _) (fun _ _ => ind_le_one _) ?_ _ [] [] rfl).2 ?_).trans (le_of_eq ?_)
    · rintro (x | c) l ⟨b, u, v⟩
      · exact ⟨b, u, v⟩
      · exact ⟨b, (List.Sublist.filterMap _ (List.sublist_cons_self ..)).subset u, v⟩
    · rintro (x | c) l _ rfl
      · exact .inr ⟨rfl, rfl⟩
      · by_cases f : ∀ a ∈ named e χ corrupt c, ¬ Lost e salt ω a
        · have := ans_mended e χ corrupt salt ok (ω, B) c f hg'
          exact .inr ⟨this, by simp only [h, realHost, host, this]⟩
        · push Not at f; obtain ⟨a, u, v⟩ := f
          exact .inl ⟨a, List.mem_filterMap.2 ⟨_, List.mem_cons_self, u⟩, v⟩
    · rintro a l _ rfl; by_cases b : Bad l <;> simp only [b, E, ind_true, not_true, not_false_eq_true, and_true, ind_false, add_zero, le_refl]
      exact (ind_le_one _).trans le_add_self
    · rw [e']; congr 1; funext a l
      by_cases b : Bad l
      · obtain ⟨x, u, v⟩ := id b
        rw [ind_neg fun k => k.2 b, ind_pos b, zero_add, ind_pos ⟨x, List.mem_append_right _ u, v⟩]
      · simp only [b, not_false_eq_true, and_true, ind_false, add_zero]
  have two : View.chance (h false) pub [] A E ≤ .ofReal ((N + k : ℕ) * p) := by
    refine le_of_eq_of_le (mean_congr _ fun ω _ => (val_count _ List.length (o := (!Sum.isLeft ·)) (N := N) ?_ (hN _) [] (by simp)).trans ?_)
      (V.run (E := fun a l ω => l.length ≤ N ∧ E a l ω) pub [] (fun _ => trivial) (hpub []) (fun a l ω₀ _ => ?_) A)
    · rintro (x | c) l <;> simp [h, host]
    · simp only [ind_and]
    · by_cases hl : l.length ≤ N
      · refine (Seldom.union (last a ++ asked e χ corrupt l).toFinset fun b _ => rare_row e ok ω₀
          (pub ω₀ b.1, ix b.2.1, randI s (mended e ω₀ ∘ e) (ω₀.1.2 b.1) b.2.1, b.2.2)).mono (fun ω v ⟨_, b, u, f⟩ => ?_) ?_
        · refine ⟨b, List.mem_toFinset.2 u, ?_⟩
          have off := mended_off (e := e) (ω := ω) ok
          rw [← hpub l _ _ v, ← show mended e ω = mended e ω₀ from (Prod.ext_iff.1 v).1, ← show ω.1.2 = ω₀.1.2 from (Prod.ext_iff.1 v).2, ← off.rand,
            show pub ω b.1 = realPub e salt ω.1 b.1 from (off.key ..).symm]
          exact ((choose_none s).1 f).1
        · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
          gcongr
          refine (List.toFinset_card_le _).trans ?_
          have := hk a; have := List.length_filterMap_le (fun c => named e χ corrupt c.1) l
          simp only [List.length_append, asked]; omega
      · exact .never fun _ _ k => hl k.1
  refine one.trans ((ENNReal.le_ofReal_iff_toReal_le (chance_ne_top _ _ _ _ _) (by exact mul_nonneg (sq_nonneg _) (miss_nonneg s))).2 ?_)
  have two' := ENNReal.toReal_le_of_le_ofReal (by positivity) two
  rw [miss, if_neg hg, ← hp, Core.work, ← Real.sq_sqrt p0, ← mul_pow, ← Real.sq_sqrt (ENNReal.toReal_nonneg (a := View.chance (h true) pub [] A E))]
  refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (close.2.1.trans ?_) 2
  rw [add_mul (√_), mul_assoc 2 (√_), ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity), mul_comm (q : ℝ)]
  gcongr; linarith
end Vrf.Hash.OneInput
