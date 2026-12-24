import Ledger.DisciplineGivesKeyed
import Ledger.FlaggedGame
/-! Calls match names; Keyed -/
namespace PrunedLedger
open Hide KeyedHops Classical
variable {Z : Nat} {X X' : List T} {K : Nm Z} {S : List (Nm Z)} {H : Hash Nat} {b : Bool} {V W U U' : List T}
  {C : List (T × T)} {ρ : Nm Z → Nat}
def FmK (Z : Nat) (X U : List T) (κ : KT Tag (Nm Z)) : Prop := ∃ y x, x ∈ U ∧ Sub y x ∧ κ = ann Z X y
theorem FmK.top {x} (m : x ∈ U) : FmK Z X U (ann Z X x) := ⟨x, x, m, .refl _, rfl⟩
theorem lg_ext (c : Cov X U) (p : X <+: X') (s : U ⊆ U') {l} (g : Lg H keyPos S K ρ (FmK Z X U) l) :
    Lg H keyPos S K ρ (FmK Z X' U') l := fun e m =>
  let ⟨κ, ⟨y, x, a, d, r⟩, h⟩ := g e m
  ⟨κ, ⟨y, x, s a, d, r.trans (ann_ext p y (List.Subset.trans d.subs (c x a))).symm⟩, h⟩
def Ne' (H : Hash Nat) (S : List (Nm Z)) (K : Nm Z) (ρ : Nm Z → Nat) (X W : List T) (C : List (T × T)) : Prop := ∀ p ∈ C,
  p.1 ∈ W ∧ p.2 ∈ W ∧ ((ann Z X p.1).name ≠ some K → (ann Z X p.2).name ≠ some K →
    (ann Z X p.1).ev H keyPos (K :: S) ρ ≠ (ann Z X p.2).ev H keyPos (K :: S) ρ)
theorem Ne'.ext {W'} (c : Cov X (V ++ W)) (p : X <+: X') (s : W ⊆ W') (h : Ne' H S K ρ X W C) : Ne' H S K ρ X' W' C :=
  fun q m => let ⟨a, b, d⟩ := h q m
  ⟨s a, s b, by rwa [ann_ext p _ (c _ (List.mem_append_right _ a)), ann_ext p _ (c _ (List.mem_append_right _ b))]⟩
theorem inp_some {y i} (h : (ann Z X y).inp H keyPos S K ρ = some i) : ∃ t a k, y = .h t a ∧ keyOf y = some k ∧
    (ann Z X k).name = some K ∧ i = (t, (a.eraseIdx (keyPos t)).map fun x => (ann Z X x).ev H keyPos (K :: S) ρ) := by
  cases y with
  | h t a =>
    cases e : keyOf (.h t a) with
    | none => rw [ann_plain e] at h; cases h
    | some k =>
      rw [ann_key e] at h; simp only [KT.inp, Option.ite_none_right_eq_some, Option.some.injEq] at h
      exact ⟨t, a, k, rfl, rfl, h.1, by rw [← h.2]; exact congrArg _ ((evs_map (B := tbl Z) _ _).trans (by simp [tbl]))⟩
  | _ => cases h
theorem fam (tn : K :: S <:+ keyList Z) (g : Good V W C) (f : Fits Z X) (c : Cov X (V ++ W)) {W'}
    (n : Ne' H S K ρ X W' C) : Fam H keyPos S K ρ (vacant K.1) (FmK Z X (V ++ W)) := by
  obtain ⟨nK, p, p', -⟩ := turn tn
  have mem : ∀ {y x d}, x ∈ V ++ W → Sub y x → (ann Z X y).name = some d → y ∈ X :=
    fun m s e => c _ m (s.subs (self_mem (ann_name e).2))
  refine ⟨nK, ?_, ?_, ?_, ?_⟩
  · rintro t a ⟨y, x, m, s, e⟩ κ h
    cases y with
    | h t' a' =>
      cases k : keyOf (.h t' a') with
      | none => rw [ann_plain k] at e; cases e; obtain ⟨z, h', rfl⟩ := List.mem_map.1 h; exact ⟨z, x, m, (Sub.one h').trans s, rfl⟩
      | some _ => rw [ann_key k] at e; cases e
    | _ => cases e
  · rintro d t key a ⟨y, x, m, s, e⟩
    cases y with
    | h t' a' =>
      cases k : keyOf (.h t' a') with
      | none => rw [ann_plain k] at e; cases e
      | some _ =>
        rw [ann_key k] at e; cases e
        refine ⟨⟨_, x, m, (Sub.one (key_mem k)).trans s, rfl⟩, fun κ h => ?_⟩
        obtain ⟨z, h', rfl⟩ := List.mem_map.1 h
        exact ⟨z, x, m, (Sub.one (List.mem_of_mem_eraseIdx h')).trans s, rfl⟩
    | _ => cases e
  · rintro _ _ d ⟨y, x, m, s, rfl⟩ ⟨y', x', m', s', rfl⟩ e e'
    rw [nm_inj f (mem m s e) (mem m' s' e') ((ann_name e).1.symm.trans (ann_name e').1)]
  · rintro _ _ i ⟨y, x, m, s, rfl⟩ ⟨y', x', m', s', rfl⟩ e
    obtain ⟨t, a, k, rfl, ky, nk, rfl⟩ := inp_some e
    have kd : kindT k = K.1 := by rw [(ann_name nk).1, nm_kind]
    refine ⟨fun r => (g.order x t a m s).2 k ky ?_, fun e' => ?_⟩
    · simp only [vacant, Prod.mk.injEq, List.map_eq_nil_iff, kd] at r ⊢; exact r
    obtain ⟨t', a', k', rfl, ky', nk', r⟩ := inp_some e'
    obtain ⟨rfl, r⟩ := Prod.mk.inj r
    obtain rfl : k = k' := nm_inj f (mem m ((Sub.one (key_mem ky)).trans s) nk)
      (mem m' ((Sub.one (key_mem ky')).trans s') nk') ((ann_name nk).1.symm.trans (ann_name nk').1)
    rcases g.apart x x' t a a' k m m' s s' ky ky' (by omega) (by omega) with rfl | l | ⟨i, u, u', h, h', d⟩
    · rfl
    · have := congrArg List.length r
      simp only [keyOf, Option.ite_none_right_eq_some] at ky ky'
      have a1 := (List.getElem?_eq_some_iff.1 ky.2).1; have a2 := (List.getElem?_eq_some_iff.1 ky'.2).1
      simp only [List.length_map, List.length_eraseIdx, a1, a2, if_true] at this; omega
    · have r := congrArg (·[i]?) r
      simp only [List.getElem?_map, h, h', Option.map_some, Option.some.injEq] at r
      have nn : ∀ {u}, kindT u ≠ kindT k → (ann Z X u).name ≠ some K := fun h e =>
        h (by rw [kd, (ann_name e).1, nm_kind])
      rcases d with ⟨_, _, rfl, rfl, d⟩ | ⟨d, d', q | q⟩
      exacts [absurd r d, absurd r ((n _ q).2.2 (nn d) (nn d')), absurd r.symm ((n _ q).2.2 (nn d') (nn d))]
theorem ok_ok (tn : K :: S <:+ keyList Z) (g : T1) : ∀ X V W C Q Zd n l, g.Disc V W C → Cov X (V ++ W) →
    Ne' H S K ρ X W C → Lg H keyPos S K ρ (FmK Z X (V ++ W)) l → (g.named Z X).Count K Q Zd n →
    (((g.named Z X).pg b).q H keyPos S K).OkAt (vacant K.1) ρ Q l := by
  induction g with
  | val x s k ih =>
    rintro X V W C Q Zd n l ⟨-, -, g, d⟩ c ne lg ct
    simp only [T1.named] at ct ⊢; split; swap; trivial
    rename_i f; rw [if_pos f] at ct
    have ne' := ne.ext c (meet_pre (subs x)) (List.Subset.refl _)
    refine (fam tn g f c.val ne').q _ _ _ (.top (.head _)) (lg_ext c (meet_pre _) (by simp) lg) fun l lg => ?_
    simp only []; split
    exacts [trivial, ih _ _ _ _ _ _ _ _ _ (d _ ‹_›) c.val ne' lg (ct.2.2 _ ‹_›)]
  | neq x y k ih =>
    rintro X V W C Q Zd n l ⟨-, g, d⟩ c ne lg ct
    simp only [T1.named] at ct ⊢; split; swap; trivial
    rename_i f; rw [if_pos f] at ct
    have c' := c.neq (x := x) (y := y)
    have ne' := ne.ext (W' := x :: y :: W) c (meet_pre (subss [x, y])) (by intro z; simp; tauto)
    have lg' := lg_ext (U' := V ++ x :: y :: W) c (meet_pre (subss [x, y])) (by intro z; simp; tauto) lg
    generalize meet X (subss [x, y]) = X at *
    have F := fam tn g f c' ne'
    have ct := ct.2
    have nx := fun h => (List.forall_mem_cons.2 ⟨⟨.head _, .tail _ (.head _), h⟩, ne'⟩ : Ne' H S K ρ X (x :: y :: W) ((x, y) :: C))
    simp only [G1.pg, Pg.q]; split
    · rename_i a; rw [if_pos (.inl a)] at ct
      exact F.q _ _ _ (.top (by simp)) lg' fun l lg => ⟨ct.1, ih _ _ _ _ _ _ _ _ d c' (nx fun h => absurd a h) lg ct.2⟩
    · split
      · rename_i a; rw [if_pos (.inr a)] at ct
        exact F.q _ _ _ (.top (by simp)) lg' fun l lg => ⟨ct.1, ih _ _ _ _ _ _ _ _ d c' (nx fun _ h => absurd a h) lg ct.2⟩
      · rename_i a a'; rw [if_neg (not_or.2 ⟨a, a'⟩)] at ct
        refine F.q _ _ _ (.top (by simp)) lg' fun l lg => F.q _ _ _ (.top (by simp)) lg fun l lg => ?_
        split
        exacts [trivial, ih _ _ _ _ _ _ _ _ d c' (nx fun _ _ => ‹_›) lg ct]
  | _ => intros; trivial
/-- the discipline on terms and the counters give all that the chain of hybrids needs -/
theorem keyed_of_disc {g : T1} {Q Zd n} (d : g.Disc [] [] []) (ct : ∀ K, (g.named Z []).Count K Q Zd n) :
    Keyed (tbl Z) H (g.named Z []) b (keyList Z) (fun K => vacant K.1) Q Zd n :=
  ⟨fun K _ tn => ⟨(turn tn).1, free_ok tn g _ _ _ _ d, (sep_ok tn g _ _ _ _ d nofun).sep,
    Qt.ok _ _ _ (fun _ => 0) nofun fun _ _ => ok_ok tn g _ _ _ _ _ _ _ _ d nofun nofun nofun (ct K)⟩,
    last_ok g _ _ _ _ _ _ _ d nofun nofun (ct default)⟩
theorem keys_len : (keyList Z).length = 12 * (Z + 1) := by simp [keyList, List.length_flatMap]; omega
end PrunedLedger
