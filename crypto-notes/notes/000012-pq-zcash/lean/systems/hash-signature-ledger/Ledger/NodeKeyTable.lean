import Ledger.DisciplineOnPlays
import PrunedLedger.ShownNodeValues
/-! The nodes of the ledger meet the key table -/
namespace PrunedLedger
open Hide KeyedHops Classical
variable {U : Nat} (P : Params) (S : Scheme Nat) (rs : List Nat)
local notation "ET" => envT (U := U) S rs
local notation "tt" => tm P (envT (U := U) S rs)
def Low (x : T) : Prop := kindT x = 0 ∨ 11 ≤ kindT x
def vrT (a : Nat) : T := .h .key [.atom (2 * a), .w 4]
abbrev opE (e : Entry U T) (j : Nat) := popen P (ET).H ((ET).K e.a) e.q e.z e.dec j
def PkT (y : T) : Prop := y.IsW ∨ ∃ a k, y = tt (.pk a k)
def Mk (G : Entry U T → Prop) (r p : T) : Prop :=
  (r.IsW ∧ p.IsW) ∨ ∃ e i, G e ∧ r = tt (rcId e i) ∧ p = tt (psId P e i)
def NoteT (G : Entry U T → Prop) (N : Note T) : Prop := (N.pk.IsW ∧ N.rcm.IsW ∧ N.ψ.IsW) ∨
  ∃ e i, G e ∧ Src e i N.pk N.v ∧ N.rcm = tt (rcId e i) ∧ N.ψ = tt (psId P e i)
structure EOkFixed (G : Entry U T → Prop) (e : Entry U T) : Prop where
  z : ∃ i, e.z = .atom (2 * i + 1)
  pks : PkT (U := U) P S rs e.q.pks
  outs : ∀ y ∈ e.q.outs, PkT (U := U) P S rs y.1
  ins : ∀ x ∈ e.q.ins, NoteT P S rs G x.2
inductive Nd (G : Entry U T → Prop) (D : List T) : T → Prop
  | w v : Nd G D (.w v)
  | atom i : Nd G D (.atom i)
  | k1 a m : Nd G D (.h .key (.atom (2 * a) :: [m].map .w))
  | k2 a (l : List Nat) : l = [3] ∨ l.length = 2 → Nd G D (.h .key (vrT a :: l.map .w))
  | hnk a k : Nd G D (.h .nk [((ET).K a).nk k])
  | pk a k : Nd G D (tt (.pk a k))
  | mk a k r p : r ∈ D → Mk P S rs G r p → Nd G D ((((ET).K a).full .h k ⟨.w 0, 0, p, r⟩).mk' .h)
  | nf a k r p f : r ∈ D → Mk P S rs G r p → Nd G D (tt (.nf a k r p f))
  | co e r i : G e → Nd G D (e.co ET r i)
  | γ e j : G e → Nd G D (.h .rng [e.co ET 6 j, .w 0, .w (e.q.c P)])
  | rk e j : G e → Nd G D (opE P S rs e j).rk
  | A e j : G e → Nd G D (tt (.A e j))
  | pad e i : G e → Nd G D (tt (.pad e i))
  | κ e i y v : G e → Src e i y v → Nd G D (.h .own [tm0 P ET (rcId e i), y])
  | cm e i y v : G e → Src e i y v → Nd G D (tt (.cm e i y v))
  | κw a b : Nd G D (.h .own [.w a, .w b])
  | cmw a b c v : Nd G D (.h .cm [.h .own [.w a, .w b], .w c, .w v])
  | free t a : hasKey t = false → (∀ x ∈ a, Nd G D x) → (∀ x ∈ a, Low x) → Nd G D (.h t a)
variable {P S rs} {G : Entry U T → Prop} {D : List T}
-- 23 = 8 * 2 + 7 is role 7, index 2: the blind rcm* of the change, which has the kind of every other rcm (role 3).
theorem kind_co (e : Entry U T) (r i) : kindT (e.co ET r i) = if (8 * i + r) % 8 = 6 then 7 else
    if (8 * i + r) % 8 = 2 then 10 else if (8 * i + r) % 8 = 3 ∨ 8 * i + r = 23 then 11 else 0 := by
  show coKind (_ ++ [_]) = _
  rw [coKind, List.getLast?_concat]
theorem kind_rc (e : Entry U T) (i) : kindT (tt (rcId e i)) = 11 := by
  cases i <;> refine (kind_co ..).trans ?_ <;> simp
theorem kind_κ (e : Entry U T) (i y) : kindT (.h .own [tm0 P ET (rcId e i), y]) = 12 := by cases i <;> rfl
theorem kind_sk (a) : kindT (.atom (2 * a)) = 1 := by simp [kindT]
theorem kind_z (a) : kindT (.atom (2 * a + 1)) = 13 := by simp [kindT]
theorem kind_free {t a} (h : hasKey t = false) : kindT (.h t a) = 0 := by cases t <;> first | rfl | cases h
/-- a node that may stand beside a key -/
def NL (P : Params) (S : Scheme Nat) (rs : List Nat) (G : Entry U T → Prop) (D : List T) (x : T) : Prop :=
  Nd P S rs G D x ∧ Low x
local notation "NN" => NL P S rs G D
theorem NL.w (v) : NN (.w v) := ⟨.w v, .inl rfl⟩
theorem NL.isW {x} (h : x.IsW) : NN x := by obtain ⟨v, rfl⟩ := isW_iff.1 h; exact .w v
theorem NL.free {t a} (h : hasKey t = false) (g : ∀ x ∈ a, NN x) : NN (.h t a) :=
  ⟨.free t a h (fun x m => (g x m).1) fun x m => (g x m).2, .inl (kind_free h)⟩
theorem NL.co {e r i} (g : G e) (h : r % 8 ≠ 6 ∧ r % 8 ≠ 2) : NN (e.co ET r i) :=
  ⟨.co e r i g, by rw [Low, kind_co]; split_ifs <;> omega⟩
theorem NL.rc {e i} (g : G e) : NN (tt (rcId e i)) := by cases i <;> exact .co g (by omega)
theorem NL.ps {e i} (g : G e) : NN (tt (psId P e i)) := by
  cases i; exacts [⟨.A _ _ g, .inl rfl⟩, ⟨.pad _ _ g, .inl rfl⟩]
theorem NL.pk {y} (h : PkT (U := U) P S rs y) : NN y := by
  rcases h with h | ⟨a, k, rfl⟩; exacts [.isW h, ⟨.pk a k, .inl rfl⟩]
theorem NL.β (a k) : NN (((ET).K a).β k) := ⟨.k2 a [1, k] (.inr rfl), .inl rfl⟩
theorem NL.ak {a : Fin U} {b} (h : NN b) : NN (.h .ak [((ET).K a).avk, b]) :=
  .free rfl (by simp only [List.forall_mem_cons]; exact ⟨.w _, h, nofun⟩)
theorem EOkFixed.src {G'} {e : Entry U T} {i y v} (k : EOkFixed P S rs G' e) (s : Src e i y v) : PkT (U := U) P S rs y := by
  cases i; exacts [(show y = _ from s) ▸ k.pks, k.outs _ (List.mem_of_getElem? s)]
theorem β_len (e : Entry U T) (j) : (dcell P (ET).H ((ET).K e.a) e.q e.z e.dec j).β.length = P.C := by
  have := chunk_len (P := P) (l := items (ET).H ((ET).K e.a) e.q e.z e.dec) (j := j)
  simp [dcell, vacantβ]; omega
section
variable (ok : ∀ e, G e → EOkFixed P S rs G e)
include ok
theorem NL.note {N} (h : NoteT P S rs G N) : NN N.pk ∧ NN N.ψ ∧ NN N.rcm ∧ NN ((N.tri .h).cm .h) := by
  obtain ⟨y, v, p, r⟩ := N
  rcases h with ⟨a, b, c⟩ | ⟨e, i, g, s, rfl, rfl⟩
  · obtain ⟨_, rfl⟩ := isW_iff.1 a; obtain ⟨_, rfl⟩ := isW_iff.1 b; obtain ⟨_, rfl⟩ := isW_iff.1 c
    exact ⟨.w _, .w _, .w _, .cmw .., .inl rfl⟩
  · refine ⟨.pk ((ok e g).src s), .ps g, .rc g, ?_, .inl rfl⟩
    rw [← tm_rc, ← tm_ps]; exact .cm e i y v g s
theorem NL.ρ {e} (g : G e) : NN (rho (ET).H ((ET).K e.a) e.q e.z e.dec) := by
  refine .free rfl ?_
  simp only [List.forall_mem_cons]
  refine ⟨.co g (by omega), ?_, nofun⟩
  unfold ground; split
  · exact .free rfl fun x m => by cases List.mem_singleton.1 m; exact .w _
  · split
    · rename_i x h
      obtain ⟨⟨y | y, i⟩, m, q⟩ := List.exists_of_findSome?_eq_some h <;> cases q
      exact (NL.note ok ((ok e g).ins _ (by simpa [Req.acts] using List.mem_of_getElem? (mem_order.1 m)))).2.2.2
    · exact .w _
theorem NL.item {e it} (g : G e) (m : it ∈ items (ET).H ((ET).K e.a) e.q e.z e.dec) :
    NN it.β ∧ NN (alpha (ET).H it.d.spend it.d.θ ((it.d.N.tri (ET).H).cm (ET).H)) := by
  obtain ⟨x, m1, rfl⟩ := List.mem_map.1 m
  clear m; obtain ⟨q, m⟩ := List.mem_iff_getElem?.1 m1
  rcases ord_cases (E := ET) e (ord_lt m) with ⟨i, y, a, c⟩ | ⟨i, y, a, c⟩ <;> cases m.symm.trans c
  · exact ⟨.β _ _, .free rfl (by
      simp only [List.forall_mem_cons]
      exact ⟨.co g (by omega), (NL.note ok ((ok e g).ins _ (List.mem_of_getElem? a))).2.2.2, nofun⟩)⟩
  · exact ⟨.co g (by omega), .free rfl (by
      simp only [List.forall_mem_cons]; exact ⟨.co g (by omega), ⟨.cm e (some i) _ _ g a, .inl rfl⟩, nofun⟩)⟩
/-- the key of a node, its other arguments, and the order of kinds -/
theorem Nd.args (hP : P.Ok) {t a} (h : Nd P S rs G D (.h t a)) : (hasKey t = false ∧ ∀ x ∈ a, NN x) ∨
    ∃ k, keyOf (.h t a) = some k ∧ Nd P S rs G D k ∧ (∀ x ∈ a.eraseIdx (keyPos t), NN x) ∧
      (kindT (.h t a) ≠ 0 → 1 ≤ kindT k ∧ kindT k < kindT (.h t a)) ∧
      (t, a.eraseIdx (keyPos t)) ≠ ((vacant (kindT k)).1, []) := by
  have ws : ∀ l : List Nat, ∀ x ∈ l.map Tm.w, NN x := fun l x m => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 m; exact .w v
  have nk : ∀ (a : Fin U) k, Nd P S rs G D (((ET).K a).nk k) := fun a k => .k2 a [2, k] (.inr rfl)
  generalize e : Tm.h t a = y at h
  cases h <;> cases e
  case free h a b => exact .inl ⟨h, fun x m => ⟨a x m, b x m⟩⟩
  all_goals right
  case k1 a m =>
    refine ⟨_, rfl, .atom _, ws [m], fun h => ?_, by simp [keyPos]⟩
    rw [kind_sk]; revert h; unfold kindT; split <;> simp_all
  case k2 a l h =>
    refine ⟨_, rfl, .k1 a 4, ws l, fun g => ?_, by rcases h with rfl | h <;> simp_all [keyPos]; rintro - rfl; cases h⟩
    show 1 ≤ 2 ∧ 2 < _
    rcases h with rfl | h
    · exact show 1 ≤ 2 ∧ 2 < 3 by decide
    · obtain ⟨c, k, rfl⟩ := List.length_eq_two.1 h
      revert g; unfold kindT; split <;> simp_all
  case hnk a k => exact ⟨_, rfl, nk a k, nofun, fun _ => show 1 ≤ 4 ∧ 4 < 5 by decide, nofun⟩
  case pk a k => exact ⟨_, rfl, .hnk a k, List.forall_mem_singleton.2 (.ak (.β _ _)), nofun, nofun⟩
  case mk a k r p d m =>
    refine ⟨_, rfl, nk a k, ?_, fun _ => show 1 ≤ 4 ∧ 4 < 6 by decide, nofun⟩
    have : NN r ∧ NN p := by
      rcases m with ⟨a, b⟩ | ⟨e, i, g, rfl, rfl⟩; exacts [⟨.isW a, .isW b⟩, ⟨.rc g, .ps g⟩]
    exact List.forall_mem_cons.2 ⟨.ak (.β _ _), List.forall_mem_cons.2 ⟨this.1, List.forall_mem_singleton.2 this.2⟩⟩
  case nf a k r p f d m => exact ⟨_, rfl, .mk a k r p d m, ws [f], nofun, nofun⟩
  case co e r i g =>
    refine ⟨_, rfl, .k2 e.a [3] (.inl rfl), fun x m => ?_, fun h => ?_, nofun⟩
    · obtain ⟨⟨j, z⟩, b, c, d⟩ := ok e g
      change x ∈ e.z :: (e.q.args ++ [_]) at m
      simp only [Req.args, nats, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map,
        List.not_mem_nil, or_false, List.cons_append] at m
      rcases m with rfl | rfl | ((((⟨y, m, rfl | rfl | rfl | rfl | rfl⟩ | rfl | ⟨y, m, rfl | rfl⟩) |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | ⟨_, -, rfl⟩) | rfl | ⟨_, -, rfl⟩) | rfl <;>
        try exact .w _
      exacts [z ▸ ⟨.atom _, .inr (by rw [kind_z]; decide)⟩, (NL.note ok (d y m)).1, (NL.note ok (d y m)).2.1,
        (NL.note ok (d y m)).2.2.1, .pk (c y m), .pk b]
    · change kindT (e.co ET r i) ≠ 0 at h
      show 1 ≤ 3 ∧ 3 < kindT (e.co ET r i)
      rw [kind_co] at h ⊢; split_ifs at h ⊢ <;> omega
  case γ e j g => exact ⟨_, rfl, .co e 6 j g, ws [_, _], fun _ => by
      show _ ∧ _ < 8; rw [kind_co]; simp, by simp [keyPos]⟩
  case rk e j g =>
    refine ⟨_, rfl, .γ e j g, fun x m => ?_, fun _ => show 1 ≤ 8 ∧ 8 < 9 by decide, fun q => ?_⟩
    · obtain ⟨b, m1, rfl⟩ := List.mem_map.1 m
      refine .ak ((List.mem_append.1 m1).elim (fun m2 => ?_) fun m2 => ?_) <;> clear m <;>
        obtain ⟨it, m, rfl⟩ := List.mem_map.1 m2
      exacts [(NL.item ok g (chunk_sub m)).1, .co g (by omega)]
    · have := β_len (P := P) (S := S) (rs := rs) e j
      rw [List.map_eq_nil_iff.1 (Prod.mk.inj q).2] at this; exact hP.C.ne this
  case A e j g =>
    refine ⟨_, rfl, .rk e j g, List.forall_mem_singleton.2 (.free rfl ?_), nofun, nofun⟩
    simp only [List.forall_mem_cons]
    refine ⟨.free rfl fun x m => ?_, .ρ ok g, .w _, .w _, .w _, nofun⟩
    simp only [DCell.bArgs, bArgs, dcell, List.mem_append, List.mem_map, List.mem_singleton] at m
    rcases m with (⟨_, ⟨it, m, rfl⟩, rfl⟩ | m) | rfl
    · exact (NL.item ok g (chunk_sub m)).2
    · exact List.eq_of_mem_replicate m ▸ .w _
    · split_ifs
      · exact .free rfl (List.forall_mem_cons.2 ⟨⟨.κ e none _ 0 g rfl, .inr (show 11 ≤ 12 by decide)⟩, ws [_, _]⟩)
      · exact .w _
  case pad e i g => exact ⟨_, rfl, .co e 2 _ g, List.forall_mem_singleton.2 (.ρ ok g), nofun, by simp [keyPos]⟩
  case κ e i y v g s => exact ⟨_, rfl, tm_rc P _ e i ▸ (NL.rc g).1, List.forall_mem_singleton.2 (.pk ((ok e g).src s)),
      fun _ => by rw [kind_κ, tm_rc, kind_rc]; decide, by simp [keyPos]⟩
  case cm e i y v g s => exact ⟨_, rfl, .κ e i y v g s,
      List.forall_mem_cons.2 ⟨tm_ps P _ e i ▸ .ps g, ws [v]⟩, nofun, by simp [keyPos]⟩
  case κw a b => exact ⟨_, rfl, .w _, ws [b], nofun, nofun⟩
  case cmw a b c v => exact ⟨_, rfl, .κw a b, ws [c, v], nofun, nofun⟩
omit ok in
theorem mem_key {t a k x} (h : keyOf (.h t a) = some k) (m : x ∈ a) : x = k ∨ x ∈ a.eraseIdx (keyPos t) := by
  obtain ⟨i, m⟩ := List.mem_iff_getElem?.1 m
  simp only [keyOf, Option.ite_none_right_eq_some] at h
  by_cases e : i = keyPos t
  · exact .inl (Option.some.inj (m.symm.trans (e ▸ h.2)))
  · exact .inr (List.mem_eraseIdx_iff_getElem?.2 ⟨i, e, m⟩)
theorem Nd.sub (hP : P.Ok) {x y} (s : Sub y x) (h : Nd P S rs G D x) : Nd P S rs G D y := by
  induction s with
  | refl => exact h
  | arg m _ ih =>
    rcases h.args ok hP with ⟨-, g⟩ | ⟨k, a, b, c, -⟩
    · exact ih (g _ m).1
    · exact ih ((mem_key a m).elim (· ▸ b) fun m => (c _ m).1)
theorem Nd.clear (hP : P.Ok) {j o} (h1 : 1 ≤ j) (h2 : j ≤ 10) (ho : ∀ k, kindT k = j → o k) :
    ∀ x, Nd P S rs G D x → kindT x ≠ j → Clear j o x
  | .w _, _, _ => .w _
  | .atom _, _, h => .atom h
  | .h t a, d, h => by
    have lo : ∀ x ∈ a, NN x → Clear j o x := fun x _ g =>
      Nd.clear hP h1 h2 ho x g.1 (by have := g.2; unfold Low at this; omega)
    rcases d.args ok hP with ⟨-, g⟩ | ⟨k, a, b, c, -⟩
    · exact .args h fun x m => lo x m (g x m)
    · by_cases e : kindT k = j
      · exact .key h a e (ho k e) fun x m => lo x (List.mem_of_mem_eraseIdx m) (c x m)
      · exact .args h fun x m => (mem_key a m).elim (fun q => Nd.clear hP h1 h2 ho x (q ▸ b) (q ▸ e))
          fun q => lo x m (c x q)
end
end PrunedLedger
