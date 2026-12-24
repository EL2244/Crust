import Ledger.DrawnTerms
import Ledger.NodeTags
/-! The terms of Game 1 are Good -/
namespace PrunedLedger
open Hide KeyedHops Classical
variable {U : Nat} {P : Params} {S : Scheme Nat} {rs : List Nat} {G G' G1 G0 : Entry U T → Prop} {D V W : List T}
  {C : List (T × T)}
local notation "ET" => envT (U := U) S rs
local notation "tt" => tm P (envT (U := U) S rs)
theorem Mk.mono (h : ∀ e, G e → G' e) {r p} (m : Mk P S rs G r p) : Mk P S rs G' r p :=
  m.imp_right fun ⟨e, i, g, q⟩ => ⟨e, i, h e g, q⟩
theorem EOkFixed.mono (h : ∀ e, G e → G' e) {e} (k : EOkFixed P S rs G e) : EOkFixed P S rs G' e :=
  ⟨k.z, k.pks, k.outs, fun x m => (k.ins x m).imp_right fun ⟨e, i, g, q⟩ => ⟨e, i, h e g, q⟩⟩
theorem co_lit (inj : ∀ e e', G e → G e' → e.z = e'.z → e = e') {e e' r i r' i'} (g : G e) (g' : G e')
    (h : e.co ET r i = e'.co ET r' i') : e = e' ∧ 8 * i + r = 8 * i' + r' :=
  have h := (Tm.h.inj h).2
  ⟨inj e e' g g' (List.cons.inj (List.cons.inj h).2).1,
    Tm.w.inj (List.cons.inj (List.append_inj' (show _ ++ [_] = _ ++ [_] from h) rfl).2).1⟩
theorem rc_lit (inj : ∀ e e', G e → G e' → e.z = e'.z → e = e') {e e' i i'} (g : G e) (g' : G e')
    (h : tt (rcId e i) = tt (rcId e' i')) : e = e' ∧ i = i' := by
  cases i <;> cases i' <;> obtain ⟨rfl, q⟩ := co_lit inj g g' h <;> first | omega | exact ⟨rfl, by congr 1 <;> omega⟩
theorem und {x k j} (h : keyOf x = some k) (m) (e : kindT k = m) (l : 1 ≤ m ∧ m < j) : Under j x := ⟨k, h, e ▸ l⟩
theorem kind_s (e : Entry U T) (i) : kindT (e.co ET 2 i) = 10 := by rw [kind_co]; simp
theorem und_ps {e : Entry U T} {i j} (h : 11 ≤ j) : kindT (tt (psId P e i)) = 0 ∧ Under j (tt (psId P e i)) := by
  cases i; exacts [⟨rfl, und rfl 9 rfl (by omega)⟩, ⟨rfl, und rfl 10 (kind_s ..) (by omega)⟩]
theorem und_rc {e : Entry U T} {i j} (h : 11 ≤ j) : Under j (tt (rcId e i)) := by
  cases i <;> exact und rfl 3 rfl (by omega)
theorem Top.under {M x j} (h : Top P S rs G G1 G0 V M x) (l : 11 ≤ j) : x.IsW ∨ (∃ i, x = .atom i) ∨ Under j x ∨
    ∃ e i y v, G0 e ∧ Src e i y v ∧ tt (rcId e i) ∉ V ∧ x = tt (.cm e i y v) := by
  cases h
  case w => exact .inl trivial
  case z => exact .inr (.inl ⟨_, rfl⟩)
  case cm a b c => exact .inr (.inr (.inr ⟨_, _, _, _, a, b, c, rfl⟩))
  all_goals refine .inr (.inr (.inl ?_))
  exacts [und rfl 1 (kind_sk _) (by omega), und rfl 3 rfl (by omega), und rfl 3 rfl (by omega),
    und rfl 5 rfl (by omega), und rfl 9 rfl (by omega), und rfl 10 (kind_s ..) (by omega), und_rc l,
    und rfl 6 rfl (by omega)]
theorem Top.unif {M x} (h : Top P S rs G G1 G0 V M x) : x.IsW ∨ Unif x :=
  (h.under (j := 13) (by decide)).imp_right <| .imp_right fun h => h.elim id
    fun ⟨_, _, _, _, _, _, _, e⟩ => e ▸ und rfl 12 (kind_κ ..) (by decide)
theorem StFixed.nd (h : StFixed P S rs G G1 G0 D V W C) {x} (m : x ∈ V ++ W) : Nd P S rs G D x := by
  have t := h.top x m; clear m
  cases t with
  | w => exact .w _
  | z => exact .atom _
  | r a => exact .k1 a 5
  | ord e i g => exact .co e 0 i g
  | mask e g => exact .co e 7 0 g
  | pk => exact .pk ..
  | A e j g => exact .A e j (h.s1 e g)
  | pad e j g => exact .pad e j (h.s1 e g)
  | rc e j g => exact (NL.rc (h.s1 e g)).1
  | nf a k r p f m => exact .nf a k r p f m.1 (m.2.mono fun e g => h.s1 e (h.s0 e g))
  | cm e i y v g s => exact .cm e i y v (h.s1 e (h.s0 e g)) s

def Dif (C : List (T × T)) (k : T) (b b' : List T) : Prop := ∃ (i : Nat) (u u' : T), b[i]? = some u ∧ b'[i]? = some u' ∧
  ((∃ m m', u = .w m ∧ u' = .w m' ∧ m ≠ m') ∨ kindT u ≠ kindT k ∧ kindT u' ≠ kindT k ∧ ((u, u') ∈ C ∨ (u', u) ∈ C))
def Ap (C : List (T × T)) (x x' : T) : Prop := ∀ t a a' k, x = .h t a → x' = .h t a' → keyOf x = some k →
  keyOf x' = some k → 1 ≤ kindT k → a = a' ∨ a.length ≠ a'.length ∨ Dif C k (a.eraseIdx (keyPos t)) (a'.eraseIdx (keyPos t))
def tagOf : T → Option Tag | .h t _ => some t | _ => none
theorem ap_tag {x x'} (h : tagOf x ≠ tagOf x') : Ap C x x' := by rintro t a a' k rfl rfl; exact (h rfl).elim
theorem ap_l {x x'} (h : ∀ k, keyOf x = some k → kindT k = 0) : Ap C x x' := fun _ _ _ k _ _ a _ l => by
  have := h k a; omega
theorem ap_r {x x'} (h : ∀ k, keyOf x' = some k → kindT k = 0) : Ap C x x' := fun _ _ _ k _ _ _ a l => by
  have := h k a; omega
theorem ap_eq {x x' k k'} (a : keyOf x = some k) (b : keyOf x' = some k') (h : k = k' → x = x') : Ap C x x' := by
  rintro t l l' c rfl rfl p q -
  exact .inl (Tm.h.inj (h (Option.some.inj ((a.symm.trans p).trans (q.symm.trans b))))).2
theorem ap_0 {t k k' b b'} (p : hasKey t = true ∧ keyPos t = 0) (h : k = k' → b = b' ∨ b.length ≠ b'.length ∨ Dif C k b b') :
    Ap C (.h t (k :: b)) (.h t (k' :: b')) := by
  rintro t l l' c ⟨⟩ ⟨⟩ u v -
  simp only [keyOf, p, if_true, List.getElem?_cons_zero, Option.some.injEq] at u v
  subst u v; simpa [p.2] using h rfl
theorem dif_w {k} : ∀ l l' : List Nat, l.map (Tm.w (τ := Tag)) = l'.map .w ∨ (l.map (Tm.w (τ := Tag))).length ≠ (l'.map (Tm.w (τ := Tag))).length ∨
    Dif C k (l.map .w) (l'.map .w)
  | [], [] => .inl rfl
  | [], _ :: _ | _ :: _, [] => .inr (.inl (by simp))
  | x :: l, y :: l' => by
    by_cases e : x = y
    · rcases dif_w (k := k) l l' with h | h | ⟨i, h⟩
      exacts [.inl (by simp only [List.map_cons, e, h]), .inr (.inl (by simpa using h)), .inr (.inr ⟨i + 1, h⟩)]
    · exact .inr (.inr ⟨0, _, _, rfl, rfl, .inl ⟨x, y, rfl, rfl, e⟩⟩)
theorem nk_lit {a a' : Fin U} {k k'} (h : ((ET).K a).nk k = ((ET).K a').nk k') : a = a' ∧ k = k' := by
  have h : Tm.h Tag.key [vrT a, .w 2, .w k] = .h .key [vrT a', .w 2, .w k'] := h
  simp [vrT] at h; exact ⟨Fin.ext h.1, h.2⟩
theorem Mk.kind {r p} (m : Mk P S rs G r p) : kindT r ≠ 4 := by
  rcases m with ⟨a, -⟩ | ⟨e, i, -, rfl, -⟩
  · obtain ⟨_, rfl⟩ := isW_iff.1 a; exact nofun
  · rw [kind_rc]; decide
theorem StFixed.ap (h : StFixed P S rs G G1 G0 D V W C) {x x'} (a : Nd P S rs G D x) (b : Nd P S rs G D x') : Ap C x x' := by
  have fr : ∀ {t l}, hasKey t = false → ∀ k, keyOf (.h t l) = some k → kindT k = 0 := fun f k e => by simp [keyOf, f] at e
  have γ : ∀ {e j e' j'}, G e → G e' → Tm.h Tag.rng [e.co ET 6 j, .w 0, .w (e.q.c P)] =
      .h .rng [e'.co ET 6 j', .w 0, .w (e'.q.c P)] → e = e' ∧ j = j' := fun g g' q =>
    (co_lit h.inj g g' (List.cons.inj (Tm.h.inj q).2).1).imp_right fun _ => by omega
  have rc : ∀ {e i e' i'}, G e → G e' → tm0 P ET (rcId e i) = tm0 P ET (rcId e' i') → e = e' ∧ i = i' :=
    fun g g' q => rc_lit (P := P) (S := S) (rs := rs) h.inj g g' (by rwa [tm_rc, tm_rc] at q)
  cases a
  case w | atom => exact ap_l nofun
  case free f _ _ => exact ap_l (fr f)
  case κw | cmw => exact ap_l (by rintro _ ⟨⟩; rfl)
  all_goals cases b
  all_goals first
    | exact ap_tag fun q => absurd (Option.some.inj q) (by decide)
    | exact ap_r (fr ‹_›)
    | (refine ap_r ?_; intro _ q; cases q; done)
    | (refine ap_r ?_; rintro _ ⟨⟩; rfl)
    | exact ap_0 ⟨rfl, rfl⟩ fun _ => dif_w _ _
    | skip
  case hnk.hnk => exact ap_0 ⟨rfl, rfl⟩ fun _ => .inl rfl
  case pk.pk => exact ap_eq rfl rfl fun q => by obtain ⟨rfl, rfl⟩ := nk_lit (S := S) (rs := rs) (List.cons.inj (Tm.h.inj q).2).1; rfl
  case nf.nf => exact ap_0 ⟨rfl, rfl⟩ fun _ => dif_w [_] [_]
  case γ.γ => exact ap_0 ⟨rfl, rfl⟩ fun _ => dif_w [_, _] [_, _]
  case rk.rk g _ _ g' => exact ap_eq rfl rfl fun q => by obtain ⟨rfl, rfl⟩ := γ g g' q; rfl
  case A.A g _ _ g' => exact ap_eq rfl rfl fun q => by obtain ⟨rfl, rfl⟩ := γ g g' (List.cons.inj (Tm.h.inj q).2).1; rfl
  case pad.pad i g _ i' g' =>
    exact ap_eq rfl rfl fun q => by obtain ⟨rfl, q⟩ := co_lit h.inj g g' q; rw [show i = i' by omega]
  case κ.κ e i y v g s e' i' y' v' g' s' =>
    refine ap_eq rfl rfl fun q => ?_
    obtain ⟨rfl, rfl⟩ := rc g g' q
    cases i
    · rw [show y = _ from s, show y' = _ from s']
    · cases s.symm.trans s'; rfl
  case cm.cm e i y v g s e' i' y' v' g' s' =>
    refine ap_0 ⟨rfl, rfl⟩ fun q => ?_
    obtain ⟨rfl, rfl⟩ := rc g g' (List.cons.inj (Tm.h.inj q).2).1
    by_cases c : v = v'
    · exact .inl (by rw [c])
    · exact .inr (.inr ⟨1, _, _, rfl, rfl, .inl ⟨_, _, rfl, rfl, c⟩⟩)
  case co.co e r i g e' r' i' g' =>
    refine ap_0 ⟨rfl, rfl⟩ fun _ => ?_
    obtain ⟨j, z⟩ := (h.ok e g).z; obtain ⟨j', z'⟩ := (h.ok e' g').z
    rcases h.prs _ (h.zs e g) _ (h.zs e' g') with q | q | q
    · cases h.inj e e' g g' q
      by_cases c : 8 * i + r = 8 * i' + r'
      · exact .inl (by rw [c])
      · exact .inr (.inr ⟨(e.z :: e.q.args).length, _, _, List.getElem?_concat_length, List.getElem?_concat_length,
          .inl ⟨_, _, rfl, rfl, c⟩⟩)
    · rw [z] at q; exact q.1.elim
    · exact .inr (.inr ⟨0, e.z, e'.z, rfl, rfl, .inr ⟨by rw [z, kind_z]; exact show 13 ≠ 3 by decide,
        by rw [z', kind_z]; exact show 13 ≠ 3 by decide, q⟩⟩)
  case mk.mk a k r p d m a' k' r' p' d' m' =>
    refine ap_0 ⟨rfl, rfl⟩ fun q => ?_
    obtain ⟨rfl, rfl⟩ := nk_lit (S := S) (rs := rs) q
    by_cases c : r = r'
    · subst c
      rcases m with ⟨u, v⟩ | ⟨e, i, g, u, rfl⟩ <;> rcases m' with ⟨u', v'⟩ | ⟨e', i', g', u', rfl⟩
      · obtain ⟨x, rfl⟩ := isW_iff.1 v; obtain ⟨y, rfl⟩ := isW_iff.1 v'
        by_cases c : x = y
        · exact .inl (by rw [c])
        · exact .inr (.inr ⟨2, _, _, rfl, rfl, .inl ⟨_, _, rfl, rfl, c⟩⟩)
      · exact (tm_nw _ (u' ▸ u)).elim
      · exact (tm_nw _ (u ▸ u')).elim
      · obtain ⟨rfl, rfl⟩ := rc_lit h.inj g g' (u.symm.trans u'); exact .inl rfl
    · refine .inr (.inr ⟨1, r, r', rfl, rfl, ((h.prs _ d _ d').resolve_left c).imp (fun ⟨u, v⟩ => ?_)
        fun q => ⟨m.kind, m'.kind, q⟩⟩)
      obtain ⟨x, rfl⟩ := isW_iff.1 u; obtain ⟨y, rfl⟩ := isW_iff.1 v
      exact ⟨x, y, rfl, rfl, fun e => c (by rw [e])⟩
theorem StFixed.good (hP : P.Ok) (h : StFixed P S rs G G1 G0 D V W C) : Good V W C := by
  have ok : ∀ e, G e → EOkFixed P S rs G e := fun e g => (h.ok e g).mono fun e g => h.s1 e (h.s0 e g)
  have nv : ∀ k, kindT k ≠ 0 → kindT k ≠ 11 → k ∉ V := fun k a b m => (h.vk k m).elim a fun c => b c.1
  refine ⟨fun x t a m s => ?_, fun x j m l1 l2 => (Classical.em _).imp_right fun n => ?_,
    fun x m w => (h.vk x m).resolve_right fun c => c.2.1 w, fun x x' t a a' k m m' s s' u u' l _ =>
      h.ap ((h.nd m).sub ok hP s) ((h.nd m').sub ok hP s') t a a' k rfl rfl u u' l,
    fun x m => Nd.tagged ok hP (h.nd m)⟩
  · rcases ((h.nd m).sub ok hP s).args ok hP with ⟨f, -⟩ | ⟨k, u, -, -, v, w⟩
    · exact ⟨fun c => (c (kind_free f)).elim, by simp [keyOf, f]⟩
    · exact ⟨fun c => ⟨k, u, v c⟩, fun k' q => by cases u.symm.trans q; exact w⟩
  · by_cases l : j ≤ 10
    · exact Nd.clear ok hP l1 l (fun k e => nv k (by omega) (by omega)) x (h.nd m) n
    rcases (h.top x m).under (j := j) (by omega) with w | ⟨i, rfl⟩ | u | ⟨e, i, y, v, g, s, r, rfl⟩
    · obtain ⟨_, rfl⟩ := isW_iff.1 w; exact .w _
    · exact .atom n
    · exact .done n u
    · have ps := und_ps (P := P) (S := S) (rs := rs) (e := e) (i := i) (j := j) (by omega)
      have rest : ∀ x ∈ [tm0 P ET (psId P e i), .w v], Clear j (· ∉ V) x :=
        List.forall_mem_cons.2 ⟨tm_ps P _ e i ▸ .done (by omega) ps.2, List.forall_mem_singleton.2 (.w _)⟩
      have κ := kind_κ (P := P) (S := S) (rs := rs) e i y
      by_cases c : j = 12
      · exact .key n rfl (κ.trans c.symm) (nv _ (by omega) (by omega)) rest
      · refine .args n (List.forall_mem_cons.2 ⟨.key (by omega) rfl (by rw [tm_rc, kind_rc]; omega) (tm_rc P _ e i ▸ r)
          (List.forall_mem_singleton.2 ?_), rest⟩)
        rcases (h.ok e (h.s1 e (h.s0 e g))).src s with w | ⟨a, k, rfl⟩
        · obtain ⟨_, rfl⟩ := isW_iff.1 w; exact .w _
        · exact .done (show 0 ≠ j by omega) (und rfl 5 rfl (by omega))
end PrunedLedger
