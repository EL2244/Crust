import WrittenTop.LowColumnShift
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT AV
open MkT (O2 d1 prw PR slp pinm D2 colT TTests T4' m8 fold_col)
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell]
variable {A α β C : Type}
def Sh (p : PT A Cell α) (φ : List (List A) → α → Prop) : Prop := ∀ cs h o, play (fx cs) p h = some o → ∃ x, o.1 = h ++ x ∧ φ x o.2
theorem Sh.ret {φ : List (List A) → α → Prop} {a} (e : φ [] a) : Sh (.ret a : PT A Cell α) φ := fun _ _ _ y => by cases y; exact ⟨[], by simp, e⟩
theorem Sh.bind {φ} {ψ : List (List A) → β → Prop} {p : PT A Cell α} {f} (s : Sh p φ) (t : ∀ x a, φ x a → Sh (f a) fun y => ψ (x ++ y)) : Sh (p.bind f) ψ := fun cs h o e => by
  rw [play_bind, Option.bind_eq_some_iff] at e
  obtain ⟨u, a, b⟩ := e; obtain ⟨x, c, d⟩ := s _ _ _ a; obtain ⟨y, c', d'⟩ := t _ _ d _ _ _ b
  exact ⟨x ++ y, by rw [c', c, List.append_assoc], d'⟩
theorem Sh.send {φ : List (List A) → α → Prop} {m} {k : PT A Cell α} (s : Sh k fun y => φ (m :: y)) : Sh (.send m k) φ := fun cs h o e => by
  obtain ⟨x, a, b⟩ := s _ _ _ e; exact ⟨m :: x, by simpa using a, b⟩
theorem Sh.chal {φ : List (List A) → α → Prop} {π : Cell → Option C} {k : C → PT A Cell α} (s : ∀ c, Sh (k c) fun y => φ ([] :: y)) : Sh (chal π k) φ := .send fun cs h o e => by
  simp only [play] at e; cases y : π (fx cs h) <;> rw [y] at e; cases e; exact s _ _ _ _ e
def cl (x : List (List (Tg K))) : List (Tg K) := x.flatten.filter (·.1.isNone)
theorem cl_app (x y : List (List (Tg K))) : cl (x ++ y) = cl x ++ cl y := by simp [cl]
theorem cl_cons (m) (y : List (List (Tg K))) : cl (m :: y) = m.filter (·.1.isNone) ++ cl y := by simp [cl]
theorem f_pd (k w) (t : ℕ → K) : (pdw k w t).filter (·.1.isNone) = [] := by simp [pdw]
theorem f_cl (w) (t : ℕ → K) : (clw w t).filter (·.1.isNone) = clw w t := by simp [clw]
theorem rT_sh {π : Cell → Option K} {D w ix k N T u} : Sh (rT π D w ix k N T u) fun x _ => x.length = 2 * N ∧ ((∀ rs, u rs = []) → cl x = []) := by
  suffices ∀ m rs, Sh (rq π _ m rs) fun x _ => x.length = 2 * m ∧ ((∀ rs, u rs = []) → cl x = []) from this N []
  intro m; induction m with
  | zero => exact fun _ => .ret ⟨rfl, fun _ => rfl⟩
  | succ m ih => exact fun rs => .send (.chal fun r cs h o e => (ih _ cs h o e).imp fun x a => ⟨a.1, by simp [a.2.1]; omega, fun y => by simp [cl_cons, a.2.2 y, y, f_pd]⟩)
theorem pre_eq {e e' : ℕ → K} {a c a' c' : List (List (Tg K))} {L E1 E2} (l : (a ++ c).map List.length = (a' ++ c').map List.length) (n : a.length = a'.length)
    (t : TS L E1 E2 (a ++ c).flatten (a' ++ c').flatten) (k : cl a = cl a')
    (h : ∀ j : Fin L.length, (((a ++ c).flatten.filter (·.1.isSome)).map (·.2)).getD j 0 + e L[j] = (((a' ++ c').flatten.filter (·.1.isSome)).map (·.2)).getD j 0 + e' L[j]) :
    a.map (·.map (ap e)) = a'.map (·.map (ap e')) := by
  have la : a.map List.length = a'.map List.length := by rw [List.map_append, List.map_append] at l; exact (List.append_inj l (by simpa using n)).1
  have fm : ∀ x : List (Tg K), (x.filter (·.1.isSome)).map (·.1) = (x.map (·.1)).filter (·.isSome) := fun x => by rw [List.filter_map]; rfl
  have tg : a.flatten.map (·.1) = a'.flatten.map (·.1) := by
    have := t.1; rw [List.flatten_append, List.flatten_append, List.map_append, List.map_append] at this
    exact (List.append_inj this (by simp only [List.length_map, List.length_flatten, la])).1
  have := pads_eq (e := e) (e' := e') (L := L) (E1 := False) (E2 := False) (x := (a ++ c).flatten.filter (·.1.isSome)) (y := (a' ++ c').flatten.filter (·.1.isSome))
    ⟨by rw [fm, fm, t.1], by rw [← t.2.1, List.filterMap_filter]; congr 1; funext x; obtain ⟨_ | _, _⟩ := x <;> rfl, False.elim, False.elim⟩
    (by simp only [List.filter_filter]; rw [List.filter_eq_nil_iff.mpr, List.filter_eq_nil_iff.mpr] <;> (rintro ⟨_ | _, _⟩ _ <;> simp)) (by simpa only [List.filter_filter, Bool.and_self] using h)
  simp only [List.flatten_append, List.filter_append, List.map_append] at this
  exact map_eq la (TS.eq tg (List.append_inj this (by have := congrArg List.length ((fm _).trans (tg ▸ (fm _).symm)); simpa only [List.length_map] using this.symm)).1 k)
namespace MkG
variable {P : Slot K} {Z : MkG K Cell P} {N : Core K Msg Cell S} {dX : S → T3 K} {pre : S → IP Msg Cell ((ℕ → Cm K × AV K P.n) × List (AV K P.n))} {Rel : S → (ℕ → T2 K) → Prop} {Y : Pre K Cell} {x : S} {enc : List K → Msg}
  {Fq : Subfield K} {Mc Ac Rc : ℕ → Prop} {JR : Finset ℕ} {p0 : ℕ} {η : N.L0.H} {f p f' p' : ℕ → K} (z : Z.TZ N Y Fq Mc Ac Rc JR p0) {cs : ℕ → Cell} {X1 X2 W1 W2 o1 b1 b1' o2 F F'}
theorem q2_sh {sl o κ} : Sh (Z.q2 N dX Y x (fun _ => True) f sl o κ) fun X a => ∃ A B C, X = A ++ (B ++ C) ∧ cl A = [] ∧
    cl B = clw 2 (fun i => mle a.1.1 (P.val (P.fenv (dX x) N.nJ (N.bits f) a.1.2) i)) ∧ B.length = 27 + 2 * P.no ∧ C.length = 17 := by
  simp only [q2, Slot.qpostG, Slot.qtail, qbatch, PT.bind, chal_bind, PT.bind_assoc, PT.check, if_true]
  refine .send (.chal fun _ => rT_sh.bind fun x1 _ a1 => rT_sh.bind fun x2 _ a2 => .send (.chal fun _ => rT_sh.bind fun x3 _ a3 => .chal fun _ => rT_sh.bind fun x4 _ a4 =>
    .send (.chal fun _ => .send (.chal fun _ => rT_sh.bind fun x5 _ a5 => .chal fun _ => .ret ?_))))
  refine ⟨_ :: [] :: (x1 ++ x2), _ :: [] :: (x3 ++ [] :: (x4 ++ [_, []])), _ :: [] :: (x5 ++ [[]]), by simp only [List.cons_append, List.append_assoc, List.nil_append]; rfl, ?_, ?_, ?_, ?_⟩
  · simp [cl_cons, cl_app, a1.2, a2.2, f_pd]
  · simp [cl_cons, cl_app, a3.2, a4.2, f_pd, f_cl, show cl ([] : List (List (Tg K))) = [] from rfl]
  · simp [a3.1, a4.1]; omega
  · simp [a5.1]
end MkG
end TowerProofs
