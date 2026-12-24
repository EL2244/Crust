import InBand.LoggedPlay
/-! When two nodes are one; the matchings of the two orders -/
namespace PrivacyGame.Logged
open PrunedLedger Hide
open Recursive (stop need needAll got)
set_option synthInstance.maxSize 4000
variable {U : Nat} {ω : K Tag Nat → Nat} {D : List (Id U × Nat)} {ans : List Nat} {n : T → T}
local notation "G" => sig U
def Id.tag : Id U → Tag
  | .co .. => .co | .fr .. => .rng | .pk .. => .pk | .nf .. => .nf | .dm .. => .sp | .B .. => .acts | .cm .. => .cm
  | .sel .. => .link | .ek .. => .rk | .pt .. => .msg
def Eqv (n : T → T) : Id U → Id U → Prop
  | .co t r i, .co t' r' i' => t = t' ∧ r = r' ∧ i = i' | .fr t r f i, .fr t' r' f' i' => t = t' ∧ r = r' ∧ f = f' ∧ i = i'
  | .pk a k, .pk a' k' => a = a' ∧ k = k' | .nf a x f, .nf a' x' f' => a = a' ∧ x.k = x'.k ∧ n x.c = n x'.c ∧ f = f'
  | .dm t q f, .dm t' q' f' => t = t' ∧ q = q' ∧ f = f' | .B t g _, .B t' g' _ => t = t' ∧ g = g'
  | .cm t q _ _ v, .cm t' q' _ _ v' => t = t' ∧ q = q' ∧ v = v' | .sel a k, .sel a' k' => a = a' ∧ k = k'
  | .ek a k, .ek a' k' => a = a' ∧ k = k' | .pt t q _, .pt t' q' _ => t = t' ∧ q = q' | _, _ => False
theorem Eqv.rfl' (x : Id U) : Eqv n x x := by cases x <;> simp [Eqv]
/-- the blind of a cm is secret -/
def Cl (n : T → T) : Id U → Prop | .cm t q .. | .pt t q _ => Hide.Sec n (coin .h (zT t) 3 q) | _ => True
structure Ctx (ω : K Tag Nat → Nat) (D : List (Id U × Nat)) (ans : List Nat) (n : T → T) : Prop where
  F : Fix ω (D.map fun y => (tm y.1, y.2)) ans n
  wf : ∀ t r i v, (.co t r i, v) ∈ D → r ≠ 2 ∧ r ≠ 5
theorem tm_tag (x : Id U) : ∃ a, tm x = .h x.tag a := by cases x <;> exact ⟨_, rfl⟩
theorem tm_nw (x : Id U) : ¬ (tm x).IsW := by obtain ⟨a, e⟩ := tm_tag x; rw [e]; exact id
namespace Ctx
variable (C : Ctx ω D ans n)
include C
theorem hit {x v} (m : (x, v) ∈ D) : n (tm x) = .w v :=
  C.F.hit _ (List.mem_map.2 ⟨_, m, rfl⟩) _ (Same.rfl' (tm_nw x))
theorem w (v) : n (.w v) = .w v := C.F.w v
omit C in
theorem miss {t a} (h : ∀ y ∈ D, y.1.tag = t → ¬ Same n (.h t a) (tm y.1)) :
    ∀ e ∈ D.map fun y => (tm y.1, y.2), ¬ Same n (.h t a) e.1 := by
  intro e m0 s; obtain ⟨y, m, rfl⟩ := List.mem_map.1 m0
  obtain ⟨b, g⟩ := tm_tag y.1
  exact h y m (by simp only [g, Same] at s; exact s.1.symm) s
theorem sec {t a x} (s : Hide.Sec n x) (h : ∀ y ∈ D, y.1.tag = t → ¬ Same n (.h t (x :: a)) (tm y.1)) :
    Hide.Sec n (.h t (x :: a)) := C.F.sec' (miss h) (fun o => s (o x (.head _))) id
theorem free {t a x} (s : Hide.Sec n x) (f : t ∈ [Tag.key, .nk, .mk, .own]) : Hide.Sec n (.h t (x :: a)) :=
  C.sec s fun y _ e => by obtain ⟨y, _⟩ := y; cases y <;> subst e <;> simp [Id.tag] at f
theorem atom (i) : n (.atom i) = .atom i := C.F.atom i fun e m s => by
  obtain ⟨y, m, rfl⟩ := List.mem_map.1 m
  obtain ⟨b, g⟩ := tm_tag y.1
  simp only [g, Same] at s
theorem satom (i) : Hide.Sec n (.atom i) := by simp [Hide.Sec, C.atom, Tm.IsW]
theorem nk (a : Fin U) (k) : Hide.Sec n (nk .h (sT a) k) := C.free (C.satom _) (by simp)
theorem nk_inj {a b : Fin U} {k l} (e : n (Logged.nk .h (sT a) k) = n (Logged.nk .h (sT b) l)) : a = b ∧ k = l := by
  have := C.F.same_sec (C.nk _ _) e; simp [Same, Logged.nk, cast_w, C.w, C.atom] at this
  exact ⟨Fin.ext this.1, this.2⟩
theorem co_same {t r i t' r' i'} (s : Same n (coin .h (zT t) r i) (coin .h (zT t') r' i')) : t = t' ∧ r = r' ∧ i = i' := by
  simpa [Same, coin, cast_w, C.w, C.atom] using s
theorem co {t r i} (h : ∀ v, (.co t r i, v) ∉ D) : Hide.Sec n (coin .h (zT t) r i) :=
  C.sec (C.satom _) fun y m g s => by
    obtain ⟨y, v⟩ := y
    cases y <;> cases g
    obtain ⟨rfl, rfl, rfl⟩ := C.co_same s; exact h v m
theorem closed {x : Id U} (h : Cl n x) : ¬ Opened n (tm x) := by
  cases x with
  | co => exact fun o => C.satom _ (o _ (.head _))
  | fr => exact fun o => C.satom _ (o _ (.head _))
  | pk a k => exact fun o => C.free (C.nk a k) (by simp) (o _ (.tail _ (.head _)))
  | nf a => exact fun o => C.free (C.nk a _) (by simp) (o _ (.head _))
  | dm => exact fun o => C.co (fun v m => (C.wf _ _ _ v m).1 rfl) (o _ (.head _))
  | B => exact fun o => C.co (fun v m => (C.wf _ _ _ v m).2 rfl) (o _ (.head _))
  | cm => exact fun o => C.free h (by simp) (o _ (.head _))
  | sel => exact fun o => C.satom _ (o _ (.head _))
  | ek => exact fun o => C.free (C.satom _) (by simp) (o _ (.head _))
  | pt => exact fun o => h (o _ (.head _))
theorem same {x y : Id U} (h : Cl n x) (s : Same n (tm x) (tm y)) : Eqv n x y := by
  cases x <;> cases y <;> try exact Tag.noConfusion s.1
  · exact C.co_same s
  · simpa [Same, tm, cast_w, C.w, C.atom, Eqv] using s
  · exact C.nk_inj (List.cons.inj (C.F.same_sec (C.free (C.nk _ _) (by simp)) (List.cons.inj (List.cons.inj s.2).2).1).2).1
  · have a := (C.F.same_sec (C.free (C.nk _ _) (by simp)) (List.cons.inj s.2).1).2
    have b := (List.cons.inj (List.cons.inj s.2).2).1
    simp only [List.map_cons, List.cons.injEq, cast_w, C.w, Tm.w.injEq] at a b
    exact ⟨(C.nk_inj a.1).1, (C.nk_inj a.1).2, a.2.2.1, b⟩
  · have a := C.co_same (C.F.same_sec (C.co fun v m => (C.wf _ _ _ v m).1 rfl) (List.cons.inj s.2).1)
    exact ⟨a.1, a.2.2, by simpa [cast_w, C.w] using (List.cons.inj (List.cons.inj s.2).2).1⟩
  · have a := C.co_same (C.F.same_sec (C.co fun v m => (C.wf _ _ _ v m).2 rfl) (List.cons.inj s.2).1)
    exact ⟨a.1, a.2.2⟩
  · have a := C.co_same (C.F.same_sec h (List.cons.inj (C.F.same_sec (C.free h (by simp)) (List.cons.inj s.2).1).2).1)
    exact ⟨a.1, a.2.2, by simpa [cast_w, C.w] using (List.cons.inj (List.cons.inj (List.cons.inj s.2).2).2).1⟩
  · simpa [Same, tm, sel, cast_w, C.w, C.atom, Eqv, Fin.ext_iff] using s
  · simpa [Same, cast_w, C.w, C.atom, Eqv, Fin.ext_iff] using
      C.F.same_sec (C.free (C.satom _) (by simp)) (List.cons.inj s.2).1
  · have a := C.co_same (C.F.same_sec h (List.cons.inj s.2).1); exact ⟨a.1, a.2.2⟩
theorem cm_pk {t q y ψ v t' q' y' ψ' v'} (h : Cl (U := U) n (.cm t q y ψ v)) (h' : Cl (U := U) n (.cm t' q' y' ψ' v'))
    (e : n (tm (U := U) (.cm t q y ψ v)) = n (tm (U := U) (.cm t' q' y' ψ' v'))) : n y = n y' :=
  (List.cons.inj (List.cons.inj (C.F.same_sec (C.free h (by simp)) (List.cons.inj (C.F.same_closed (C.closed h) (tm_nw _)
    (C.closed h') (tm_nw _) e).2).1).2).2).1
theorem eqv {x y : Id U} (h : Cl n x) (h' : Cl n y) (e : n (tm x) = n (tm y)) : Eqv n x y :=
  C.same h (C.F.same_closed (C.closed h) (tm_nw _) (C.closed h') (tm_nw _) e)
theorem uniq {x y v} (a : (x, v) ∈ D) (b : (y, v) ∈ D) : x = y := by
  have := (List.nodup_cons.1 C.F.nodup).2; rw [List.map_map] at this
  exact congrArg Prod.fst (List.inj_on_of_nodup_map this a b rfl)
theorem val {x v v'} (a : (x, v) ∈ D) (b : (x, v') ∈ D) : v = v' := by simpa using (C.hit a).symm.trans (C.hit b)
/-- a closed node that is a word was drawn, and its word is no answer of H -/
theorem entry {x : Id U} {v} (h : Cl n x) (e : n (tm x) = .w v) : v ∉ ans ∧ ∃ y, (y, v) ∈ D ∧ Eqv n x y := by
  obtain ⟨y, m0, s⟩ := C.F.entry e (C.closed h) (tm_nw _)
  refine ⟨fun c => C.closed h (s.symm'.opened (C.F.ans _ m0 c)), ?_⟩
  obtain ⟨y, m, g⟩ := List.mem_map.1 m0; cases g
  exact ⟨y.1, m, C.same h s⟩
theorem fresh {x : Id U} (c : Cl n x) (h : ∀ y ∈ D, ¬ Eqv n x y.1) : Hide.Sec n (tm x) :=
  fun w => by obtain ⟨v, e⟩ := isW_iff.1 w; obtain ⟨-, y, m, g⟩ := C.entry c e; exact h _ m g
theorem pub {t a} {vs : List Nat} (h : t ≠ .cm ∧ t ≠ .msg) (e : a.map n = vs.map .w) : n (.h t a) = .w (ω (.call t vs)) :=
  C.F.opn t a vs (miss fun y _ g s => C.closed (by obtain ⟨y, _⟩ := y; cases y <;> first | trivial | exact absurd g.symm h.1 | exact absurd g.symm h.2)
    (s.opened (by rw [opened_map, e]; intro y m; obtain ⟨v, _, rfl⟩ := List.mem_map.1 m; trivial))) e
theorem memW (x) (l : List Nat) : Det n (memT x (l.map .w)) (by classical exact decide (n x ∈ l.map Tm.w)) :=
  (Det.each _ _ fun _ _ => .eqT _ _).bind (.pure (by rw [Bool.eq_iff_iff]; simp [C.w, @eq_comm _ (n x)]))
end Ctx

theorem ext_list {N} : ∀ l : List (Nat × Nat), (∀ x ∈ l, x.1 < N ∧ x.2 < N) → (∀ x ∈ l, ∀ y ∈ l, x.1 = y.1 ↔ x.2 = y.2) →
    ∃ σ : Equiv.Perm Nat, Keeps σ N ∧ ∀ x ∈ l, σ x.2 = x.1
  | [], _, _ => ⟨.refl _, fun _ => .rfl, nofun⟩
  | x :: l, a, b => by
    obtain ⟨σ, k, e⟩ := ext_list l (fun y m => a y (.tail _ m)) fun y m z m' => b y (.tail _ m) z (.tail _ m')
    have := a x (.head _)
    refine ⟨σ.trans (Equiv.swap (σ x.2) x.1), fun j => (keeps_swap (by rw [k]; omega) _).trans (k j),
      List.forall_mem_cons.2 ⟨by simp, fun y m => ?_⟩⟩
    have c := b y (.tail _ m) x (.head _)
    by_cases z : y.2 = x.2
    · rw [z, c.2 z]; simp
    · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by simpa using z) (by rw [e y m]; exact fun u => z (c.1 u)), e y m]
/-- a one-to-one relation below N extends to a permutation -/
theorem ext_rel {N} (R : Nat → Nat → Prop) (a : ∀ x y, R x y → x < N ∧ y < N)
    (b : ∀ x y x' y', R x y → R x' y' → (x = x' ↔ y = y')) : ∃ σ : Equiv.Perm Nat, Keeps σ N ∧ ∀ x y, R x y → σ y = x := by
  classical
  have m : ∀ {x}, x ∈ (List.range N ×ˢ List.range N).filter (fun x => R x.1 x.2) → R x.1 x.2 :=
    fun h => of_decide_eq_true (List.mem_filter.1 h).2
  obtain ⟨σ, k, e⟩ := ext_list _ (fun x h => a _ _ (m h)) fun x h y h' => b _ _ _ _ (m h) (m h')
  exact ⟨σ, k, fun x y r => e (x, y) (List.mem_filter.2 ⟨by simpa using a x y r, by simpa⟩)⟩
end PrivacyGame.Logged
