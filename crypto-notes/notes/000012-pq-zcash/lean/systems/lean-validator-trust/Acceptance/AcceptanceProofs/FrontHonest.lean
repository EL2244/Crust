import Acceptance.AcceptanceProofs.Completeness
import Acceptance.WalletRows.LoadTests
import Validator.ValidatorProofs.FrontTop
/-! Front, honest side: true claims stay true; supports of weights. -/
open Finset
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ByteValidator.SealFront
open XP SealLevels Prog
theorem two0 : (2 : F) = 0 := CharTwo.two_eq_zero
theorem Bil.ceqs : ∀ (r : List F) {f g v}, Bil f g → v = ml r f → Cp (SealFront.eqs r v) (18 * r.length) fun s => s.1.length = r.length ∧ s.2 = g s.1
  | [], _, _, _, h, n => .pure ⟨rfl, n.trans ((ml_nil _).trans h.nil.symm)⟩
  | x :: r, f, g, v, h, n => by
    obtain ⟨a, b, c, e, k⟩ := h.step
    refine ((cp_eqr Function.surjective_id x v (ml r b) (ml r c)).bind fun o y => (ceqs r (k o.1) (y.trans ?_)).bind (m := 0) fun s z =>
      .pure ⟨congrArg (· + 1) z.1, z.2⟩).mono (by simp; omega) fun _ => id
    rw [n, ml_cons, show (fun i => (1 - x) * f (2 * i) + x * f (2 * i + 1)) = (1 - x) • a + x • (a + b + c) from funext fun i => by simp [e, mul_add]]
    simp only [map_add, map_smul, smul_eq_mul]
    linear_combination (x * ml r b + x * ml r c) * two0
theorem Bil.csums : ∀ (n i : ℕ) {f g v}, Bil f g → v = ∑ c ∈ range (2 ^ n), f c →
    Cp (rounds (fun _ => sumr id) n i v) (18 * n) fun s => s.1.length = n ∧ s.2 = g s.1
  | 0, _, _, _, _, h, n => .pure ⟨rfl, by simpa [h.nil] using n⟩
  | m + 1, i, f, g, v, h, n => by
    obtain ⟨a, b, c, e, k⟩ := h.step
    refine ((cp_sumr Function.surjective_id v (∑ j ∈ range (2 ^ m), a j) (∑ j ∈ range (2 ^ m), c j)).bind fun o y =>
      (csums m _ (k o.1) (y.trans ?_)).bind (m := 0) fun s z => .pure ⟨congrArg (· + 1) z.1, z.2⟩).mono (by omega) fun _ => id
    rw [n, pow_succ', sum_mul_range]
    simp only [sum_range_succ, sum_range_zero, zero_add, add_zero, e, sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← mul_sum]
    linear_combination (o.1 * (∑ j ∈ range (2 ^ m), a j + ∑ j ∈ range (2 ^ m), c j)) * two0
theorem cp_cross (Λ : F) : ∀ k n p v (A B : ℕ → F), p ≠ 0 → halve k n ≤ 4 → v = ∑ j ∈ range n, A j * B j + p * Λ →
    Cp (cross k n p v) (18 * k + 20) fun w => w.2.2 = ∑ j ∈ range n, w.1[j]! * A j + ∑ j ∈ range n, w.2.1[j]! * B j + Λ
  | 0, n, p, v, A, B, h, l, e => by
    refine (Cp.send (tab n A) (tab_size _ _) (.round (n := 0) ⟨by decide, l.trans_lt (by decide), n.zero_le⟩ fun g s _ => .pure ?_)).mono
      (by rw [halve] at l; omega) fun _ => id
    dsimp only
    rw [sum_congr rfl fun j m => by rw [get_map _ (s ▸ mem_range.1 m), mul_right_comm], sum_congr (f := fun j => (Array.map _ _)[j]! * B j) rfl fun j m => by
      rw [get_map _ ((tab_size n A).symm ▸ mem_range.1 m), tab_get _ (mem_range.1 m), mul_right_comm], e, dot_eq,
      sum_congr (f := fun j => g[j]! * _) rfl fun j m => by rw [tab_get _ (mem_range.1 m)], ← sum_mul, ← sum_mul]
    field_simp; ring
  | k + 1, n, p, v, A, B, h, l, e => by
    let u : (ℕ → F) → ℕ → F := fun A i => if (n + 1) / 2 + i < n then A ((n + 1) / 2 + i) else 0
    have hv : ∀ x y A i, _root_.Seal.halve n x y A i = x * A i + y * u A i := fun x y A i => by
      simp only [_root_.Seal.halve, u, LinearMap.pi_apply]; split_ifs <;> simp
    have sp : ∑ j ∈ range n, A j * B j = ∑ j ∈ range ((n + 1) / 2), A j * B j + ∑ j ∈ range ((n + 1) / 2), u A j * u B j := by
      rw [← sum_range_add_sum_Ico _ (show (n + 1) / 2 ≤ n by omega), sum_Ico_eq_sum_range]
      exact congrArg _ ((sum_congr rfl fun j m => by simp only [u]; rw [mem_range] at m; rw [if_pos (by omega), if_pos (by omega)]).trans
        (sum_subset (range_mono (by omega)) fun j _ m => by simp only [u]; rw [mem_range] at m; rw [if_neg (by omega), zero_mul]))
    refine (Cp.send (m := 2) #[∑ j ∈ range ((n + 1) / 2), A j * u B j, ∑ j ∈ range ((n + 1) / 2), u A j * B j] rfl (.round (n := 18 * k + 20 + 0) (by decide) fun x _ _ => ?_)).mono
      (by omega) fun _ => id
    dsimp only
    generalize e' : (if x[0]! = 0 then (1 : F) else x[0]!) = y
    have y0 : y ≠ 0 := by rw [← e']; split; exacts [one_ne_zero, ‹_›]
    refine (cp_cross Λ k _ _ _ (_root_.Seal.halve n 1 y A) (_root_.Seal.halve n y 1 B) (mul_ne_zero h y0) l ?_).bind fun w z => .pure (z.trans ?_)
    · simp only [hv, e, sp, List.getElem!_toArray, List.getElem!_cons_zero, List.getElem!_cons_succ, mul_add, mul_sum, ← add_assoc, add_right_comm _ (y * (p * Λ)), ← sum_add_distrib]
      exact congrArg₂ _ (sum_congr rfl fun _ _ => by ring) (by ring)
    · exact congrArg (· + Λ) (congrArg₂ _ (unfold _ _ _ _ _ fun j l => by rw [tab_get _ l]; simp only [mul_one])
        (unfold _ _ _ _ _ fun j l => by rw [tab_get _ l]; simp only [mul_one]))
/-! Supports -/
def Sup (s : Sp) (o : V) : Prop := s.size = o.size ∧ ∀ w : ℕ, s[w]! = false → o[w]! = 0
def On (s : Sp) (i : ℕ) : Prop := i < s.size → s[i]! = true
section
variable {s : Sp} {o : V} {i : ℕ}
theorem acc_get (o : V) (i c) (w : ℕ) : (acc o i c)[w]! = if i = w ∧ w < o.size then o[w]! + c else o[w]! := by
  by_cases l : w < o.size
  · rw [getElem!_pos _ _ (by simpa [acc] using l), getElem!_pos o _ l]; simp [acc, Array.getElem_modify, l]
  · rw [if_neg (fun x => l x.2), getElem!_neg _ _ (by simpa [acc] using l), getElem!_neg o _ l]
theorem set_get (s : Sp) (i b) (w : ℕ) : (s.setIfInBounds i b)[w]! = if i = w ∧ w < s.size then b else s[w]! := by
  by_cases l : w < s.size
  · rw [getElem!_pos _ _ (by simpa using l), getElem!_pos s _ l]; simp [Array.getElem_setIfInBounds, l]
  · rw [if_neg (fun x => l x.2), getElem!_neg _ _ (by simpa using l), getElem!_neg s _ l]
theorem Sup.keep (h : Sup s o) (t : On s i) (c) : Sup s (acc o i c) := ⟨h.1.trans Array.size_modify.symm, fun w x => by
  rw [acc_get, if_neg, h.2 w x]
  rintro ⟨rfl, y⟩; rw [t (h.1 ▸ y)] at x; cases x⟩
theorem Sup.more (h : Sup s o) (i) : Sup (s.on i) o := ⟨Array.size_setIfInBounds.trans h.1, fun w x => h.2 w (by
  rw [Sp.on, set_get] at x; split_ifs at x; exact x)⟩
theorem on_on (s : Sp) (i) : On (s.on i) i := fun l => by rw [Sp.on, set_get, if_pos ⟨rfl, by simpa [Sp.on] using l⟩]
theorem On.on (h : On s i) (j) : On (s.on j) i := fun l => by rw [Sp.on, set_get]; split; exacts [rfl, h (by simpa [Sp.on] using l)]
theorem Sup.on (h : Sup s o) (i c) : Sup (s.on i) (acc o i c) := (h.more i).keep (on_on s i) c
theorem Sup.off (h : Sup s o) (i) : Sup (s.off i) (acc o i o[i]!) := ⟨Array.size_setIfInBounds.trans (h.1.trans Array.size_modify.symm), fun w x => by
  rw [Sp.off, set_get, h.1] at x; rw [acc_get]; split_ifs at x ⊢ with y
  exacts [y.1 ▸ aa _, h.2 w x]⟩
theorem Sup.fold {α : Type} {f : Sp → α → Sp} {g : V → α → V} : ∀ {l : List α} {s o}, (∀ s o, ∀ z ∈ l, Sup s o → Sup (f s z) (g o z)) → Sup s o → Sup (l.foldl f s) (l.foldl g o)
  | [], _, _, _, h => h
  | z :: l, _, _, t, h => Sup.fold (l := l) (fun s o y m => t s o y (.tail _ m)) (t _ _ z (.head _) h)
theorem Sup.fold1 {α : Type} {g : V → α → V} : ∀ {l : List α} {o}, (∀ o, ∀ z ∈ l, Sup s o → Sup s (g o z)) → Sup s o → Sup s (l.foldl g o)
  | [], _, _, h => h
  | z :: l, _, t, h => Sup.fold1 (l := l) (fun o y m => t o y (.tail _ m)) (t _ z (.head _) h)
theorem ons : ∀ (l : List ℕ) (s : Sp), (∀ i, On s i ∨ i ∈ l → On (l.foldl Sp.on s) i) ∧ (Sup s o → Sup (l.foldl Sp.on s) o)
  | [], _ => ⟨fun _ h => h.elim id nofun, id⟩
  | j :: l, s => ⟨fun i h => (ons l _).1 i (h.elim (fun x => .inl (x.on j)) fun x => (List.mem_cons.1 x).imp_left fun e : i = j => e ▸ on_on s i), fun h => (ons l _).2 (h.more j)⟩
variable {G : Prog} {al : Al}
local notation "a" => fun u => Prod.fst (Al.at al u)
theorem Sup.add (h : Sup s o) (u c) : Sup (G.addS a s u) (G.add al o u c) := by
  unfold addS Prog.add; dsimp only; split <;> exact h.on _ _
theorem sup_start (nu) : Sup (G.startS a) (G.start al nu) := .fold (fun _ _ _ _ h => (h.on _ _).on _ _) (.fold (fun _ _ _ _ h => h.add _ _)
  ⟨by simp, fun w _ => by by_cases l : w < G.size; exacts [by rw [getElem!_pos _ _ (by simpa using l), Array.getElem_replicate], get_ge (by simpa using l)]⟩)
theorem Sup.expand (h : Sup s o) (w) : Sup (G.expandS a s w) (G.expand al o w) := by
  unfold expandS Prog.expand; dsimp only; split
  · exact h
  refine .fold (fun _ _ _ _ h => ?_) (.fold (fun _ _ _ _ h => h.add _ _) (.fold (fun _ _ _ _ h => h.add _ _) ((h.off w).on _ _)))
  split_ifs; exacts [h.add _ _, h.add _ _, h.on _ _]
theorem Sup.take1 (c) (S : ℕ → Prop) : ∀ (l : List (ℕ × Bool)) {s o t}, Sup s o → (∀ z ∈ t, S z.1) → (∀ z ∈ l, S (if z.2 then G.pr[z.1]!.1 else G.pr[z.1]!.2)) →
    Sup (l.foldl (G.takeS a c) s) (G.take1 al c l o t).1 ∧ ∀ z ∈ (G.take1 al c l o t).2, S z.1
  | [], _, _, _, h, x, _ => ⟨h, x⟩
  | z :: l, _, _, _, h, x, y => by
    rw [Prog.take1, List.foldl_cons, takeS]
    by_cases e : (al.at (if z.2 then G.pr[z.1]!.2 else G.pr[z.1]!.1)).1 = c
    · rw [if_pos e, if_pos e]; exact Sup.take1 c S l (h.off _) (List.forall_mem_cons.2 ⟨y z (.head _), x⟩) fun w m => y w (.tail _ m)
    · rw [if_neg e, if_neg e]; exact Sup.take1 c S l h x fun w m => y w (.tail _ m)
def Tin (S : ℕ → Prop) (T : Tk) : Prop := ∀ e ∈ T, S e.1 ∧ ∀ z ∈ e.2, S z.1
theorem Sup.take (S : ℕ → Prop) : ∀ (l : List Ent) {s o t}, Sup s o → Tin S t → (∀ i ∈ G.tg l, S i) → let r := G.take al l o t
    Sup (l.foldl (fun s e => e.ts.foldl (G.takeS a e.c) s) s) r.1 ∧ Tin S r.2 ∧ r.2.size = t.size + l.length
  | [], _, _, _, h, x, _ => ⟨h, x, rfl⟩
  | e :: l, _, _, t, h, x, y => by
    simp only [tg, List.flatMap_cons, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map] at y
    have k := Sup.take1 (G := G) (al := al) e.c S e.ts (t := []) h nofun y.1.2
    have := Sup.take S l (t := t.push (e.c, _)) k.1 (fun z m => (Array.mem_push.1 m).elim (x z) fun q => q ▸ ⟨y.1.1, k.2⟩) y.2
    exact ⟨this.1, this.2.1, this.2.2.trans (by simp; omega)⟩
theorem Sup.give (h : Sup s o) {T} (t : Tin (On s) T) (A B off) : Sup s (give A B off T o) := .fold1 (fun _ j m h => by
  have := t _ (Array.getElem_mem (List.mem_range.1 m))
  rw [← getElem!_pos T j (List.mem_range.1 m)] at this
  exact .fold1 (fun _ z m h => h.keep (this.2 z m) _) (h.keep this.1 _)) h
theorem alias_fst (G : Prog) (w w' : Array V) (i : ℕ) : ((G.alias (some w)).at i).1 = ((G.alias (some w')).at i).1 := by
  have k : ∀ {x y : Al}, x.map (·.1) = y.map (·.1) → ∀ u, (x.at u).1 = (y.at u).1 := fun {x y} e u => by
    have := congrArg (·[u]?) e
    simp only [Array.getElem?_map] at this
    simp only [Al.at, Array.getD_eq_getD_getElem?]
    cases hx : x[u]? <;> cases hy : y[u]? <;> simp_all
  refine k ?_ i
  unfold Prog.alias pass
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  refine List.foldl_rel (r := fun x y : Al => x.map (·.1) = y.map (·.1)) rfl fun q _ x y e => ?_
  have z : x.size = y.size := by simpa using congrArg Array.size e
  rw [Array.map_push, Array.map_push, e]
  congr 1
  simp only [k e, z]
  split_ifs <;> try rfl
  split <;> (try split_ifs) <;> rfl
end
end ByteValidator.SealFront
