import Proof.InnerCodes
/-! One level of Reads; the three levels. -/
open Finset Classical
set_option linter.deprecated false
namespace ReadStatement.InnerProofs
open TowerProofs TowerProofs.HiddenFolds TowerField LedgerRules.BackendDecider RecursiveVerifier.ProductDecider
local notation "ψ" => RecursiveVerifier.ProductDecider.φ
variable {L : InnerProofs.Lv} {l R : ℕ} (z : Ok L l R)
include z
theorem pass_iff {e g q} {s : List U} {t : List K} (x : q < L.n) (w : ∀ j < L.w, t.getD j 0 = (s.getD (wix j) 0).toBitVec) : L.pass l e g q (s.getD · 0) ↔ Tags L q s ∧ (cmb XP L.k fun i => ψ (g i)).eval (ptE q) = fF (e.map ψ) (dcl L l t) 0 := by
  rw [Lv.pass, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, ← ev3 (x.trans_le z.1.1) (by have := z.1; omega), ← funext (dec_eq z w), ← fold_eq]
  exact and_congr (forall₂_congr fun _ _ => decide_eq_true_iff) ⟨congrArg _, RecursiveGate.φ_inj⟩
theorem level {f C d h T} (o : Opens L f C d h T) {e : List F} {g F} {g' : ℕ → LedgerRules.BackendDecider.F} (b : Bk L R (fun q => (T q).map (dcl L l)) (e.map ψ) g F) (hg : ∀ i < L.k, ψ (g' i) = g i) : ∃ v, Reps L l v F ∧ ∀ S, S =
    {x : ℕ × List U | x.1 < L.n ∧ ∃ s, Col f C d (L.rs.route x.1) s ∧ L.pass l e g' x.1 ((h ++ s).getD · 0) ∧ x.2 = (List.range L.w).map fun j => (h ++ s).getD (wix j) 0} → L.a ≤ S.encard ∧ ∀ v', v'.length = L.w * L.k ∧ (∀ x ∈ S, (L.code l).at v' x.1 = x.2) ↔ v' = v := by
  obtain ⟨I, c, i, s, p⟩ := b
  obtain ⟨v, n, r, a⟩ := tab_ex z (T := T) c (fun x m u => by simpa [u] using (i x).1 m) s fun x m t u => p x m _ (congrArg (Option.map _) u)
  have ps : ∀ (x : Fin L.n) s t, T x = some t → (∀ j < L.w, t.getD j 0 = ((h ++ s).getD (wix j) 0).toBitVec) → (L.pass l e g' x ((h ++ s).getD · 0) ↔ Tags L x (h ++ s) ∧ x ∈ I) := fun x s t u w => by
    simp only [pass_iff z x.2 w, i, u, Option.map_some, Option.some.injEq, exists_eq_left', cmb_ev]; rw [sum_congr rfl fun j m => by rw [hg j (mem_range.1 m)]]
  refine ⟨v, r, fun S e => ?_⟩
  have := rs_one z.1 on_ix (rt := L.rs.route) (dc := L.rs.dec) (S := S) (v := v.map (co l)) c (fun x m => by
      obtain ⟨_, u, -⟩ := (i x).1 m; obtain ⟨t, u, -⟩ := Option.map_eq_some_iff.1 u; obtain ⟨s, y, k⟩ := (o x x.2).2 t u; obtain ⟨t, u, w⟩ := (o x x.2).1 s y k
      subst e; exact ⟨_, x.2, s, y, (ps x s t u w).2 ⟨k, m⟩, rfl⟩) ((List.length_map _).trans n) (by
      subst e; rintro ⟨q, _⟩ ⟨x, s, y, k, rfl⟩; obtain ⟨t, u, w⟩ := (o q x).1 s y fun t m => of_decide_eq_true (List.all_eq_true.1 (Bool.and_eq_true_iff.1 k).1 t m)
      refine (at_iff z.1 x).2 fun j n => ?_
      simp only [co_get]; rw [eu, ← w j n]; exact a ⟨q, x⟩ ((ps ⟨q, x⟩ s t u w).1 k).2 t u j n)
  exact ⟨this.1, fun v' => by simp only [at_co]; rw [← (List.map_injective_iff.2 (co_inj l)).eq_iff, ← this.2, List.length_map]; rfl⟩
omit z
/-- ctx holds 7, 4, 4 coins and the last message; three steps back give Reads -/
theorem reads {V : Validator} {X : ℕ → InnerProofs.Lv} {f C} {s : Shown} (c : V.code s.kind = code X) (p : V.pass s = pass X s) (z : ∀ l < 3, Ok (X l) l (if l = 0 then 7 else 4)) (n : ∀ l < 2, (X (l + 1)).k = 2 ^ (X (l + 1)).m ∧ 3 * (X l).k = (X (l + 1)).k * (X (l + 1)).w)
    {d : ℕ → W} {T : ℕ → ℕ → Option (List K)} (o : ∀ l < 3, ∃ h, Col f C (d l) [[]] h ∧ Opens (X l) f C (d l) h (T l)) {G : ℕ → ℕ → FF} : let e := fun i => ψ (f3 (s.ctx.getD · 0) i); (∀ i < (X 2).k, e (15 + i) = G 3 i) →
    (∀ l < 3, Bk (X l) (if l = 0 then 7 else 4) (fun q => (T l q).map (dcl (X l) l)) ((List.range' (if l = 0 then 0 else 3 + 4 * l) (if l = 0 then 7 else 4)).map e) (G (l + 1)) (G l)) →
    ∃ v, Reads V f C s [d 0, d 1, d 2] 0 v ∧ Reps (X 0) 0 v (G 0) := fun g b => by
  have ar : ∀ y : List U, (fun i => y.toArray.getD i 0) = (y.getD · 0) := fun y => funext fun i => by simp
  have st : ∀ l < 3, ∀ ds w, Reads V f C s ds (l + 1) w → (l < 2 → Reps (X (l + 1)) (l + 1) w (G (l + 1))) → ∃ v, Reads V f C s (d l :: ds) l v ∧ Reps (X l) l v (G l) := fun l u ds w r k => by
    obtain ⟨h, y, o⟩ := o l u; have b := b l u; erw [show List.map _ _ = List.map ψ (List.map (f3 (s.ctx.getD · 0)) _) from List.map_map.symm] at b
    obtain ⟨v, a, b⟩ := level (z l u) o b (g' := if l = 2 then fun i => f3 (s.ctx.getD · 0) (15 + i) else (X (l + 1)).el (w.getD · 0)) fun i m => by
      split; subst l; exact g i m
      have n := n l (by omega); have := k (by omega) i; rw [if_neg (by omega), ← n.1] at this; have p : 0 < (X (l + 1)).k := n.1 ▸ Nat.two_pow_pos _
      exact this (Nat.mod_lt _ p) (Nat.lt_of_mul_lt_mul_left (a := (X (l + 1)).k) (by have := Nat.mul_div_le i (X (l + 1)).k; nlinarith))
    refine ⟨v, ?_, a⟩; rw [Reads, c, p, code, if_pos u]; simp only [pass, ar]
    exact ⟨w, h, r, (congrArg (fun r => Col f C _ (pre r) h) (if_neg (lt_irrefl (X l).n))).mpr y, b _ rfl⟩
  obtain ⟨v, a, b⟩ := st 2 (by omega) [] [] rfl (by omega); obtain ⟨v, a, b⟩ := st 1 (by omega) _ v a fun _ => b; exact st 0 (by omega) _ v a fun _ => b
def Tg (u : Call) (t : K × Bool) : Prop := u.t = ⟨t.1⟩ ∧ u.lf = 0x1b00000040
theorem raw_hd {h : List U} (n : h.length = 14) {a : List Call} (b) {i j u} (e : a[i]? = some u) (l : j < 14) : (h ++ raw (a ++ b)).getD (14 * i + (14 + j)) 0 = (raw [u]).getD j 0 := by
  rw [List.getD_append_right _ _ _ _ (by omega), ← raw_at l (a ++ b) i u (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e])]; congr 1; omega
theorem tags_iff {h : List U} (n : h.length = 14) {q} {a : List Call} (b) (e : a.length = (L.rt q).length) : Tags L q (h ++ raw (a ++ b)) ↔ List.Forall₂ Tg a (L.rt q).reverse := by
  rw [Tags, List.forall₂_iff_get, List.forall_mem_zipIdx', and_iff_right (by simpa)]
  refine forall_congr' fun i => ⟨fun x y z => ?_, fun x z => ?_⟩
  · have := x z; rwa [raw_hd (j := 0) n b (List.getElem?_eq_getElem y) (by omega), raw_hd (j := 1) n b (List.getElem?_eq_getElem y) (by omega)] at this
  · have y : i < a.length := by simpa [e] using z
    rw [raw_hd (j := 0) n b (List.getElem?_eq_getElem y) (by omega), raw_hd (j := 1) n b (List.getElem?_eq_getElem y) (by omega)]; exact x y z
noncomputable def t3 : List K → List FF | a :: b :: c :: l => iF ⟨a, b, c⟩ :: t3 l | _ => []
theorem t3_eq (s : ℕ → U) : ∀ n o (x : List K), x.length = 3 * n → (∀ i < 3 * n, (s (3 * o + i)).toBitVec = x.getD i 0) → t3 x = (List.range' o n).map fun i => ψ (f3 s i)
  | 0, _, [], _, _ => rfl
  | n + 1, o, a :: b :: c :: x, l, h => by
    rw [t3, t3_eq s n (o + 1) x (by simpa [Nat.mul_succ] using l) fun i u => (congrArg (s · |>.toBitVec) (by omega)).trans (h (i + 3) (by omega))]
    exact congrArg (iF · :: _) (by rw [LedgerRules.BackendDecider.F.t, f3, show (s (3 * o)).toBitVec = a from h 0 (by omega), h 1 (by omega), h 2 (by omega)]; rfl)
end ReadStatement.InnerProofs
