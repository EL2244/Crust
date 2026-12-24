import TowerProofs.PlainSealProgram
import TowerProofs.KeccakFollows
/-! Programs on values: their trees, runs and round errors; halvings; plain Keccak layers; permuted variables. -/
open Finset
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier.VP
open IP IndexMaps
attribute [local irreducible] instFintypeQ
variable {Msg Cell α β γ : Type} [Fintype Cell] (dK : Msg → ℕ → Q) (s : Src Q Cell)
def ip : VP α → IP Msg Cell α
  | ret a => .ret a | rej => .rej
  | rcv n k => .send (2 * n) fun m => ip (k fun i => if i < n then dK m i else 0)
  | ch g k => chal (s.ch g) fun x => ip (k x)
  | chv n k => chal (s.chv 0 n) fun x => ip (k x)
theorem run_ip {C : Cx Msg Cell} {X Z} {k : α → IOP Msg Cell Msg γ} {r a b} (h : C.Run (k a) r b) : ∀ (p : VP α) l o v, (∀ i < len l, Z (o + i) = C.ρ (v + i)) → run Z p l o = some a →
    C.Run ((ip C.dK (C.c.src X) p).andThen k) (ins X l v ++ r) b := fun p => by
  have nx : ∀ {g n l o v}, (∀ i < len ((g, n) :: l), Z (o + i) = C.ρ (v + i)) → (∀ i < n, Z (o + i) = C.ρ (v + i)) ∧ ∀ i < len l, Z (o + n + i) = C.ρ (v + n + i) := fun z =>
    ⟨fun i u => z i (by simp [len]; omega), fun i u => by rw [add_assoc, add_assoc]; exact z _ (by simp [len] at u ⊢; omega)⟩
  induction p with
  | ret => rintro (_ | _) _ _ _ ⟨⟩; exact h
  | rej => rintro (_ | _) _ _ _ ⟨⟩
  | rcv n _ ih =>
    rintro (_ | _) o v z e; cases e
    obtain ⟨rfl, e'⟩ := Option.ite_none_right_eq_some.1 e
    refine .snd ?_; dsimp only
    rw [show (fun i => if i < n then C.dK (C.enc (C.vals v n)) i else 0) = fun i => if i < n then Z (o + i) else 0 from funext fun i => by split <;> simp [C.dec, Cx.vals, (nx z).1, *]]
    exact ih _ _ _ _ (nx z).2 e'
  | ch g _ ih =>
    rintro (_ | _) o v z e; cases e
    obtain ⟨rfl, e'⟩ := Option.ite_none_right_eq_some.1 e
    exact .nonce (.coin fun y t w => by simp only [Coin.src, Coin.rd, if_pos t]; rw [w 0 one_pos, ← (nx z).1 0 one_pos]; exact ih _ _ _ _ (nx z).2 e')
  | chv n _ ih =>
    rintro (_ | _) o v z e; cases e
    obtain ⟨rfl, e'⟩ := Option.ite_none_right_eq_some.1 e
    exact .nonce (.coin fun y t w => by simp only [Coin.src, Coin.rd, if_pos t, zero_ne_one, if_false, w _ (Fin.isLt _), ← (nx z).1 _ (Fin.isLt _)]; exact ih _ _ _ _ (nx z).2 e')
theorem ip_bind (p : VP α) (f : α → VP β) : ip dK s (p.bind f) = (ip dK s p).bind fun a => ip dK s (f a) := by
  induction p <;> simp only [bind, ip, IP.bind, chal, *] <;> congr <;> funext _ <;> congr <;> funext _ <;> split <;> rfl
theorem gd_mk (n f i) : gd (tb n f) i = if i < n then f i else 0 := by unfold gd tb; split <;> simp [*]
theorem ls_eq (l : List α) (f) : ls l f = (l.map f).sum := by rw [List.sum_eq_foldl, List.foldl_map]; rfl
theorem sm_eq (n f) : sm n f = ∑ i ∈ range n, f i := ls_eq _ _
theorem acc_dot {n} (F : ℕ → Q) (l : List (ℕ × Q)) (h : ∀ x ∈ l, x.1 < n) : ∑ i ∈ range n, gd (acc n l) i * F i = (l.map fun x => x.2 * F x.1).sum := by
  have : ∀ a : Array Q, a.size = n → ∑ i ∈ range n, gd (l.foldl (fun a x => a.modify x.1 (· + x.2)) a) i * F i = ∑ i ∈ range n, gd a i * F i + (l.map fun x => x.2 * F x.1).sum := by
    induction l with
    | nil => simp
    | cons x l ih =>
      intro a e
      rw [List.foldl_cons, ih (fun y m => h y (.tail _ m)) _ (by simpa), List.map_cons, List.sum_cons, ← add_assoc,
        sum_congr rfl (g := fun i => gd a i * F i + if x.1 = i then x.2 * F i else 0) fun i m => by have := mem_range.mp m; simp only [gd, Array.getD_eq_getD_getElem?, Array.getElem?_modify]; split <;> simp [*, add_mul], sum_add_distrib]
      simp [h x (.head _)]
  rw [acc, this _ (by simp), sum_eq_zero fun i m => by simp [gd, mem_range.mp m], zero_add]
theorem eqA_ok : ∀ r : List Q, (eqA r).size = 2 ^ r.length ∧ ∀ i, gd (eqA r) i = eqT r i
  | [] => ⟨rfl, fun i => by cases i <;> simp [eqA, gd, eqT]⟩
  | x :: r => have ⟨a, b⟩ := eqA_ok r; ⟨by simp [eqA, tb, a, pow_succ'], fun i => by
      rw [eqA, gd_mk, b, a]; split
      · simp [eqT, CharTwo.sub_eq_add]
      · exact (eqT_big _ _ (by rw [List.length_cons, pow_succ']; omega)).symm⟩
theorem gd_eq (r i) : gd (eqA r) i = eqT r i := (eqA_ok r).2 i
theorem prd_eq (j) : ∀ a b : List Q, prd j a b = ee j a b
  | [], _ => by simp [prd, ee, eqP, tenE]
  | _ :: _, [] => by simp [prd, ee, eqP, tenE]
  | x :: a, y :: b => by rw [prd, prd_eq j a b, Cx.sq_eq]; simp only [ee, eqP, List.map_cons, tenE, add_pow_char_pow, one_pow]; congr 1; linear_combination -(x ^ 2 ^ j * y) * two0 (K := Q)
theorem gath_bit (m) : ∀ (τ : List ℕ), gath τ m < 2 ^ τ.length ∧ (∀ i (h : i < τ.length), (gath τ m).testBit i = m.testBit τ[i]) ∧
    ∀ P : List Q, eqT (pick 0 P τ) (gath τ m) = (τ.map fun t => if m.testBit t then P.getD t 0 else 1 - P.getD t 0).prod
  | [] => ⟨one_pos, nofun, fun _ => rfl⟩
  | t :: τ => by
    obtain ⟨a, b, c⟩ := gath_bit m τ
    have e : gath (t :: τ) m = (m.testBit t).toNat + 2 * gath τ m := rfl
    have := (m.testBit t).toNat_le
    refine ⟨by rw [List.length_cons, pow_succ]; omega, fun i h => ?_, fun P => ?_⟩
    · cases i with
      | zero => rw [e]; cases h : m.testBit t <;> simp [h, Nat.add_mod]
      | succ i => rw [Nat.testBit_succ, show gath (t :: τ) m / 2 = gath τ m by omega]; exact b i _
    · rw [List.map_cons, List.prod_cons, ← c, pick, List.map_cons, eqT, show gath (t :: τ) m / 2 = gath τ m by omega, e]; cases m.testBit t <;> simp [pick, Nat.add_mod]
theorem pick_id (P : List Q) : pick 0 P (List.range P.length) = P := List.ext_getElem (by simp [pick]) fun i a b => by simp [pick, b]
theorem sum_gath {τ n} (h : τ.Perm (List.range n)) (F : ℕ → Q) : ∑ m ∈ range (2 ^ n), F (gath τ m) = ∑ m ∈ range (2 ^ n), F m := by
  have l : τ.length = n := by simpa using h.length_eq
  have inj : ∀ a ∈ range (2 ^ n), ∀ b ∈ range (2 ^ n), gath τ a = gath τ b → a = b := fun a x b y e => Nat.eq_of_testBit_eq fun i => by
    by_cases u : i < n
    · obtain ⟨j, v, rfl⟩ := List.getElem_of_mem (h.mem_iff.mpr (List.mem_range.mpr u)); rw [← (gath_bit a τ).2.1, e, (gath_bit b τ).2.1]
    · have := Nat.pow_le_pow_right two_pos (not_lt.mp u); rw [Nat.testBit_lt_two_pow ((mem_range.mp x).trans_le this), Nat.testBit_lt_two_pow ((mem_range.mp y).trans_le this)]
  have mp : ∀ a ∈ range (2 ^ n), gath τ a ∈ range (2 ^ n) := fun a _ => mem_range.mpr (l ▸ (gath_bit a τ).1)
  exact sum_bij (fun a _ => gath τ a) mp inj (fun b m => (surj_on_of_inj_on_of_card_le _ mp (fun a b x y => inj a x b y) le_rfl b m).imp fun _ ⟨x, y⟩ => ⟨x, y.symm⟩) fun _ _ => rfl
/-- rounds in any order -/
theorem mle_perm {τ} {P : List Q} (h : τ.Perm (List.range P.length)) (X) : mle P (fun m => X (gath τ m)) = mle (pick 0 P τ) X := by
  rw [mle_eq, mle_eq, show (pick 0 P τ).length = P.length by simpa [pick] using h.length_eq, TowerProofs.ip, TowerProofs.ip, ← sum_gath h fun m => _ * X m]
  refine sum_congr rfl fun a m => ?_
  have g := gath_bit a (List.range P.length)
  rw [(gath_bit a τ).2.2, (h.map _).prod_eq, ← g.2.2, pick_id, show gath (List.range P.length) a = a from Nat.eq_of_testBit_eq fun i => by
    by_cases u : i < P.length
    · rw [g.2.1 i (by simpa), List.getElem_range]
    · have := Nat.pow_le_pow_right two_pos (not_lt.mp u); rw [Nat.testBit_lt_two_pow ((mem_range.mp m).trans_le this), Nat.testBit_lt_two_pow (g.1.trans_le (by simpa using this))]]
theorem mle_sum {ι : Type} (r : List Q) (T : Finset ι) (c : ι → Q) (F : ι → ℕ → Q) : mle r (fun j => ∑ i ∈ T, c i * F i j) = ∑ i ∈ T, c i * mle r (F i) := folds_sum ..
theorem mle_app (a b : List Q) (F) : mle (a ++ b) F = mle b fun y => mle a fun x => F (x + 2 ^ a.length * y) := by rw [mle, folds_append]; congr; funext y; rw [folds_eq, mle_eq]; rfl
variable {ε : ℝ} {s} (hs : s.OK ε)
theorem sb {φ : α → Prop} {ψ} {p : VP α} {f : α → VP β} (a : Safe ε φ (ip dK s p)) (h : ∀ a, φ a → Safe ε ψ (ip dK s (f a))) : Safe ε ψ (ip dK s (p.bind f)) := ip_bind dK s p f ▸ a.bind h
include hs
theorem crds_safe {ι} {c : List Q} {F : (ι → Q) → Q} {t} (hF : ∀ f : ι → Q → Q, (∀ m, Deg 1 (f m)) → Deg 2 fun x => F fun m => f m x) : ∀ l rs v, c.drop rs.length = l → rs.length ≤ c.length → v ≠ eqv c F t l.length rs →
    Safe ε (fun o => o.1.length = c.length ∧ o.2 ≠ F fun m => mle o.1 (t m)) (ip dK s (crds l rs v))
  | [], rs, v, e, u, n => have l := u.antisymm (List.drop_eq_nil_iff.mp e); ⟨l, eqv_end F t l ▸ n⟩
  | a :: l, rs, v, e, _, n => fun m => by
    have u : rs.length < c.length := by by_contra x; rw [List.drop_eq_nil_of_le (not_lt.mp x)] at e; cases e
    rw [TowerProofs.Lv.drop_cons u] at e; cases e
    exact safe_chal (hs.d 1 (a := (2 : ℕ))) _ (eq_step hF u ((Deg.const _).add (Deg.id.mul (Deg.lin _ _))) (by simp only [Nat.ofNat_pos, Nat.one_lt_ofNat, if_true]; linear_combination (c.getD rs.length 0 * (dK m 0 + dK m 1)) * two0 (K := Q)) n)
      fun x y => crds_safe hF _ _ _ (by simp) (by simpa) y
theorem qrs_safe {ι : Type} (T : Finset ι) (A B : ι → ℕ → Q) : ∀ n rs v, v ≠ ∑ k ∈ T, TowerProofs.ip n (folds rs (A k)) (folds rs (B k)) →
    Safe ε (fun o => o.1.length = rs.length + n ∧ o.2 ≠ ∑ k ∈ T, mle o.1 (A k) * mle o.1 (B k)) (ip dK s (qrs n rs v))
  | 0, _, _, h => ⟨rfl, by simpa [TowerProofs.ip, mle] using h⟩
  | n + 1, rs, v, h => fun m => safe_chal (hs.d 1) _ (quad_pr (t := fun x => ∑ k ∈ T, TowerProofs.ip n (fold x (folds rs (A k))) (fold x (folds rs (B k)))) (v := v) (Deg.sum _ fun _ _ => ip_deg _ _ _)
      (by simpa only [ip_succ n, sum_add_distrib] using h) (dK m 0) (dK m 1)) fun x y => (qrs_safe T A B n _ _ (by simpa [quad, Cx.tw, CharTwo.sub_eq_add] using y)).mono fun o z => ⟨by have := z.1; simp at this; omega, z.2⟩
theorem halv_safe : ∀ n e v (a b : ℕ → Q) L, 0 < e → e ≤ 2 ^ n → v ≠ ∑ i ∈ range e, a i * b i + L →
    Safe ε (fun o => o.1 ≠ ∑ i ∈ range e, gd o.2.2.1 i * a i + ∑ i ∈ range e, gd o.2.2.2 i * b i + o.2.1 * L) (ip dK s (halv n e v))
  | 0, e, v, a, b, L, p, q, h => fun m => by
    obtain rfl : e = 1 := by omega
    refine safe_chal (hs.d 0) _ (pow_ne (n := 2) (a := ([v, dK m 0].getD · 0)) (b := ([dK m 0 * b 0 + L, a 0].getD · 0)) (m := 1) ?_ (by norm_num)) fun r n e => n ?_
    · by_contra n; push Not at n
      exact h (by rw [sum_range_one]; exact (n 0 (by norm_num)).trans (congrArg (· * _ + _) (n 1 (by norm_num))))
    · simp [gd, sum_range_succ] at e ⊢; linear_combination e
  | n + 1, e, v, a, b, L, p, q, h => fun m => by
    have sp : ∀ G : ℕ → Q, ∑ i ∈ range e, G i = ∑ i ∈ range ((e + 1) / 2), (G i + if (e + 1) / 2 + i < e then G ((e + 1) / 2 + i) else 0) := fun G => by
      rw [sum_add_distrib, ← sum_filter, show (range ((e + 1) / 2)).filter (fun i => (e + 1) / 2 + i < e) = range (e / 2) by ext; simp; omega, ← sum_range_add]; congr 2; omega
    dsimp only; generalize hh : (e + 1) / 2 = u at sp ⊢
    refine safe_chal (hs.d 1) _ (pow_ne (n := 3) (a := ([dK m 0, v, dK m 1].getD · 0)) (b := ([∑ i ∈ range u, a i * if u + i < e then b (u + i) else 0, ∑ i ∈ range e, a i * b i + L,
      ∑ i ∈ range u, (if u + i < e then a (u + i) else 0) * b i].getD · 0)) (m := 2) ⟨1, by norm_num, h⟩ (by norm_num)) fun x y =>
      sb dK (halv_safe n u _ (fun i => a i + x * if u + i < e then a (u + i) else 0) (fun i => (if u + i < e then b (u + i) else 0) + x * b i) (x * L) (by omega) (by omega) fun z => y ?_) fun o z t => z (t.trans ?_)
    · simp only [sum_range_succ _ 2, sum_range_succ _ 1, sum_range_one, List.getD_cons_succ, List.getD_cons_zero, Nat.ofNat_pos, Nat.one_lt_ofNat, if_true] at z ⊢
      rw [sp]; rw [sum_congr rfl (g := fun i => a i * (if u + i < e then b (u + i) else 0) + x * (a i * b i + if u + i < e then a (u + i) * b (u + i) else 0) + x ^ 2 * ((if u + i < e then a (u + i) else 0) * b i)) fun i _ => by split <;> ring,
        sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at z
      linear_combination z
    · simp only [gd_mk, mul_assoc o.2.1]; rw [sp, sp]
      congr 2 <;> exact sum_congr rfl fun i m => by have := mem_range.mp m; rw [if_pos (show i < e by omega), if_pos this]; split <;> simp <;> ring
theorem layers_safe {pre n} {X : ℕ → ℕ → ℕ → Q} {lv : ℕ → Q} (hp : ∀ c, c.length = n → pre c = mle c lv) : ∀ l, (∀ k < l, ∀ I, ∀ x < 1600, let B := fun x => ((src x).map (X k I)).sum
      X (k + 1) I x = B x + (B (nb 1 x) + 1) * B (nb 2 x) + if x < 64 ∧ (KeccakPerm.RC.getD k 0).testBit x then lv I else 0) → ∀ c U v, c.length = n → v ≠ mle c (fun I => ∑ x ∈ range 1600, gd U x * X l I x) →
    Safe ε (fun o => o.1.length = n ∧ o.2.2 ≠ mle o.1 fun I => ∑ x ∈ range 1600, gd o.2.1 x * X 0 I x) (ip dK s (layers pre l c U v))
  | 0, _, _, _, _, e, h => ⟨e, h⟩
  | l + 1, hX, c, U, v, e, h => by
    have cv : ∀ x < 1600, (cE x < 960 ∧ cR x < 1600 ∧ nb 2 x < 1600 ∧ (x < 960 → cL x < 1600) ∧ (cL (cE x) = nb 1 x ∧ cR x = nb 2 x ∨ cL (cE x) = nb 2 x ∧ cR x = nb 1 x)) ∧ ∀ y ∈ src x, y < 1600 := by decide +kernel
    refine sb dK (crds_safe dK hs (c := c) (F := fun f => ∑ x ∈ range 1600, gd U x * (f x + (f (nb 1 x) + 1) * f (nb 2 x))) (t := fun x I => ((src x).map (X l I)).sum)
      (fun f a => Deg.sum _ fun x _ => Deg.cmul _ (((a _).le one_le_two).add (((a _).add (Deg.const _)).mul (a _)))) c [] _ rfl (Nat.zero_le _) fun z => h ?_) fun p y => ?_
    · rw [mle_congr (g := fun I => 1 * (∑ x ∈ range 1600, gd U x * (((src x).map (X l I)).sum + (((src (nb 1 x)).map (X l I)).sum + 1) * ((src (nb 2 x)).map (X l I)).sum)) +
        (sm 64 fun z => if (KeccakPerm.RC.getD l 0).testBit z then gd U z else 0) * lv I) fun I _ => by
          rw [sum_congr rfl fun x m => by rw [hX l l.lt_succ_self I x (mem_range.mp m), mul_add], sum_add_distrib, one_mul, sm_eq, sum_mul]
          exact congrArg _ ((sum_subset (range_mono (show 64 ≤ 1600 by omega)) fun x _ m => by rw [if_neg fun c => m (mem_range.mpr c.1), mul_zero]).symm.trans (sum_congr rfl fun x m => by simp only [mem_range.mp m, true_and, mul_ite, ite_mul, mul_zero, zero_mul])), mle_lin, ← hp c e, mle_eq]
      simp only [eqv, List.length_nil, List.drop_zero, folds_nil] at z
      rw [TowerProofs.ip, ← z]; linear_combination -(sm 64 _ * pre c) * two0 (K := Q)
    have y2 := y.2
    have bt : ∀ x, mle p.1 (fun I => ((src x).map (X l I)).sum) = ((src x).map fun y => mle p.1 (X l · y)).sum := fun x => Vk.mle_ls p.1 (fun y I => X l I y) _
    generalize hb : (fun x => mle p.1 fun I => ((src x).map (X l I)).sum) = b at y2
    have fb : ∀ G : ℕ → Q, ∑ i ∈ range 960, G i * ∑ x ∈ range 1600, (if cE x = i then gd U x * b (cR x) else 0) = ∑ x ∈ range 1600, G (cE x) * (gd U x * b (cR x)) := fun G => by
      simp only [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun x m => by simp [(cv x (mem_range.mp m)).1.1]
    refine sb dK (halv_safe dK hs 10 960 _ (fun i => b (cL i)) (fun i => ∑ x ∈ range 1600, if cE x = i then gd U x * b (cR x) else 0) (∑ x ∈ range 1600, gd U x * (b x + b (nb 2 x))) (by norm_num) (by norm_num) fun z => y2 (z.trans ?_))
      fun o z => layers_safe hp l (fun k m => hX k (by omega)) _ _ _ (y.1.trans e) fun t => z (t.trans ?_)
    · rw [fb, ← sum_add_distrib]; exact sum_congr rfl fun x m => by rcases (cv x (mem_range.mp m)).1.2.2.2.2 with u | u <;> rw [u.1, u.2] <;> ring
    · rw [mle_sum, back1, acc_dot _ _ (by simp only [List.forall_mem_flatMap, List.forall_mem_map, List.mem_range]; exact fun x m => (cv x m).2), List.map_flatMap, ReferenceVerifier.WeightExact.sum_fm]
      simp only [List.map_map, Function.comp_def, List.sum_map_mul_left, ← bt, show ∀ x, (mle p.1 fun I => ((src x).map (X l I)).sum) = b x from congrFun hb]
      refine (Cx.sum_R 1600 _).trans ?_
      rw [acc_dot _ _ (by
        simp only [List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map, List.mem_range, R, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨fun x m => (cv x (by omega)).1.2.2.2.1 m, fun x m => ⟨(cv x m).1.2.1, m, (cv x m).1.2.2.1⟩⟩), List.map_append, List.sum_append, List.map_flatMap, ReferenceVerifier.WeightExact.sum_fm, fb, mul_sum, add_assoc, ← sum_add_distrib, List.map_map]
      exact congrArg₂ _ rfl ((Cx.sum_R 1600 _).trans (sum_congr rfl fun x _ => by simp; ring))
#print axioms layers_safe
#print axioms run_ip
end TowerProofs.ReferenceVerifier.VP
