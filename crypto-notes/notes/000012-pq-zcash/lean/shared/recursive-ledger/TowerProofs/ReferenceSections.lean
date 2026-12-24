import TowerProofs.ReferenceTerms
/-! Sections before the PCS. Each evaluator value is a hypothesis (structures HP, HT, HK). -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open IP Fmt
attribute [local irreducible] instFintypeQ
theorem G.assoc {α β γ} (m : G α) (f : α → G β) (h : β → G γ) : m >>= f >>= h = m >>= fun a => f a >>= h := funext fun _ => Prod.ext rfl (Prod.ext rfl (List.append_assoc ..))
namespace Cx
variable {Msg Cell γ : Type} [Fintype Cell] {C : Cx Msg Cell} {f : Fmt}
local notation "S0" => C.c.src f.X
theorem Tr.map {α β σ τ} {R : α → β → Prop} {R' : σ → τ → Prop} {m p} {φ : α → σ} {ψ : β → τ} (h : C.Tr γ m p R) (g : ∀ a b, R a b → R' (φ a) (ψ b)) : C.Tr γ (φ <$> m) (p.bind fun b => .ret (ψ b)) R' :=
  h.bind fun a b r => tr_ret (g a b r)
theorem _root_.TowerProofs.ReferenceVerifier.G.pure_bind {α β} (a : α) (f : α → G β) : pure a >>= f = f a := rfl
theorem c2 {a b : Q} (h : a + b = 0) : b = a := (CharTwo.add_eq_zero.mp h).symm
theorem eqr_tr (c : LV) (n v) {u} (e : u = C.D v) : C.Tr γ (rep (fun i s => do let m ← rcv 2; let x ← f.ch 1; pure (s.1 ++ [x], dot [(g c i, g m 0 + g m 1), (x, g m 0), (fr x 1, g m 1)] s.2)) n 0 ([], v))
    (roundsL (1 + f.X + 64) ((S0).ch 1) (fun _ => 4) (fun rs v m r => v + (C.dl c).getD rs.length 0 * (C.dK m 0 + C.dK m 1) + r * (C.dK m 0 + r * C.dK m 1)) n [] u) (C.RR n) := by
  have := tr_rep (C := C) (γ := γ) (I := C.RR) (lab := 1 + f.X + 64) (len := fun _ => 4) (π := (S0).ch 1)
    (st := fun rs v m r => v + (C.dl c).getD rs.length 0 * (C.dK m 0 + C.dK m 1) + r * (C.dK m 0 + r * C.dK m 1))
    (F := fun i s => do let m ← rcv 2; let x ← f.ch 1; pure (s.1 ++ [x], dot [(g c i, g m 0 + g m 1), (x, g m 0), (fr x 1, g m 1)] s.2))
    (by rintro i a _ ⟨rfl, l⟩; exact tr_snd (n := 2) fun m _ => tr_ch fun r => tr_ret (rr_step l (by simp only [dK_enc, dl_len, l, ← D_g]; simp; ring))) n 0 ([], v) [] u ⟨e ▸ rfl, rfl⟩
  rwa [zero_add] at this
theorem PrePcsSections.assoc {α β δ} (p : IP Msg Cell α) (q : α → IP Msg Cell β) (k : β → IP Msg Cell δ) : (p.bind q).bind k = p.bind fun a => (q a).bind k := by
  induction p <;> simp only [IP.bind, *]
theorem check_bind {α β} (P : Prop) [Decidable P] (p : IP Msg Cell α) (q : α → IP Msg Cell β) : (check P p).bind q = check P (p.bind q) := by unfold check; split <;> rfl
theorem chal_bind {α β ζ} (lab) (π : Cell → Option ζ) (p : ζ → IP Msg Cell α) (q : α → IP Msg Cell β) : (chalL lab π p).bind q = chalL lab π fun z => (p z).bind q := by
  simp only [chalL, IP.bind]; congr; funext _; congr; funext y; cases π y <;> rfl
theorem RLs.snoc {n L o c x} (h : C.RLs f n L o) (k : C.RL f n c x) : C.RLs f (n + 1) (L ++ [c]) fun j => if j = n then x else o j := ⟨by simp [h.1], fun j c' e => by
  by_cases a : j < L.length
  · rw [List.getElem?_append_left a] at e; simp only [show j ≠ n by have := h.1; omega, if_false]; exact h.2 j c' e
  · have := (List.getElem?_eq_some_iff.mp e).1
    obtain rfl : j = n := by have := h.1; simp at *; omega
    rw [← h.1] at e; simp at e; simp only [if_true]; exact e ▸ k⟩
theorem RLs.one {c x} (k : C.RL f 0 c x) : C.RLs f 1 [c] fun _ => x := ⟨rfl, fun j c' e => by cases j <;> simp at e; exact e ▸ k⟩
theorem fin_tr {e} (h : C.HP f e) {l} (hl : l < 4) (al) {rho : LV} (n : rho.length = 9 + f.NT + 13) (v) {u z} (x : u = C.D v) :
    C.Tr γ (f.fin l v (FP (9 + f.NT) rho al [] []) (sl rho (3 + f.NT - f.gg) f.gg) (f.euP rho) (sl rho (3 + f.NT) 6 ++ rho.take 3))
      (pslotX C.dK S0 f.X IndexMaps.ns e l ((C.dl rho).take (9 + f.NT), (C.dl rho).drop (9 + f.NT), C.D al, z) u) (C.RL f l) :=
  (rounds_tr (IndexMaps.ns l) v x).bind (by rintro b _ ⟨rfl, k⟩; exact tr_ret (h.fin l hl al _ _ _ n k))
theorem plain_tr {e} (h : C.HP f e) : ∀ l < 4, ∀ c v, C.Tr γ (f.plain (l + 1) c v) (playersX C.dK S0 f.X (9 + f.NT) IndexMaps.ns e l (C.dl c) (C.D v)) (C.RLs f (l + 1)) := by
  intro l
  induction l with
  | zero =>
    intro hl c v
    rw [plain, playersX]
    simp only [pfrontX, PrePcsSections.assoc, IP.bind, check_bind, chal_bind, Nat.succ_ne_zero, if_false, if_true]
    refine (eqr_tr c _ v rfl).bind ?_
    rintro s _ ⟨rfl, n⟩
    refine tr_snd (n := 3) fun m _ => tr_ck (fun z => c2 (by simpa [dK_enc, add_assoc] using z)) (tr_ch fun al => ?_)
    exact (fin_tr h hl al n _ (by simp only [h.c 0 hl al _ n, dK_enc]; simp [FP, euP, NT]; ring)).bind fun _ _ y => tr_ret (.one y)
  | succ l ih =>
    intro hl c v
    rw [plain, playersX]
    simp only [pfrontX, PrePcsSections.assoc, IP.bind, check_bind, chal_bind, Nat.succ_ne_zero, if_false, if_true]
    refine (eqr_tr c _ v rfl).bind ?_
    rintro s _ ⟨rfl, n⟩
    refine tr_snd (n := 3) fun m _ => tr_ck (fun z => c2 (by simpa [dK_enc, add_assoc] using z)) (tr_ch fun al => ?_)
    refine tr_snd (n := 1) fun vw _ => (rounds_tr 13 _ (dK_enc _ _)).bind ?_
    rintro q _ ⟨rfl, k⟩
    refine tr_snd (n := 1) fun wv _ => tr_ck (fun z => c2 (by simp only [h.W _ hl l.succ_pos al _ _ n k, dK_enc]; simpa [FP, NT] using z)) ?_
    refine Tr.bind (R := C.RL f (l + 1)) ?_ fun _ _ y => ?_
    · refine fin_tr h hl al n _ ?_
      simp only [h.c _ hl al _ n, dK_enc]; simp [FP, euP, NT]; ring
    have := ih (by omega) (s.1.take (9 + f.NT) ++ q.1) (g wv 0)
    rw [dl, List.map_append, List.map_take, ← dK_enc] at this
    refine Tr.map (R := C.RLs f (l + 1)) ?_ fun _ _ z => z.snoc y
    exact this
theorem ofFn_w {o : LV} {w : ℕ → Q} {n} (a m) (l : o.length = n) (h : ∀ i < n, w i = C.D (g o i)) (k : a + m ≤ n) : (List.ofFn fun i : Fin m => w (a + i)) = C.dl (sl o a m) :=
  List.ext_getElem (by simp [dl, sl]; omega) fun i x y => by
    have : i < m := by simpa using x
    simp [dl, sl, h (a + i) (by omega), g, List.getD, List.getElem?_eq_getElem (show a + i < o.length by omega)]
theorem ofFn_0 {o : LV} {w : ℕ → Q} {n} (m) (l : o.length = n) (h : ∀ i < n, w i = C.D (g o i)) (k : m ≤ n) : (List.ofFn fun i : Fin m => w i) = (C.dl o).take m := by
  simpa [dl, sl] using ofFn_w 0 m l h (by omega)
theorem tail_tr {sb S e} (h : C.HT f sb S e) {v} {nu rp : LV} {kap κ u} (a : f.sp ≤ nu.length) (b : rp.length = f.gg) (k : ∀ rho : LV, rho.length = f.sp → κ (C.dl rho) = C.D (kap rho)) (x : u = C.D v) :
    C.Tr γ (f.tail v nu rp kap) (tailX C.dK S0 f.X f.sp (10 + lg f.nu) e ((C.dl nu).take f.sp) (C.dl rp) κ u) (C.RK f sb S) := by
  refine (cubs_tr _ v x).bind ?_
  rintro c _ ⟨rfl, n⟩
  refine tr_snd (n := 4) fun m l => tr_ck (fun z => c2 (by simp only [h.om _ _ a n, k _ n, dK_enc]; simpa [add_assoc] using z)) (tr_raw (b := 1 + f.X) (n := 2) (π := fun w (i : Fin 2) => w (if 1 = 1 then 2 - 1 - i else i)) fun o l2 w hw => ?_)
  have e : (List.ofFn fun i : Fin 2 => w (if 1 = 1 then 2 - 1 - i else i)) = (C.dl o).reverse := by
    obtain ⟨p, q, rfl⟩ := List.length_eq_two.mp l2; simp [hw, dl, g]
  rw [e]
  refine (rounds_tr _ _ ?_).bind (by rintro r _ ⟨rfl, y⟩; exact tr_ret (h.out _ _ _ _ _ l2 n y b))
  rw [D_ip _ _ _ _ 4 (by omega), D_0, add_zero]
  exact sum_congr rfl fun i t => by rw [dK_enc, (eqt_full o).2 i (by rw [l2]; exact mem_range.mp t), et]; simp
theorem crs_tr (d b lab) (r0 : LV) (v) {u} {st : List Q → Q → Msg → Q → Q} (x : u = C.D v)
    (h : ∀ rs v m x, rs.length < f.gg → st rs v m x = v + (C.dl r0).getD rs.length 0 * ∑ j ∈ range d, C.dK m j + ∑ j ∈ range d, C.dK m j * x ^ (j + 1)) :
    C.Tr γ (f.crs d b r0 v) (roundsL lab ((S0).ch b) (fun _ => 2 * d) st f.gg [] u) (C.RR f.gg) := by
  have := tr_rep (C := C) (γ := γ) (I := fun i a b => i ≤ f.gg → C.RR i a b) (lab := lab) (len := fun _ => 2 * d) (π := (S0).ch b) (st := st)
    (F := fun i s => do let q ← rcv d; let x ← f.ch b; pure (s.1 ++ [x], dot ((g r0 i, sum q) :: (pw x (d + 1)).tail.zip q) s.2))
    (fun i a y z => tr_snd fun m l => tr_ch fun r => tr_ret fun t => by
      obtain ⟨rfl, k⟩ := z (by omega)
      refine rr_step k ?_
      rw [h _ _ _ _ (by rw [dl_len]; omega), D_dot, List.map_cons, List.sum_cons, sum_zip (· * ·) (by simp) (by simp) _ _ d (by omega), D_sum, sum_g, l, dl_len, k, ← D_g]
      simp only [dK_enc]
      rw [sum_congr rfl fun j t => show C.D (g (pw r (d + 1)).tail j) * _ = C.D (g m j) * C.D r ^ (j + 1) by
        rw [← (pw_spec r d.succ_pos).2 (j + 1) (by simpa using t), mul_comm]; simp [g]]
      ring) f.gg 0 ([], v) [] u fun _ => ⟨x ▸ rfl, rfl⟩
  exact TK.mono this fun _ _ y => by rw [zero_add] at y; exact y le_rfl
theorem rounds_add {ζ τ} {lab len} {π : Cell → Option ζ} {st : List ζ → τ → Msg → ζ → τ} (m) : ∀ n rs t, roundsL lab π len st (n + m) rs t = (roundsL lab π len st n rs t).bind fun b => roundsL lab π len st m b.1 b.2
  | 0, _, _ => by rw [zero_add]; rfl
  | n + 1, _, _ => by rw [add_right_comm]; simp only [roundsL, IP.bind, chal_bind, rounds_add m n]
theorem bind_ret {α} (p : IP Msg Cell α) : p.bind .ret = p := by induction p <;> simp only [IP.bind, *]
theorem pt_tr {A : Clms Q} (o : ℕ → ℕ) : ∀ n i (s : List LV × Tm) (fl : LV), (∀ j < i + n, A.gb j = f.gb (o j)) →
    C.Tr γ (rep (fun i s => do let r ← f.rounds (f.gb (o i)) s.2; pure (s.1.set (o i) r.1, r.2)) n i s)
      (roundsL (1 + f.X + 64) ((S0).ch 1) (fun _ => 4) (fun _ v m r => quad v (C.dK m 0) (C.dK m 1) r) (∑ j ∈ range n, A.gb (i + j)) (C.dl fl) (C.D s.2))
      fun x b => ∃ a : ℕ → LV, (∀ j < n, (a j).length = A.gb (i + j)) ∧ b = (C.dl (fl ++ (List.range n).flatMap a), C.D x.2) ∧ x.1 = (List.range n).foldl (fun p j => p.set (o (i + j)) (a j)) s.1
  | 0, _, _, _, _ => tr_ret ⟨fun _ => [], nofun, by simp, rfl⟩
  | n + 1, i, s, fl, h => by
    rw [rep, sum_range_succ', add_comm (∑ _ ∈ _, _), rounds_add, G.assoc, add_zero, h i (by omega)]
    refine (rounds_from _ (fl, s.2)).bind ?_
    rintro r _ ⟨rfl, l⟩
    simp only [← add_assoc, add_right_comm i _ 1]
    refine TK.mono (pt_tr o n (i + 1) (s.1.set (o i) r.1, r.2) (fl ++ r.1) fun j t => h j (by omega)) ?_
    rintro x _ ⟨a, u, rfl, w⟩
    refine ⟨fun j => j.casesOn r.1 a, fun j t => by cases j; exacts [l.trans (h i (by omega)).symm, by simpa [add_assoc, add_comm 1] using u _ (by omega)], ?_, ?_⟩
    · simp [List.range_succ_eq_map, List.flatMap_map]
    · simp [w, List.range_succ_eq_map, List.foldl_map, add_assoc, add_comm 1]
theorem klane0_tr {sb S e} (h : C.HT f sb S e) (z : f.clm.length = 0) :
    C.Tr γ (f.klane sb) (plainX C.dK S0 f.X f.gg f.sp (10 + lg f.nu) e (C.c.rd (5 + f.X) fun w => (fun i => w i, fun i => w (f.sp + i)))) (C.RK f sb S) := by
  rw [klane, if_pos z]
  refine tr_raw fun o l w hw => ?_
  simp only [ofFn_0 _ l hw (Nat.le_add_right ..), ofFn_w _ _ l hw le_rfl]
  refine (crs_tr 2 1 _ _ 0 rfl fun rs v m x t => ?_).bind (by rintro r _ ⟨rfl, y⟩; exact tail_tr h (by omega) y (fun _ _ => rfl) rfl)
  rw [sl, List.take_of_length_le (by simp; omega)]; simp [sum_range_succ]; ring
theorem klane_tr {sb S e A} (h : C.HT f sb S e) (k : C.HK f sb e A) (z : f.clm.length ≠ 0) : C.Tr γ (f.klane sb) (klaneX C.dK S0 f.X f.gg f.sp (10 + lg f.nu) e A
    (C.c.rd (4 + f.X) fun w => (fun i => w (f.gg + i), fun i => w i)) (C.c.rd (5 + f.X) fun w => (fun i => w i, w f.sp))) (C.RK f sb S) := by
  obtain ⟨n1, n2, n3, n4⟩ := k.num
  rw [klane, if_neg z, klaneX]
  refine tr_raw fun r0 l w hw => tr_snd (n := 1) fun V _ => ?_
  have e : sl r0 f.gg A.kv = r0.drop f.gg := List.take_of_length_le (by simp; omega)
  have le : (r0.drop f.gg).length = A.kv := by simp; omega
  simp only [ofFn_0 _ l hw (Nat.le_add_right ..), ofFn_w f.gg A.kv l hw (by omega), e, dK_enc]
  have := pt_tr (C := C) (γ := γ) (A := A) ([2, 1, 0, 5, 4, 3, 7, 6].getD · 0) 8 0 (List.replicate 8 [] ++ [r0.drop f.gg], g V 0) [] n4
  simp only [zero_add] at this
  refine Tr.bind (by exact this) ?_
  rintro ⟨pt, p⟩ _ ⟨a, la, rfl, ep⟩
  obtain rfl : pt = [a 2, a 1, a 0, a 5, a 4, a 3, a 7, a 6, r0.drop f.gg] := ep
  refine tr_raw fun c l1 w1 h1 => ?_
  simp only [ofFn_0 _ l1 h1 (Nat.le_succ _), h1 _ (Nat.lt_succ_self _)]
  refine (crs_tr 8 3 _ _ _ (by simp; ring) fun rs v m x t => by simp [List.getD, List.getElem?_take_of_lt t]).bind ?_
  rintro r _ ⟨rfl, y⟩
  rw [n2, n3]
  refine tr_snd fun fm l2 => tr_ck (fun z => c2 ?_) (tr_ch fun be => tail_tr h (by omega) y (fun rho t => n2 ▸ k.kap a _ rho be la le t) ?_)
  · have := k.gr a _ fm la le (n2 ▸ l2)
    simp only [funext (dK_enc (C := C) fm), List.nil_append] at this ⊢
    replace z : C.D (prs ((g c f.sp, g fm f.fac.length) :: (fr (g c f.sp) 1, g fm (f.fac.length + 1)) :: f.grT sb [a 2, a 1, a 0, a 5, a 4, a 3, a 7, a 6, r0.drop f.gg] (r0.drop f.gg) fm) r.2) = 0 := z
    rw [this, ← z, D_prs, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, D_fr]
    ring
  · have p := pw_spec (C := C) be (show 0 < f.fac.length + 2 by omega)
    rw [D_ip _ _ _ _ (f.fac.length + 1) (by simp [p.1]), dK_enc]
    exact congrArg (· + _) (sum_congr rfl fun j t => by rw [dK_enc, ← p.2 (j + 1) (by simpa using t)]; simp [g])
end Cx
end TowerProofs.ReferenceVerifier
