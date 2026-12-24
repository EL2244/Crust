import RowVerifier.RowOnCells
import RowVerifier.CallsInLog
/-! The verifier's steps lie on a line of the log. -/
set_option maxRecDepth 4000
namespace CompiledCircuits.BlakeRowVerifier
open TowerField Leaf TowerProofs TowerProofs.SqueezeOracle List
abbrev LF : K := n64 (64 + 2 ^ 32 * 27)
variable (ρ : Env) (L0 : Log TowerProofs.SqueezeOracle.In Cell)
def ω (z : TowerProofs.SqueezeOracle.In) : TowerProofs.SqueezeOracle.Out := ρ.c z.1 LF z.2.1 z.2.2.1 z.2.2.2
def ce (z : TowerProofs.SqueezeOracle.In) : Cell := SQ.cell (ω ρ) z
/-- calls on the slice are logged, with their cells -/
def BL (p : Pt) : Prop := p.2.1 = LF → p.1.toNat / 2 ^ 44 = 0xe0b10 → L0 ((p.1, p.2.2), ce ρ (p.1, p.2.2))
def vl (l : List Tm) : List K := l.map (·.v ρ)
def Some (l : List Tm) : Prop := ∃ t ∈ l, t.In ρ (BL ρ L0)
def pad (v : List Tm) : List K := (dg (vl ρ v) 0).l ++ (dg (vl ρ v) 4).l
def hz (t : Tm) (k v : List Tm) : TowerProofs.SqueezeOracle.In := (t.v ρ, dg (vl ρ k) 0, dg (vl ρ v) 0, dg (vl ρ v) 4)
def pm (v : List Tm) : List K := (cut 8 v.length v).flatMap (pad ρ)
def Cv (s : St) (y : Cell) : Prop := vl ρ (more s 0) = ol y.2.1 ∧ vl ρ (more s 1) = ol y.2.2.1 ∧ vl ρ (more s 2) = ol y.2.2.2
variable {ρ L0}
theorem w_v (v i) : (w v i).v ρ = (vl ρ v).getD i 0 := by simp only [w, vl, getD_eq_getElem?_getD, getElem?_map]; cases v[i]? <;> rfl
theorem args (t) {k : List Tm} (h : 4 ≤ k.length) (v) : (t :: k.take 4 ++ R 8 (w v)).map (·.v ρ) = t.v ρ :: (dg (vl ρ k) 0).l ++ pad ρ v := by
  obtain ⟨a, b, c, d, r, rfl⟩ : ∃ a b c d r, k = a :: b :: c :: d :: r := by match k, h with | a :: b :: c :: d :: r, _ => exact ⟨_, _, _, _, _, rfl⟩
  simp only [pad, dg, D.l, ← w_v]; rfl
theorem hc_v (t) {k : List Tm} (h : 4 ≤ k.length) (v hi) : vl ρ (hc t (k.take 4) v hi) = (ω ρ (hz ρ t k v)).1.l ++ if hi then (ω ρ (hz ρ t k v)).2.l else [] := by
  rw [vl, hc, outs, R, map_map]; simp only [Function.comp_def, v_out]; rw [args t h]; cases hi <;> rfl
theorem hc_len (t k v hi) : 4 ≤ (hc t k v hi).length := by cases hi <;> simp [hc, outs, R]
theorem hc_in {t k v hi} (h : Some ρ L0 (hc t k v hi)) : (ap (.call 64 27 hi) (t :: k ++ R 8 (w v))).In ρ (BL ρ L0) := by obtain ⟨_, m, i⟩ := h; obtain ⟨_, -, rfl⟩ := mem_map.1 m; exact i
theorem hc_arg {t k v hi} (h : Some ρ L0 (hc t k v hi)) : (∀ a ∈ k, a.In ρ (BL ρ L0)) ∧ ∀ i < 8, (w v i).In ρ (BL ρ L0) := have a := (in_ap.1 (hc_in h)).1
  ⟨fun x m => a x (by simp [m]), fun i l => a _ (mem_append_right _ (mem_map_of_mem (mem_range.2 l)))⟩
theorem pre {z k n i} (h : Is z (tg k n i)) (b : k < 16 ∧ n < 256 ∧ i < 2 ^ 32) : z.1.toNat / 2 ^ 44 = 0xe0b10 := by have := h.1; simp only [cl, tg] at this; split at this <;> omega
theorem hc_log {t v hi a n i} {k : List Tm} (l : 4 ≤ k.length) (h : Some ρ L0 (hc t (k.take 4) v hi)) (s : Is (hz ρ t k v) (tg a n i)) (b : a < 16 ∧ n < 256 ∧ i < 2 ^ 32) : L0 (hz ρ t k v, ce ρ (hz ρ t k v)) := by
  have := (in_ap.1 (hc_in h)).2; rw [args t l] at this; exact this _ rfl rfl (pre s b)
theorem take_some {k : List Tm} (l : 4 ≤ k.length) (h : ∀ a ∈ k.take 4, a.In ρ (BL ρ L0)) : Some ρ L0 k := by match k, l with | a :: _, _ => exact ⟨a, .head _, h a (.head _)⟩
theorem X_v (l) : (X l).v ρ = (vl ρ l).foldr (· ^^^ ·) 0 := by
  have : ∀ l : List Tm, (vl ρ (l.filter (!isC 0 ·))).foldr (· ^^^ ·) 0 = (vl ρ l).foldr (· ^^^ ·) 0 := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => rw [filter_cons]; cases h : isC 0 a; exact congrArg (a.v ρ ^^^ ·) ih; rw [isC_eq h]; exact ih.trans BitVec.zero_xor.symm
  rw [← this, X]; generalize filter _ l = q; split; rfl; exact BitVec.xor_zero.symm; rw [v_ap]; rfl
theorem X2_v (a b) : (X [a, b]).v ρ = a.v ρ ^^^ b.v ρ := by rw [X_v]; simp [vl]
theorem TG_v {k n i} (b : k < 16 ∧ n < 256 ∧ i < 2 ^ 32) : ((TG k n i).v ρ).toNat = tg k n i := by rw [show (TG k n i).v ρ = .ofNat 64 (tg k n i) from rfl, BitVec.toNat_ofNat, tg]; omega
theorem is_step {k n} {z : TowerProofs.SqueezeOracle.In} (a : k = 1 ∨ k = 9) (b : n < 256) (h : z.1.toNat / 2 ^ 32 = tg k n 0 / 2 ^ 32) : Is z (tg k n 0) := by
  have : kd z.1.toNat = k := by simp only [kd, tg] at *; omega
  refine ⟨?_, by omega⟩; rw [cl, if_pos (by omega), h, tg]; omega
theorem ab_back {k c hi} : ∀ bs (s : St), bs ≠ [] → Some ρ L0 (absorb k c hi bs s).1 → (∀ a ∈ s.1.take 4, a.In ρ (BL ρ L0)) ∧ ∀ b ∈ bs, ∀ i < 8, (w b i).In ρ (BL ρ L0)
  | [b], s, _, h => have u := hc_arg h; ⟨u.1, by simpa using u.2⟩
  | b :: b' :: l, s, _, h => have u := ab_back (b' :: l) _ (by simp) h; have v := hc_arg (take_some (hc_len ..) u.1); ⟨v.1, forall_mem_cons.2 ⟨v.2, u.2⟩⟩
variable {N : Ln} {k : ℕ}
def End (ρ : Env) (L0 : Log TowerProofs.SqueezeOracle.In Cell) (N : Ln) (k : ℕ) (L : List (TowerProofs.SqueezeOracle.In × Cell)) (z : TowerProofs.SqueezeOracle.In) (s : St) : Prop := N.Tx L0 L z ∧ L0 (z, ce ρ z) ∧ dg (vl ρ s.1) 0 = (ω ρ z).1 ∧ 4 ≤ s.1.length ∧ N.sc L.length = tg k (s.2 - 1) 0 ∧ s.2 ≤ 256
theorem kd_tg {k n i} (b : k < 16 ∧ n < 256 ∧ i < 2 ^ 32) : kd (tg k n i) = k := by simp only [kd, tg]; omega
variable (a : k = 1 ∨ k = 9)
include a
theorem End.nx {L z s} (h : End ρ L0 N k L z s) (e : N.sc (L.length + 1) = tg k s.2 0) (b : s.2 < 256) (u) (i : Is u (tg k s.2 0)) (v : u.2.1 = dg (vl ρ s.1) 0) : N.Tx L0 ((z, ce ρ z) :: L) u :=
  .more h.1 h.2.1 (e ▸ i) (by rw [h.2.2.2.2.1, TowerProofs.SqueezeOracle.part, i.1, kd_tg (by omega), kd_tg (by omega), if_pos (by omega), v, h.2.2.1]; rfl)
omit a in
theorem End.cv {L z s} (h : End ρ L0 N k L z s) : Cv ρ s (ce ρ z) := by
  have n : z.1.toNat / 2 ^ 32 % 256 = s.2 - 1 := by have := h.1.is.1.1; have b := h.2.2.2.2.2; rw [h.2.2.2.2.1] at this; simp only [cl, tg] at this; split at this <;> omega
  simp only [Cv, more, hc_v _ h.2.2.2.1, ce, Sq.cell, SQ, n, hz, h.2.2.1]; exact ⟨rfl, rfl, rfl⟩
theorem ab {c : Tm} {hi} (o : (c.v ρ).toNat < 2 ^ 32) : ∀ bs (s : St) L, bs ≠ [] → 4 ≤ s.1.length → s.2 + bs.length ≤ 256 → Some ρ L0 (absorb k c hi bs s).1 → (∀ j < bs.length, N.sc (L.length + j) = tg k (s.2 + j) 0) →
    (∀ z, Is z (tg k s.2 0) → z.2.1 = dg (vl ρ s.1) 0 → z.2.2.1 = dg (vl ρ (bs.headD [])) 0 → N.Tx L0 L z) → ∃ z M, End ρ L0 N k (M ++ L) z (absorb k c hi bs s) ∧ (absorb k c hi bs s).2 = s.2 + bs.length ∧
      (z :: M.map (·.1)).reverse.map w8 = bs.map (pad ρ) ∧ (hi → vl ρ (absorb k c hi bs s).1 = ol (ω ρ z)) := by
  intro bs; induction bs with
  | nil => exact fun _ _ h => (h rfl).elim
  | cons b r ih =>
  intro s L _ l n h q t; obtain _ | ⟨b', r⟩ := r
  · have i : Is (hz ρ (X [c, TG k s.2 0]) s.1 b) (tg k s.2 0) := is_step a n (by rw [hz, X2_v, BitVec.toNat_xor, Nat.xor_div_two_pow, Nat.div_eq_of_lt o, Nat.zero_xor, TG_v ⟨by omega, n, by omega⟩])
    exact ⟨_, [], ⟨t _ i rfl rfl, hc_log l h i ⟨by omega, n, by omega⟩, by rw [absorb, hc_v _ l]; rfl, hc_len .., q 0 one_pos, n⟩, rfl, rfl, by rintro rfl; exact hc_v _ l _ _⟩
  · simp only [length_cons] at n q
    have i : Is (hz ρ (TG k s.2 0) s.1 b) (tg k s.2 0) := is_step a (by omega) (by rw [hz, TG_v (by omega)])
    have e : End ρ L0 N k L _ (hc (TG k s.2 0) (s.1.take 4) b, s.2 + 1) := ⟨t _ i rfl rfl, hc_log l (take_some (hc_len ..) (ab_back (b' :: r) _ (by simp) h).1) i (by omega), by rw [hc_v _ l]; rfl, hc_len .., q 0 (by omega), by dsimp only; omega⟩
    obtain ⟨z, M, x, y, u, v⟩ := ih _ (_ :: L) (by simp) (hc_len ..) (by simp; omega) h (fun j m => by have := q (1 + j) (by simp at m; omega); rwa [← add_assoc, ← add_assoc] at this) fun z i v _ => e.nx a (q 1 (by omega)) (by dsimp only; omega) z i v
    exact ⟨z, M ++ [_], by rw [append_assoc]; exact x, y.trans (by simp; omega), by rw [map_append, ← cons_append, reverse_append, map_append, u]; rfl, v⟩
omit a
theorem cut_len {α} : ∀ f (v : List α), v.length ≤ f → (cut 8 f v).length = nb v.length
  | 0, [], _ | _ + 1, [], _ => by simp [cut, nb]
  | f + 1, a :: l, h => by rw [cut, length_cons, cut_len f _ (by simp at h ⊢; omega)]; simp [nb]; omega
def Sc (N : Ln) (i : ℕ) (l : List (ℕ × Bool)) : Prop := ∀ j, i ≤ j → N.bl j = blOf i l j
theorem Sc.tl {i x l} (h : Sc N i (x :: l)) : Sc N (i + x.1) l := fun j m => by rw [h j (by omega), blOf, if_neg (by omega), if_neg (by omega)]
theorem Sc.mid {x l} {L : List (TowerProofs.SqueezeOracle.In × Cell)} (h : Sc N L.length (x :: l)) : ∀ M : List _, M.length < x.1 ∨ M.length = x.1 ∧ x.2 = false → N.past (M ++ L) = N.past L
  | [], _ => rfl
  | e :: M, m => by
    rw [length_cons] at m; rw [cons_append, Ln.past, if_neg, h.mid M (by omega)]
    rw [h _ (by simp), blOf, length_append]; rcases m with m | m; rw [if_pos (by omega)]; simp; rw [if_neg (by omega), if_pos (by omega), m.2]; simp
theorem Sc.fin {n l e} {L M : List (TowerProofs.SqueezeOracle.In × Cell)} (h : Sc N L.length ((n, true) :: l)) (m : M.length + 1 = n) (c : N.nc ≤ M.length + L.length) :
    N.past (e :: M ++ L) = N.past L ++ (if M.length + L.length = N.nc then [] else [.inl ((e.1 :: M.map (·.1)).reverse.flatMap w8)]) ++ [.inr e.2] := by
  have b : N.bl (M.length + L.length) = n := by rw [h _ (by simp), blOf, if_neg (by omega), if_pos (by omega)]; rfl
  rw [cons_append, Ln.past, length_append, if_pos (by omega), h.mid M (by omega), Ln.ms]
  simp only [length_cons, length_map, length_append, Nat.add_sub_cancel, b, Nat.add_right_cancel_iff, map_append]; rw [← cons_append, take_left' (by simpa)]
theorem run_cons (s m l) : run k s (m :: l) = absorb k m.2.1 true (cut 8 m.1.length m.1) s :: run k (absorb k m.2.1 true (cut 8 m.1.length m.1) s) l := by cases l <;> simp [run]
def fl (l : List (List K × Cell)) : List (List K ⊕ Cell) := l.flatMap fun x => [.inl x.1, .inr x.2]
include a in
theorem rn {r} : ∀ (l : List Msg) (s : St) L z, let n := (l.map fun m => nb m.1.length).sum; End ρ L0 N k L z s → N.nc ≤ L.length → Sc N (L.length + 1) (l.map (fun m => (nb m.1.length, true)) ++ r) → s.2 + n ≤ 256 →
    (∀ j < n, N.sc (L.length + 1 + j) = tg k (s.2 + j) 0) → (∀ m ∈ l, 0 < m.1.length ∧ (m.2.1.v ρ).toNat < 2 ^ 32) → (∀ o ∈ run k s l, Some ρ L0 o.1) →
    ∃ u U M ys, End ρ L0 N k U u ((run k s l).getLastD s) ∧ (u, ce ρ u) :: U = M ++ (z, ce ρ z) :: L ∧ U.length = L.length + n ∧ Sc N (U.length + 1) r ∧
      N.past ((u, ce ρ u) :: U) = N.past ((z, ce ρ z) :: L) ++ fl ((l.map (pm ρ ·.1)).zip ys) ∧ Forall₂ (fun o y => vl ρ o.1 = ol y.1 ∧ Cv ρ o y) (run k s l) ys
  | [], s, L, z => fun e _ h _ _ _ _ => ⟨z, L, [], [], e, rfl, rfl, h, by simp [fl], .nil⟩
  | m :: l, s, L, z => by
    intro n e c h b q p i
    simp only [n, map_cons, sum_cons, run_cons, forall_mem_cons, cons_append] at *
    have t := cut_len _ m.1 le_rfl
    have g : 0 < nb m.1.length := by unfold nb; omega
    obtain ⟨x, M, e1, n1, u, v⟩ := ab a p.1.2 _ s (_ :: L) (by rw [← length_pos_iff]; omega) e.2.2.2.1 (by omega) i.1 (fun j o => q j (by omega)) fun y i v _ => e.nx a (q 0 (by omega)) (by omega) y i v
    have ml : M.length + 1 = nb m.1.length := by simpa [t] using congrArg length u
    have ll : (M ++ (z, ce ρ z) :: L).length = L.length + nb m.1.length := by simp; omega
    obtain ⟨y, U, M', ys, e2, f, n2, h2, w, f2⟩ := rn l _ _ x e1 (by omega) (by rw [ll, Nat.add_right_comm]; exact h.tl) (by omega) (fun j o => by rw [ll, n1, t, add_assoc s.2, ← q _ (by omega)]; congr 1; omega) p.2 i.2
    refine ⟨y, U, M' ++ (x, ce ρ x) :: M, ce ρ x :: ys, by rwa [getLastD_cons], by simp [f], by omega, h2, ?_, .cons ⟨v rfl, e1.cv⟩ f2⟩
    rw [w, ← cons_append, Sc.fin (L := _ :: L) h ml (by simp; omega), if_neg (by simp; omega), flatMap_def, u]; simp [fl, pm, flatMap_def]
end CompiledCircuits.BlakeRowVerifier
