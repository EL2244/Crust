import Authority.AuthorityProofs.DeviceInterface
import Authority.AuthorityProofs.ApprovalValues
/-! The weights of cells are the adjoint of the parts. -/
open Finset
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 8000
namespace ByteValidator.ApprovalWords
attribute [local irreducible] tab ByteValidator.sum mkLin appLin lagWith Xt CC Y1 y2 al ga FI D67 WT ZE S8 Zy la
/-- phi^-j -/
def ps (j : ℕ) : F →+* F := iterateFrobenius F 2 ((128 - j) % 128)
theorem fi_ps {j} (h : j < 16) (x) : fi j x = ps j x := by rw [fi, FI, tab_get _ h, app_frobT]; rfl
theorem ps_pow {j} (h : j < 16) (a : F) : ps j (a ^ 2 ^ j) = a := by
  rw [ps, iterateFrobenius_def, ← pow_mul, ← pow_add]
  rcases j with _ | j
  · simp
  · rw [show j + 1 + (128 - (j + 1)) % 128 = 128 by omega, ← F.card, FiniteField.pow_card]
theorem ps0 (a : F) : ps 0 a = a := by simpa using ps_pow (j := 0) (by decide) a
theorem ps_CC : ps 8 CC = CC ∧ ps 15 (CC ^ 2 ^ 7) = CC := by
  have c : CC ^ 2 ^ 8 = CC := CC_mem
  exact ⟨(congrArg _ c.symm).trans (ps_pow (by decide) _), (congrArg _ (by rw [pow_add 2 8 7, pow_mul, c])).trans (ps_pow (by decide) CC)⟩
theorem S8_get {n} (h : n < 256) : S8[n]! = sy n := by rw [S8, tab_get _ h]
theorem sy_one : sy 1 = 1 := by simp [sy, span_eq, sum_range_succ', b2, ze_zero, Nat.testBit_succ]
theorem get_map0 {α : Type} [Inhabited α] (f : α → F) (h : f default = 0) (a : Array α) (i : ℕ) : (a.map f)[i]! = f a[i]! := by
  by_cases l : i < a.size
  · exact get_map f l
  · rw [get_ge (by simpa using l), getElem!_neg a i l, h]
theorem lagx_mul (x c : F) : ∀ k (v : V), lagx x k (v.map (· * c)) = (lagx x k v).map (· * c)
  | 0, _ => rfl
  | k + 1, v => by
    rw [lagx, lagx, ← lagx_mul x c k]
    refine congrArg _ (Array.ext (by simp) fun i a b => ?_)
    have l : i < 2 * v.size := by simpa using b
    rw [← getElem!_pos, ← getElem!_pos, get_map0 (· * c) (zero_mul _), Array.size_map, tab_get _ l, tab_get _ l, tab_get _ (by omega), tab_get _ (by omega), get_map0 (· * c) (zero_mul _)]
    split <;> ring
theorem Las_get (r th : V) (e : r.size = 4) {u} (h : u < 2144) : (Las r th)[u]! = ∑ s ∈ range 4, th[s]! * (lagv r[s]!)[u]! := by
  rw [Las, tab_get _ h, sum_eq]
  exact sum_congr rfl fun s m => by
    rw [tab_get _ (mem_range.1 m), lagx_mul, get_map0 (· * th[s]!) (zero_mul _), get_map _ (e ▸ mem_range.1 m), mul_comm, lagv]
theorem Zs_get (r : V) (e : r.size = 4) {s} (h : s < 4) : (Zs r)[s]! = Zy (sb r[s]! 5) := by rw [Zs, get_map _ (by simpa [e]), get_map _ (e ▸ h)]
theorem rhos_get (r : V) (e : r.size = 4) {s i} (h : s < 4) (l : i < 7) : (rhos r)[7 * s + i]! = rho r[s]! i := by
  rw [rhos, tab_get _ (by omega), show (7 * s + i) / 7 = s by omega, show (7 * s + i) % 7 = i by omega, Zs_get r e h, rho]
theorem des_get (th : V) {s q} (h : s < 4) (l : q < 34) : (des th)[34 * s + q]! = th[4 + q]! * ps (jq q) th[s]! := by
  rw [des, tab_get _ (by omega), show (34 * s + q) / 34 = s by omega, show (34 * s + q) % 34 = q by omega, fi_ps (jq_lt _)]
theorem lin_add (f : F → F) (h : ∀ a b, f (a + b) = f a + f b) {g : ℕ → F} (e : ∀ b < 128, g b = f (F.xb b)) (a) : appLin (mkLin (tab 128 g)) a = f a :=
  lin_tab ((AddMonoidHom.mk' f h).toZModLinearMap 2) e a
section
variable (v : V)
/-- g holds the form of value c. -/
def Is (g : V) (c : F) : Prop := g.size = 2177 ∧ ∑ a ∈ range 2177, g[a]! * v[a]! = c
variable {v} {g : V} {c : F}
variable (hv : v.size = 2177)
include hv
theorem Is.modify (h : Is v g c) (u y) : Is v (g.modify u (· + y)) (c + y * v[u]!) := ⟨by simpa using h.1, by
  rw [← h.2, sum_congr rfl (g := fun i => g[i]! * v[i]! + if u = i then y * v[i]! else 0) fun i m => by
    have : i < g.size := h.1 ▸ mem_range.mp m
    generalize v[i]! = z
    split <;> simp [*, Array.getElem_modify, add_mul], sum_add_distrib, sum_ite_eq]
  split; exacts [rfl, by rw [get_ge (a := v) (hv ▸ not_lt.1 (mt mem_range.2 ‹_›)), mul_zero]]⟩
theorem Is.form (y) : ∀ {f : List (ℕ × ℕ)} {g c}, Is v g c → Is v (addForm g f y) (c + y * lift v f)
  | [], _, _, h => by simpa [addForm, lift, lsum] using h
  | z :: f, g, c, h => by
    have := Is.form y (f := f) (h.modify hv z.1 (if z.2 = 1 then y else y * S8[z.2]!))
    rw [lift, lsum_sum] at this ⊢
    refine (congrArg _ ?_).mpr this
    rw [List.map_cons, List.sum_cons]
    split
    · rw [‹z.2 = 1›, S8_get (by decide), sy_one]; ring
    · ring
omit hv in
theorem Is.fold {G : ℕ → V → V} {d : ℕ → F} (h : Is v g c) : ∀ n, (∀ i < n, ∀ g c, Is v g c → Is v (G i g) (c + d i)) →
    Is v (n.fold (fun i _ g => G i g) g) (c + ∑ i ∈ range n, d i)
  | 0, _ => by simpa using h
  | n + 1, k => by rw [Nat.fold_succ, sum_range_succ, ← add_assoc]; exact k n (by omega) _ _ (h.fold n fun i l => k i (by omega))
end
variable {T : ApTab} (ok : Ok T) {r : V} (th t : V) (e : r.size = 4)
def cy (T : ApTab) (r th : V) (i p : ℕ) : F := (∑ s ∈ range 4, th[s]! * rho r[s]! T.cl[i]!) * mu T i * CC * ZE[8 * p]!
include ok e
attribute [local irreducible] Is Nat.fold addForm Las rhos lift in
theorem gvs_is {v : V} (hv : v.size = 2177) : Is v (gvs T r th) (∑ u ∈ range 2112, ((∑ j ∈ range 16, (th[6 + j]! * ps j (al j) + th[22 + j]! * ps j (ga j)) * ps j (Las r th)[u]!) * v[u]! +
    CC * (th[4]! * ps 0 (Las r th)[u]! + th[5]! * ps 8 (Las r th)[u]! + th[29]! * ps 7 (Las r th)[u]! + th[37]! * ps 15 (Las r th)[u]!) * lift v T.forms[u]!) +
    ∑ i ∈ range T.cl.size, ∑ p ∈ range 16, (th[22]! * cy T r th i p + th[30]! * ps 8 (cy T r th i p)) * lift v T.forms[2112 + 16 * i + p]!) := by
  have IFg : ∀ j < 16, ∀ b < 128, (IF[j]!)[b]! = ps j (F.xb b) := fun j l b m => by rw [IF, tab_get _ l, tab_get _ m, fi_ps l]
  unfold gvs
  rw [← zero_add (∑ u ∈ range 2112, _), ← ok.1, ok.2.1]
  refine Is.fold (Is.fold (by unfold Is; exact ⟨Array.size_replicate, sum_eq_zero fun i m => by simp [mem_range.mp m]⟩) _ fun u l g c h => ?_) _ fun i l g c h => Is.fold h _ fun p _ g c h => ?_
  · rw [← add_assoc, lin_add (fun a => ∑ j ∈ range 16, (th[6 + j]! * ps j (al j) + th[22 + j]! * ps j (ga j)) * ps j a) (by simp [mul_add, sum_add_distrib]) fun b m => ?_,
      lin_add (fun a => CC * (th[4]! * ps 0 a + th[5]! * ps 8 a + th[29]! * ps 7 a + th[37]! * ps 15 a)) (fun a b => by simp only [map_add]; ring) fun b m => by
        rw [IFg _ (by decide) _ m, IFg _ (by decide) _ m, IFg _ (by decide) _ m, IFg _ (by decide) _ m]]
    · exact (h.modify hv _ _).form hv _
    · rw [sum_eq]
      refine sum_congr rfl fun j a => ?_
      have a := mem_range.1 a
      rw [tab_get _ a, IFg _ a _ m, AL, GA, tab_get _ a, tab_get _ a, fi_ps a, fi_ps a, al, ga]
      simp only [← add_assoc]
  · have : (if T.mu[i]! = NOL then CC * ByteValidator.sum 4 fun s => th[s]! * (rhos r)[7 * s + T.cl[i]!]! else (CC * ByteValidator.sum 4 fun s => th[s]! * (rhos r)[7 * s + T.cl[i]!]!) *
        phi (F.word T.hm T.mu[i]!)) * ZE[8 * p]! = cy T r th i p := by
      rw [cy, mu, sum_eq, sum_congr rfl fun s m => by rw [rhos_get r e (mem_range.1 m) (ok.2.2 i l)]]
      split <;> ring
    rw [this, ← fi_ps (by decide)]
    exact h.form hv _
omit ok in
theorem raw_sum (v x : V) (q) : let j := jq q; let S := fun a : V => ∑ u ∈ range 2112, ps j (Las r th)[u]! * a[u]!
    ∑ s ∈ range 4, ps j th[s]! * ps j (raw T t v x r[s]! (lagv r[s]!) q) = ∑ a ∈ range 32, ps j (Las r th)[2112 + a]! * t[1088 + 32 * q + a]! +
      if q < 2 then ps j CC * S x else if q < 18 then ps j (al j) * S v else ps j (ga j) * S v + (if j % 8 = 7 then ps j (CC ^ 2 ^ 7) * S x else 0) +
      (if j % 8 = 0 then ∑ i ∈ range T.cl.size, ∑ p ∈ range 16, ps j (cy T r th i p) * x[2112 + 16 * i + p]! else 0) +
      if j = 0 then ∑ s ∈ range 4, ps j (th[s]! * (Zy (sb r[s]! 5) * Qv t r[s]!)) else 0 := by
  intro j S
  have l := jq_lt q
  have k : ∀ n o (a : ℕ → F) c, o + n ≤ 2144 → ∑ s ∈ range 4, ps j th[s]! * (c * ∑ u ∈ range n, ps j (lagv r[s]!)[o + u]! * a u) =
      c * ∑ u ∈ range n, ps j (Las r th)[o + u]! * a u := fun n o a c b => by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun u m => ?_
    rw [Las_get r th e (by have := mem_range.1 m; omega), map_sum, sum_mul, mul_sum]
    exact sum_congr rfl fun s _ => by rw [map_mul]; ring
  have k0 := fun a c => k 2112 0 a c (by omega)
  have k1 := fun a => k 32 2112 a 1 le_rfl
  simp only [zero_add, one_mul] at k0 k1
  simp only [raw, pad, sum_eq, frob_eq, apply_ite (ps j), map_add, map_mul, map_sum, map_zero, ps_pow l, mul_add, mul_ite, mul_zero, sum_add_distrib,
    sum_ite_irrel, sum_const_zero, k0, k1, j, S, cy, sum_mul]
  congr 6
  simp only [mul_sum]
  exact sum_comm.trans (sum_congr rfl fun i _ => sum_comm.trans (sum_congr rfl fun p _ => sum_congr rfl fun s _ => by ring))
/-- The adjoint identity, for any cells and coins. -/
theorem adj : (wts T r th).2 + ∑ i ∈ range 136, (des th)[i]! * (parts T t r)[i]! = ∑ g ∈ range 4320, (wts T r th).1[g]! * t[g]! := by
  have G := (gvs_is ok th e (v := vts t) (tab_size _ _)).2
  have X : ∀ u : ℕ, lift (vts t) T.forms[u]! = (xts T t)[u]! := fun u => (get_map0 (lift _) rfl _ _).symm
  simp only [X] at G
  have P : ∑ i ∈ range (34 * 4), (des th)[i]! * (parts T t r)[i]! = ∑ q ∈ range (2 + 16 + 16), th[4 + q]! *
      ∑ s ∈ range 4, ps (jq q) th[s]! * ps (jq q) (raw T t (vts t) (xts T t) r[s]! (lagv r[s]!) q) := by
    rw [sum_blk, sum_comm]
    refine sum_congr rfl fun q a => (sum_congr rfl fun s b => ?_).trans (mul_sum _ _ _).symm
    have a := mem_range.1 a; have b := mem_range.1 b
    rw [des_get th b a, parts, tab_get _ (by omega), show (34 * s + q) / 34 = s by omega, show (34 * s + q) % 34 = q by omega, fi_ps (jq_lt _),
      get_map _ (e ▸ b), mul_assoc]
  have W : ∑ g ∈ range (1088 + 32 * 34 + 32 * 67), (wts T r th).1[g]! * t[g]! = ∑ i ∈ range 1088, (y2 * (gvs T r th)[2 * i]! + (gvs T r th)[2 * i + 1]!) * t[i]! +
      ∑ q ∈ range (2 + 16 + 16), th[4 + q]! * ∑ a ∈ range 32, ps (jq q) (Las r th)[2112 + a]! * t[1088 + 32 * q + a]! +
      th[22]! * ∑ s ∈ range 4, th[s]! * (Zy (sb r[s]! 5) * Qv t r[s]!) := by
    rw [sum_range_add, sum_range_add, sum_blk, sum_blk]
    refine congrArg₂ _ (congrArg₂ _ (sum_congr rfl fun i m => ?_) (sum_congr rfl fun q m => (sum_congr rfl fun a n => ?_).trans (mul_sum _ _ _).symm)) ?_
    · have := mem_range.1 m
      rw [wts, tab_get _ (by omega), if_pos (by omega), cws, tab_get _ (by omega), if_pos this]
    · have m := mem_range.1 m; have := mem_range.1 n
      rw [wts, tab_get _ (by omega), if_pos (by omega), cws, tab_get _ (by omega), if_neg (by omega), show (1088 + (32 * q + a) - 1088) / 32 = q by omega,
        show (1088 + (32 * q + a)) % 32 = a by omega, fi_ps (jq_lt _), mul_assoc, add_assoc]
    · simp only [Qv, sum_eq, dotAt_eq, mul_sum]
      rw [sum_comm (s := range 4)]
      refine sum_congr rfl fun b m => (sum_congr rfl fun a n => ?_).trans sum_comm
      have m := mem_range.1 m; have := mem_range.1 n
      rw [wts, tab_get _ (by omega), if_neg (by omega), sum_eq, sum_mul]
      refine sum_congr rfl fun s c => ?_
      have c := mem_range.1 c
      rw [show (1088 + 32 * 34 + (32 * b + a)) / 32 - 68 = b by omega, show (1088 + 32 * 34 + (32 * b + a)) % 32 = a by omega, qws, tab_get _ (by omega),
        show (4 * b + s) % 4 = s by omega, show (4 * b + s) / 4 = b by omega, des_get th c (by decide), Zs_get r e c, get_map _ (by simpa [e]), get_map _ (e ▸ c),
        get_map _ (e ▸ c), show jq 18 = 0 from rfl, ps0, zero_add, add_assoc 2176]
      ring
  have V : ∑ a ∈ range (2 * 1088 + 1), (gvs T r th)[a]! * (vts t)[a]! =
      ∑ i ∈ range 1088, (y2 * (gvs T r th)[2 * i]! + (gvs T r th)[2 * i + 1]!) * t[i]! + (wts T r th).2 := by
    rw [sum_range_succ, sum_blk, wts, ok.2.1, vts, tab_get _ (by decide), if_neg (by decide), mul_comm _ Y1]
    refine congrArg (· + _) (sum_congr rfl fun i m => ?_)
    have := mem_range.1 m
    rw [sum_range_succ, sum_range_one, tab_get _ (by omega), tab_get _ (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega),
      show (2 * i + 0) / 2 = i by omega, show (2 * i + 1) / 2 = i by omega, add_zero]
    ring
  rw [P, W, eq_sub_of_add_eq (V.symm.trans G), sum_congr rfl fun q m => by rw [raw_sum th t e, mul_add], sum_add_distrib]
  generalize ∑ q ∈ range (2 + 16 + 16), th[4 + q]! * ∑ a ∈ range 32, _ = A
  have j1 : ∀ j ∈ range 16, jq (2 + j) = j := by decide
  have j2 : ∀ j ∈ range 16, jq (2 + 16 + j) = j := by decide
  have a : (∀ j, ¬ 2 + 16 + j < 2) ∧ (∀ j, ¬ 2 + 16 + j < 18) ∧ (∀ j, ¬ 2 + j < 2) ∧ ∀ j ∈ range 16, 2 + j < 18 := ⟨by omega, by omega, by omega, by decide⟩
  rw [sum_range_add, sum_range_add]
  simp +contextual only [j1, j2, a.1, a.2.1, a.2.2.1, a.2.2.2, if_true, if_false]
  have j0 : jq 0 = 0 ∧ jq 1 = 8 ∧ jq 18 = 0 := by decide
  simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, ← sum_filter, add_mul, sum_mul, mul_assoc, ← add_assoc, Nat.reduceAdd,
    (by decide : {j ∈ range 16 | j % 8 = 7} = {7, 15}), (by decide : {j ∈ range 16 | j % 8 = 0} = {0, 8}), (by decide : {j ∈ range 16 | j = 0} = {0})]
  rw [sum_comm (s := range 2112), sum_comm (s := range 2112)]
  simp only [sum_pair (by decide : 7 ≠ 15), sum_pair (by decide : 0 ≠ 8), sum_singleton, sum_range_succ _ 1, sum_range_one, j0, ps0, ps_CC,
    ps_pow (by decide : 7 < 16), ← mul_sum, Nat.reduceAdd, Nat.reduceLT, if_true, CharTwo.sub_eq_add]
  ring
omit ok e in
theorem adj' : Adj := fun _ _ th t ok e _ => by rw [dot_eq, dot_eq]; exact adj ok th t e
end ByteValidator.ApprovalWords
#print axioms ByteValidator.ApprovalWords.adj
