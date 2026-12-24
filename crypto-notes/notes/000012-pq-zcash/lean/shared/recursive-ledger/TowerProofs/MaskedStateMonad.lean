import TowerProofs.ReferenceFollows
import TowerProofs.MaskedVerifierSpec
import TowerProofs.MaskPaddedLayers
/-! Masked references: the state monad in terms of G, values of padded terms. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open IP Fmt
attribute [local irreducible] instFintypeQ
abbrev MS := Array (Option (ℕ × ℕ)) × ℕ × List M
section
variable {α β : Type}
theorem gm_bind (m : GM α) (f : α → GM β) (s) : (m >>= f) s = m s >>= fun p => f p.1 p.2 := rfl
theorem gm_pure (a : α) (s) : (pure a : GM α) s = pure (a, s) := rfl
theorem gm_map (φ : α → β) (m : GM α) (s) : (φ <$> m) s = m s >>= fun p => pure (φ p.1, p.2) := rfl
theorem gm_lift (m : G α) (s) : (monadLift m : GM α) s = m >>= fun a => pure (a, s) := rfl
theorem gm_liftM (m : G α) (s) : (liftM m : GM α) s = m >>= fun a => pure (a, s) := rfl
theorem G.bind_pure (m : G α) : m >>= pure = m := funext fun _ => Prod.ext rfl (Prod.ext rfl (List.append_nil _))
instance : LawfulMonad G := .mk' G (fun x => G.bind_pure x) (fun _ _ => rfl) G.assoc
theorem fold_rep (F : α → ℕ → GM α) : ∀ n i a s, (List.range' i n).foldlM F a s = rep (fun i x => F x.1 i x.2) n i (a, s)
  | 0, _, _, _ => rfl
  | n + 1, i, a, s => by rw [List.range'_succ, List.foldlM_cons, gm_bind, rep]; exact congrArg _ (funext fun p => fold_rep F n _ _ _)
theorem fold_R (F : α → ℕ → GM α) (n a s) : (R n).foldlM F a s = rep (fun i x => F x.1 i x.2) n 0 (a, s) := by rw [R, List.range_eq_range', fold_rep]
end
namespace Mk
variable (k : Mk)
def adv (pl : ℕ) (s : MS) (n : ℕ) : MS := if pl = 1 then (s.1 ++ Array.replicate n none, s.2) else (s.1, s.2.1 + n, s.2.2)
def one (pl : ℕ) (s : MS) (x : Tm) : M := if pl = 1 then ⟨x, k.u1.getD s.1.size 0, 0, true, s.1.size⟩ else ⟨x, 0, k.u2.getD s.2.1 0, true, 0⟩
def cnt (pl : ℕ) (s : MS) : ℕ := if pl = 1 then s.1.size else s.2.1
theorem cnt_adv (pl s n) : cnt pl (adv pl s n) = cnt pl s + n := by unfold cnt adv; split <;> simp
def mkM (pl : ℕ) : MS → LV → List M
  | _, [] => []
  | s, x :: l => k.one pl s x :: mkM pl (adv pl s 1) l
theorem adv_adv (pl s a b) : adv pl (adv pl s a) b = adv pl s (a + b) := by unfold adv; split <;> simp [add_assoc]
theorem adv_0 (pl s) : adv pl s 0 = s := by unfold adv; split <;> simp
theorem rv_eq (pl n s) : k.rv pl n s = rcv n >>= fun m => pure (k.mkM pl s m, adv pl s m.length) := by
  rw [rv, gm_bind, gm_liftM, G.assoc]
  refine congrArg _ (funext fun m => ?_)
  rw [G.pure_bind]; dsimp only
  induction m generalizing s with
  | nil => rw [List.length_nil, adv_0]; rfl
  | cons x l ih =>
    have : ∀ s, (if pl = 1 then (fun y => ⟨x, y.1, 0, true, y.2⟩) <$> k.slot none else modifyGet fun s => (⟨x, 0, k.u2.getD s.2.1 0, true, 0⟩, s.1, s.2.1 + 1, s.2.2) : GM M) s = pure (k.one pl s x, adv pl s 1) := fun s => by
      unfold one adv; split <;> rfl
    rw [List.mapM_cons, gm_bind, this, G.pure_bind, gm_bind, ih, G.pure_bind, adv_adv, add_comm]; rfl
theorem gm_mkM (pl) : ∀ (m : LV) s i, i < m.length → gm (k.mkM pl s m) i = k.one pl (adv pl s i) (g m i)
  | _ :: _, s, 0, _ => by rw [adv_0]; rfl
  | _ :: l, s, i + 1, h => by rw [add_comm, ← adv_adv, add_comm]; exact gm_mkM pl l _ i (by simpa using h)
theorem mkM_len (pl) : ∀ (m : LV) s, (k.mkM pl s m).length = m.length
  | [], _ => rfl
  | _ :: l, _ => congrArg (· + 1) (mkM_len pl l _)
def dvM (p : List (M × M)) (c : M) (d : LV) : M := let t := p.flatMap fun x => (if x.1.h then [(x.2.p, x.1)] else []) ++ if x.2.h then [(x.1.p, x.2)] else []
  ⟨dot (p.map fun x => (x.1.p, x.2.p)) c.p, dot (t.map fun x => (x.1, x.2.a)) (c.a + sum d), dot (t.map fun x => (x.1, x.2.b)) c.b, c.h || !t.isEmpty, 0⟩
theorem dt_lin {p : List (M × M)} (h : ∀ x ∈ p, x.1.h = false) (c s) : k.dt p c s = pure (dvM p c [], s) := by
  rw [dt, List.filter_eq_nil_iff.mpr fun x m => by simp [h x m]]; rfl
theorem dt_mul {x y : M} (a : x.h = true) (b : y.h = true) (c s) : k.dt [(x, y)] c s = pure (dvM [(x, y)] c [k.u1.getD s.1.size 0], s.1.push (some (x.s, y.s)), s.2) := by
  rw [dt, List.filter_cons_of_pos (by simp [a, b])]; rfl
def push (s : MS) (x : M) : MS := (s.1, s.2.1, s.2.2 ++ [x])
theorem az_eq (p c s) : k.az p c s = k.dt p c s >>= fun x => pure ((), push x.2 x.1) := rfl
theorem zip_pub (a : LV) (b : List M) : ∀ x ∈ (a.map fun x : Tm => (x : M)).zip b, x.1.h = false := fun x m => by
  obtain ⟨_, -, e⟩ := List.mem_map.mp (List.of_mem_zip m).1; rw [← e]
end Mk
namespace Cx
open Mk
variable {Msg Cell γ : Type} [Fintype Cell] (C : Cx Msg Cell)
def ev (s : (ℕ → Q) × Q × Q) (x : M) : Q := C.D x.p + s.2.1 * C.D x.a + s.2.2 * C.D x.b
def Z (x : M) : Prop := x.h = false → C.D x.a = 0 ∧ C.D x.b = 0
/-- at each test s = (pads, weight of a, weight of b) the affine function F has the value of x -/
def Rr {n} (S : (ℕ → Q) × Q × Q → Prop) (x : M) (F : AV Q n) : Prop := C.Z x ∧ ∀ s, S s → F.1 s.1 = C.ev s x
variable {C} {n : ℕ} {S : (ℕ → Q) × Q × Q → Prop} {k : Mk}
@[simp] theorem ev_pub (s) (t : Tm) : C.ev s ⟨t, 0, 0, false, 0⟩ = C.D t := by simp [ev]
@[simp] theorem ev_z (s) : C.ev s Mk.z = 0 := ev_pub s 0
@[simp] theorem ev_add (s) (x y : M) : C.ev s (x + y) = C.ev s x + C.ev s y := by
  show C.D x.p + C.D y.p + _ * (C.D x.a + C.D y.a) + _ * (C.D x.b + C.D y.b) = _; unfold ev; ring
theorem Z_pub (t : Tm) : C.Z ⟨t, 0, 0, false, 0⟩ := fun _ => ⟨rfl, rfl⟩
theorem Z.add {x y} (a : C.Z x) (b : C.Z y) : C.Z (x + y) := fun h => by
  have h := Bool.or_eq_false_iff.mp h
  exact ⟨show C.D x.a + C.D y.a = 0 by rw [(a h.1).1, (b h.2).1, add_zero], show C.D x.b + C.D y.b = 0 by rw [(a h.1).2, (b h.2).2, add_zero]⟩
theorem Z.lin {c} (a : C.Z c) (p) : C.Z (dvM p c []) := fun h => by
  simp only [Mk.dvM, Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at h ⊢; simp [h.2, a h.1]
theorem ev_lin (s) {p : List (M × M)} (h : ∀ x ∈ p, x.1.h = false ∧ C.Z x.2) (c) : C.ev s (dvM p c []) = (p.map fun x => C.D x.1.p * C.ev s x.2).sum + C.ev s c := by
  induction p with
  | nil => simp [ev, Mk.dvM]
  | cons x p ih =>
    have ih := ih fun y m => h y (.tail _ m); obtain ⟨a, b⟩ := h x (.head _)
    rw [List.map_cons, List.sum_cons, add_assoc, ← ih]
    cases e : x.2.h
    · simp [ev, Mk.dvM, a, e, b e]; ring
    · simp [ev, Mk.dvM, a, e]; ring
theorem ev_mul (s) {x y : M} (a : x.h = true) (b : y.h = true) (c d) : C.ev s (dvM [(x, y)] c [d]) =
    C.D x.p * C.D y.p + C.D x.p * (C.ev s y + C.D y.p) + C.D y.p * (C.ev s x + C.D x.p) + s.2.1 * C.D d + C.ev s c := by
  simp [ev, Mk.dvM, a, b]; linear_combination (-2 * (C.D x.p * C.D y.p)) * tw
theorem ev_ipm (s) : ∀ (a : LV) (b : List M) c N, (∀ x ∈ b, C.Z x) → min a.length b.length ≤ N → C.ev s (dvM ((a.map fun x : Tm => (x : M)).zip b) c []) = ∑ i ∈ range N, C.D (g a i) * C.ev s (gm b i) + C.ev s c := fun a b c N z l => by
  rw [ev_lin s fun x m => ⟨zip_pub a b x m, z _ (List.of_mem_zip m).2⟩]
  refine congrArg (· + _) ?_
  clear z
  induction a generalizing b N with
  | nil => simp [g]
  | cons x a ih => cases b with
    | nil => simp [gm]
    | cons y b => cases N with
      | zero => simp at l
      | succ N => rw [sum_range_succ', List.map_cons, List.zip_cons_cons, List.map_cons, List.sum_cons, ih b N (by simp at l ⊢; omega), add_comm]; rfl
variable (C k) in
def wt (s : (ℕ → Q) × Q × Q) (pl c : ℕ) : Q := if pl = 1 then s.2.1 * C.D (k.u1.getD c 0) else s.2.2 * C.D (k.u2.getD c 0)
variable (C n S k) in
/-- the next N pads of plane pl are the pads number j, j + 1, .. -/
def PadOK (sw : ℕ → ℕ) (j pl c N : ℕ) : Prop := ∀ i < N, ∀ s, S s → trunc (2 ^ n) s.1 (sw (j + i)) = C.wt k s pl (c + i)
theorem PadOK.sub {sw j pl t N} (h : C.PadOK n S k sw j pl t N) (a) {j' c b} (l : a + b ≤ N ∧ j' = j + a ∧ c = t + a) : C.PadOK n S k sw j' pl c b := fun i u s x => by
  rw [l.2.1, l.2.2, add_assoc, add_assoc]; exact h _ (by omega) s x
theorem one_h (pl t x) : (k.one pl t x).h = true := by unfold Mk.one; split <;> rfl
theorem one_p (pl t x) : (k.one pl t x).p = x := by unfold Mk.one; split <;> rfl
theorem ev_one (s pl t x) : C.ev s (k.one pl t x) = C.D x + C.wt k s pl (cnt pl t) := by unfold Mk.one wt cnt; split <;> simp [ev]
theorem Z_h {x : M} (h : x.h = true) : C.Z x := fun e => by rw [h] at e; cases e
theorem PadOK.rr {sw j pl t N} (h : C.PadOK n S k sw j pl (cnt pl t) N) {m : LV} {w : ℕ → Q} {i} (l : i < m.length) (u : i < N) (e : w i = C.D (g m i)) : C.Rr S (gm (k.mkM pl t m) i) (AV.M (n := n) sw j w i) :=
  k.gm_mkM pl m t i l ▸ ⟨Z_h (one_h ..), fun s x => by rw [AV.M_v, pm, ev_one, h i u s x, e, cnt_adv]⟩
theorem Z_mkM (pl) : ∀ (m : LV) t, ∀ x ∈ k.mkM pl t m, C.Z x
  | _ :: l, _ => List.forall_mem_cons.mpr ⟨Z_h (one_h ..), Z_mkM pl l _⟩
  | [], _ => nofun
/-- padded rounds: d words, one coin -/
theorem mrep {sw j pl t d N b lab} {F : ℕ → M → List M → Tm → M} {st : List Q → AV Q n → Msg → Q → AV Q n} {B : LV × M → ℕ → GM (LV × M)} (p : C.PadOK n S k sw j pl (cnt pl t) (d * N)) (pre : LV)
    (e : ∀ x i s, B x i s = rcv d >>= fun m => k.f.ch b >>= fun r => pure ((x.1 ++ [r], F i x.2 (k.mkM pl s m) r), adv pl s m.length))
    (h : ∀ i rs v V ms m r, rs.length = pre.length + i → C.Rr S v V → (∀ u < d, C.Rr S (gm ms u) (AV.M (n := n) sw (j + d * i) (C.dK m) u)) → C.Rr S (F i v ms r) (st rs V m (C.D r))) {v V} (x : C.Rr S v V) :
    C.Tr γ ((R N).foldlM B ([], v) t) (roundsL lab ((C.c.src k.f.X).ch b) (fun _ => 2 * d) st N (C.dl pre) V)
      fun a b => b.1 = C.dl (pre ++ a.1.1) ∧ a.1.1.length = N ∧ C.Rr S a.1.2 b.2 ∧ a.2 = adv pl t (d * N) := by
  rw [fold_R]
  refine TK.mono (tr_rep (I := fun i (a : (LV × M) × MS) (b : List Q × AV Q n) => i ≤ N → b.1 = C.dl (pre ++ a.1.1) ∧ a.1.1.length = i ∧ C.Rr S a.1.2 b.2 ∧ a.2 = adv pl t (d * i))
    (fun i a y z => ?_) N 0 _ _ _ fun _ => ⟨by simp, rfl, x, (adv_0 ..).symm⟩) fun _ _ y => by rw [zero_add] at y; exact y le_rfl
  rw [e]
  refine tr_snd fun m l => tr_ch fun r => tr_ret fun u => ?_
  obtain ⟨z1, z2, z3, z4⟩ := z (by omega)
  have := Nat.mul_le_mul_left d u
  exact ⟨by simp [z1, dl], by simp [z2], h i _ _ _ _ _ r (by simp [z1, dl, z2]) z3 fun u o => (p.sub (d * i) ⟨by rwa [Nat.mul_succ] at this, rfl, by rw [z4, cnt_adv]⟩).rr (l ▸ o) o (dK_enc _ _), by rw [z4, adv_adv, l, Nat.mul_succ]⟩
theorem mrounds {sw j j' pl t N lab} (p : C.PadOK n S k sw j pl (cnt pl t) (2 * N)) (pre : LV) (e : j = j' + 2 * pre.length) {v V} (x : C.Rr S v V) :
    C.Tr γ (k.rounds pl N v t) (roundsL lab ((C.c.src k.f.X).ch 1) (fun _ => 4) (fun rs (v : AV Q n) m r => AV.M sw (j' + 2 * rs.length) (C.dK m) 0 + r • (v + AV.M sw (j' + 2 * rs.length) (C.dK m) 1 + r • AV.M sw (j' + 2 * rs.length) (C.dK m) 1)) N (C.dl pre) V)
      fun a b => b.1 = C.dl (pre ++ a.1.1) ∧ a.1.1.length = N ∧ C.Rr S a.1.2 b.2 ∧ a.2 = adv pl t (2 * N) := by
  refine mrep (d := 2) (F := fun _ v m r => dvM [(r, v + gm m 1), (fr r 1, gm m 1)] (gm m 0) []) p pre (fun x i s => ?_) (fun i rs v V ms m r l a b => ?_) x
  · simp only [gm_bind, rv_eq, gm_liftM, G.assoc, G.pure_bind, Mk.quad, gm_pure]; rfl
  · have b0 := b 0 (by omega); have b1 := b 1 (by omega)
    rw [show j' + 2 * rs.length = j + 2 * i by omega]
    exact ⟨b0.1.lin _, fun s x => by rw [ev_lin s (by simp [a.1.add b1.1, b1.1])]; simp only [AV.add_v, AV.smul_v, a.2 s x, b0.2 s x, b1.2 s x]; simp; ring⟩
end Cx
end TowerProofs.ReferenceVerifier
