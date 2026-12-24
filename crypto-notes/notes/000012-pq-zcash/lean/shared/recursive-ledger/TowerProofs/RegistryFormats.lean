import TowerProofs.RegistryBuild
import TowerProofs.CoinUniform
import TowerProofs.VerifierTermSafe
import TowerProofs.ReferenceFollows
import TowerProofs.SkipLayers
import TowerProofs.UniversalVerifier
/-! Format by format: for an unmasked lane format the registered tree is VQ; it is sound for the rows and accepted whenever the parent's rows hold. -/
namespace TowerProofs.ReferenceVerifier
open Fmt WeightExact
variable {Msg Cell : Type} [Fintype Cell] (C : Cx Msg Cell) {u : Fmt} {P : SlotProgramsModel.Prog} {TB : T2 Q} {q r p s}
/-- f is what a parent verifies as u: u itself, or the alternative j of a universal u whose bits are one-hot -/
def Pick (tv : ℕ → List (List Q) → Q) (ρ : ℕ → Q) (u f : Fmt) : Prop := f = u ∨ ∃ j < u.al.length, f = u.pick j ∧ (∀ i < u.al.length, ρ (2 + i) = if i = j then 1 else 0) ∧
  ∀ t ∈ u.al, ∀ F, (∀ y, vx F 5 y = 0) → tv t.1 F = 0
theorem hls_pick {j} : ∀ {l g0 q r L s}, C.HLs (u.pick j) l g0 q r L s → C.HLs u l g0 q r L s
  | _, _, _, [], _, [], ⟨h, k⟩ => ⟨⟨h.1, h.2, h.3, h.4, h.5⟩, k⟩
  | _, _, _, _ :: _, _, _ :: _, ⟨h, k⟩ => ⟨⟨h.1, h.2, h.3, h.4, h.5⟩, hls_pick k⟩
theorem runU {f} (k : Pick C.tv C.ρ u f) (h : Good f P TB q r p s) (t : Tabs f P TB C.tv) : ∃ o, C.Run (VQ C.c C.dK f P TB q r p s) u.ref (C.x, o) := by
  obtain ⟨a, b, c, d, e⟩ := premQ (γ := Msg × List (List Q) × (ℕ → Q)) C h t
  obtain rfl | ⟨j, l, rfl, x, z⟩ := k
  · refine Cx.run_vf h.lv.1 a b ?_ (e _)
    unfold layQ; split_ifs with l
    · exact Cx.plainG_tr l (c l)
    · rw [Fmt.layG, if_neg l]; exact Cx.skip_tr (d (by simpa using l))
  · have n := h.num
    have o : j < u.al.length ∧ ∀ i < u.al.length, C.D (g (vars 2 u.al.length) i) = if i = j then 1 else 0 := ⟨l, fun i m => by rw [← x i m, Cx.D_g, Cx.dl_vars]; simp [Cx.vals, m]⟩
    refine Cx.run_vf (f := u) h.lv.1 (hls_pick C a) b ?_ fun S v w => ?_
    · unfold layQ; split_ifs with l
      · exact Cx.plainG_tr (f := u) l ⟨(c l).1, (c l).2, (c l).3⟩
      · have d := d (by simpa using l)
        rw [Fmt.layG, if_neg (show ¬ u.pl = true from l)]; exact Cx.skip_tr (f := u) ⟨d.1, d.2, d.3, d.4, d.5⟩
    · have e : words C.dK (u.pick j) C.x = C.dl S := List.ext_getElem (by simp [words, R, Cx.dl, v, Fmt.pick]) fun i l k => by
        have l : i < u.ns := by simpa [Cx.dl, v] using k
        simp [words, R, Cx.dl, w i l, g, v, l]
      have T := Cx.HT.uni o z (hT C h.fit h.ok t.p _ (S := S) (v ▸ n.2.2.2.2.2.2.2.1))
      have cl : P.clm.length = u.clm.length := n.2.2.2.2.2.2.2.2.trans (by simp [Fmt.pick])
      unfold midQ; rw [e]; split_ifs with y
      · exact Cx.klane0_tr T (by simp [← cl, y])
      · exact Cx.klane_tr T (Cx.HK.uni o (hK C h.fit h.nd t.ml _ _)) (by simpa [← cl] using y)
theorem Cx.Run.map {α β} {p : IOP Msg Cell Msg α} {l a} (φ : α → β) (h : C.Run p l a) : C.Run (p.bind fun a => .ret (φ a)) l (φ a) := by
  induction h with
  | ret => exact .ret
  | snd _ i => exact .snd i
  | snd2 _ i => exact .snd2 i
  | nonce _ i => exact .nonce i
  | coin _ i => exact .coin i
  | com _ i => exact .com i
  | stm _ i => exact .stm i
  | lag _ i => exact .lag i
  | opn0 _ i => exact .opn0 i
  | opn _ i => exact .opn i
  | chk _ i => exact .chk i
  | nz _ i => exact .nz i
theorem hi_len {π n0 B} {N : BlakeCipher.NF π n0} {f tv ρ x S nr v n} : ∀ l st pe rd off rts, Hi B N f tv ρ (x, S) l st pe rd off rts → .stm nr v n ∈ l → S.length = n
  | .stm .. :: l, _, _, _, _, _, ⟨_, _, _, ⟨_, _, _, _, b⟩, h⟩, m => (List.mem_cons.1 m).elim (fun e => by cases e; simpa [vals] using congrArg List.length b) (hi_len l _ _ _ _ _ h)
  | .snd .. :: l, _, _, _, _, _, h, .tail _ m | .lag _ :: l, _, _, _, _, _, ⟨_, _, h⟩, .tail _ m | .com :: l, _, _, _, _, _, ⟨_, _, _, h⟩, .tail _ m | .coin .. :: l, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, h⟩, .tail _ m
  | .opn .. :: l, _, _, _, _, _, ⟨_, h⟩, .tail _ m | .chk _ :: l, _, _, _, _, _, ⟨_, h⟩, .tail _ m | .nz _ :: l, _, _, _, _, _, ⟨_, h⟩, .tail _ m => hi_len l _ _ _ _ _ h m
end TowerProofs.ReferenceVerifier
namespace TowerProofs.SlotProgramsModel.Rgs
open TowerProofs.BlakeCipher hiding words
open TowerProofs.ReferenceVerifier Leaf WeightExact
variable {π : BlakeCipher.Par} {κ : FamilyFormats.Par} {n0 : Nat} {Cert : Type} {b : Build π n0 Cert} (r : Rgs b κ)
def dK0 (m : List TowerField.K) (i : ℕ) : Q := (toQ m).getD i 0
/-- common and own words of a client, in pairs -/
def wds {X : Type} : Kind X → ℕ × ℕ | .m _ => (0, 1) | .s _ | .S _ | .z _ => (1, 3) | .v _ => (1, 6) | .x _ | .y .. | .j .. => (1, 2) | _ => (0, 0)
def BrAt (x : b.N.X) : Prop := ∀ B a, (∀ z y y', B (z, y) → B (z, y') → y = y') → Ex B b.N x (iop r.VT r.tv (r.ns x) (r.body x) (r.par x).toArray 0 []) (b.N.fd x) [] 0 [] [] a →
  ∃ a', Ex B b.N x (b.p x) (b.N.fd x) [] 0 [] [] a' ∧ b.st a' = toD a.1
/-- a format for which both ends are proved; agree, good (levels, layout) are decidable checks -/
structure Closed (x : b.N.X) (ε : ℝ) where
  (f u : ReferenceVerifier.Fmt)
  TB : T2 Q
  q : ReferenceVerifier.Lv
  l : List ReferenceVerifier.Lv
  p : LvC ⊕ UdC
  s : List LvC
  pk : List TowerField.K × List (List Q) × (ℕ → Q) → b.α
  ce : ℕ → Cert
  good : ReferenceVerifier.Good f (r.P x) TB q l p s
  tabs : Tabs f (r.P x) TB r.tv
  eps : 1 / 2 ^ (128 + f.X) ≤ ε
  tree : b.p x = (VQ (coin0 n0) dK0 f (r.P x) TB q l p s).bind fun o => .ret (pk o)
  st : ∀ o, b.st (pk o) = toD (words dK0 f o.1)
  ext : ∀ T o, r.E x T (pk o) = (List.range (2 ^ f.gg)).map fun al =>
    ⟨(kl f).cl (((coin0 n0).core f.X dK0 ((kl f).sys (r.P x)) (f.LN + 10) (lv0 (coin0 n0) dK0 f q p) (lvs (coin0 n0) dK0 f 1 l s)).X T o) al, pubV f (words dK0 f o.1) al, 0, 0, 0, ce⟩
  kind : b.R.nc x = 2 ^ f.gg ∧ f.ns = f.nm + 2 ^ f.gg * f.np ∧ f.nm = 2 * (wds (b.R.kind x)).1 ∧ f.np = 2 * (wds (b.R.kind x)).2 ∧ 0 < f.np
  agree : ∃ vid th ptr V, agree r.VT vid th ptr V (r.ns x) n0 (r.par x).length (r.body x) u.ref = true
  shape : (∀ t nw q v, .opn t nw q v ∈ u.ref → nw % 4 = 0) ∧ ∃ v, .stm 1 v f.ns ∈ u.ref
  pick : ∀ ρ, vals ρ 0 (r.par x).length = r.par x → Pick r.tv ρ u f
variable {r} {x : b.N.X} {ε : ℝ}
theorem Closed.br (c : r.Closed x ε) (Z : Zx r.tv) : r.BrAt x := fun B a fn e => by
  obtain ⟨_, _, _, _, g⟩ := c.agree; obtain ⟨w, v, m⟩ := c.shape
  obtain ⟨ρ, y, u, h⟩ := agree_sound (cell_ex fn) Z g e
  obtain ⟨o, k⟩ := runU (cx0 n0 r.tv ρ y) (c.pick ρ u) c.good c.tabs
  refine ⟨c.pk (y, o), c.tree ▸ run_ex (cx0_std n0 _ _ _) (k.map _ c.pk) w _ _ _ _ _ h, ?_⟩
  have s := hi_stm _ _ _ _ _ _ h m; have n := hi_len _ _ _ _ _ _ h m
  rw [c.st, ← s]; rw [← s, List.length_take] at n
  exact congrArg _ (List.ext_getElem (by simp [words, R]; omega) fun i _ t => by
    have : i < (toQ y).length := by simp at t; omega
    simp [words, R, dK0, this])
theorem toD_rows (w : ℕ → Q) (m n) : ∀ K, toD ((List.range (2 * m + K * (2 * n))).map w) =
    toD ((List.range (2 * m)).map w) ++ ((List.range K).map fun a => toD ((List.range (2 * n)).map fun k => w (2 * m + a * (2 * n) + k))).flatten
  | 0 => by simp
  | K + 1 => by
    rw [Nat.succ_mul K, ← add_assoc, List.range_add, List.map_append, (toD_ok (m + K * n) _ (by simp; ring)).2.2, toD_rows w m n K, List.range_succ, List.map_append, List.flatten_append, List.map_map]
    simp [Function.comp_def]
theorem Closed.rbr (c : r.Closed x ε) (n : 1024 ≤ n0) (hV : ∀ g, g.1.2 = Rows.E g.1.1 → b.V g) : (r.build.p x).Safe ε (fun T a => r.Valid x a (r.E x T a)) [] := by
  show (b.p x).Safe _ _ _
  rw [c.tree]
  refine (IOP.safe_bind _ _ _).mpr (IOP.Safe.mono c.eps (fun T o _ y => ?_) (safeQ dK0 c.good (by show 4096 ≤ 1 + 4 * n0; omega) c.tabs))
  show r.Valid x _ _
  obtain ⟨k1, k2, k3, k4, k5⟩ := c.kind
  have ne : b.R.kind x ≠ .r1 := fun e => by rw [e] at k4; exact k5.ne' k4
  have y := fun al (m : al ∈ List.range (2 ^ c.f.gg)) => y.2 al (List.mem_range.mp m)
  rw [c.ext]
  refine ⟨⟨dg (dK0 o.1 0) (dK0 o.1 1), (List.range (2 ^ c.f.gg)).map fun a => toD ((List.range c.f.np).map fun k => dK0 o.1 (c.f.nm + a * c.f.np + k)), ?_, by simp [k1], ?_⟩, fun g m => hV g ?_, fun g m => ?_⟩
  · rw [c.st, words, R, k2, k3, k4, toD_rows]; congr 1
    revert k4; cases b.R.kind x <;> intro k4 <;> first | rfl | exact (k5.ne' k4).elim
  · refine List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun al m => .inr ⟨ne, ?_⟩))
    have l := Nat.mul_le_mul_right c.f.np (Nat.succ_le_of_lt (List.mem_range.mp m))
    rw [Nat.succ_mul] at l
    have w : ∀ i < c.f.ns, (words dK0 c.f o.1).getD i 0 = dK0 o.1 i := fun i t => by simp [words, R, t]
    have a : ∀ k < c.f.np, dK0 o.1 (c.f.nm + al * c.f.np + k) = pubV c.f (words dK0 c.f o.1) al (c.f.nm + 1 + k) := fun k t => by
      rw [pubV, if_neg (by omega), if_pos (by omega), w _ (by omega)]; congr 2; omega
    have d : ∀ k < c.f.nm, dK0 o.1 k = pubV c.f (words dK0 c.f o.1) al (k + 1) := fun k t => by rw [pubV, if_pos (by omega), w _ (by omega)]; rfl
    rw [List.map_congr_left fun k t => a k (List.mem_range.mp t)]
    refine ⟨?_, ?_, (y al m).2⟩
    · simp only; generalize pubV c.f (words dK0 c.f o.1) al = z
      rw [k3, k4]; revert k4; cases b.R.kind x <;> intro k4 <;> first | rfl | exact (k5.ne' k4).elim
    · revert k3 k4; cases b.R.kind x <;> intro k3 k4 <;> first | rfl | exact (k5.ne' k4).elim | (rw [d 0 (k3 ▸ Nat.two_pos), d 1 (k3 ▸ Nat.one_lt_two)])
  · obtain ⟨_, m1, m2⟩ := List.mem_flatMap.mp m
    obtain ⟨al, m3, rfl⟩ := List.mem_map.mp m1
    obtain ⟨i, -, e⟩ := List.mem_filterMap.mp m2
    obtain ⟨d, e', rfl⟩ := Option.map_eq_some_iff.mp e
    exact Rows.n4_sound _ _ ((y al m3).1 i d e')
  · unfold kg at m; split at m
    · exact (ne ‹_›).elim
    · cases m
/-- By format: closed, or the two ends as hypotheses. The gates are true calls of the real compression function (hV). -/
theorem nodes (Z : Zx r.tv) (n : 1024 ≤ n0) (hV : ∀ g, g.1.2 = Rows.E g.1.1 → b.V g)
    (h : ∀ x, Nonempty (r.Closed x ε) ∨ r.BrAt x ∧ (r.build.p x).Safe ε (fun T a => r.Valid x a (r.E x T a)) []) :
    r.Br ∧ ∀ x, (r.build.p x).Safe ε (fun T a => r.Valid x a (r.E x T a)) [] :=
  ⟨fun B x => ((h x).elim (fun ⟨c⟩ => c.br Z) (·.1)) B, fun x => (h x).elim (fun ⟨c⟩ => c.rbr n hV) (·.2)⟩
#print axioms nodes
end TowerProofs.SlotProgramsModel.Rgs
