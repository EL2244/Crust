import TowerProofs.NlChecks
/-! NL: radix rounds, instance rounds, one layer. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open IP CellTableRel NL
attribute [local irreducible] instFintypeQ
namespace GeneratorTree
open Cx
open FamilyFormats (Cell0 Bn)
variable {π : FamilyFormats.Par} {α β γ : Type} {ρ : ℕ → Q} {sd : Bn π} {j : ℕ} {s : NL} (md : s.md = 15) (cb : s.CB = cbQ)
local notation "C0" => cx π ρ
noncomputable abbrev ch (π : FamilyFormats.Par) (x a : ℕ) := (cA π).rd (lgb a + x) (· 0)
theorem mx8 : s.mx ≤ 8 := min_le_right ..
theorem gx_ok {a b} (h : gb a = b ∧ b ≤ 56) : s.gx a = b + s.mx ∧ s.gx a ≤ 64 := by have := mx8 (s := s); unfold gx; omega
include md in
theorem tr_step {ζ L b b' lag len} {φ : (ℕ → Q) → ζ} {f : LV × LV → GK α} {p : List Q → ζ → IP _ _ β} {R} (hb : b = b' ∧ b ≤ 64)
    (h : ∀ y m (c : Cell0 π), Got ρ L b y m c → Tr γ ρ sd j (f y) (p m (φ ((cA π).wd ((cA π).cw c)))) R) : Tr γ ρ sd j (s.step L b lag >>= f) (send len fun m => chal ((cA π).rd b' φ) (p m)) R :=
  hb.1 ▸ tk_step md hb.2 fun y m c G n l k o x z => by show Run _ _ _ _ _ _ _ (adv m c ((chal _ (p m)).andThen k)); rw [G.chal]; exact h y m c G n l k o x z
include md in
theorem tr_step0 {ζ b b'} {φ : (ℕ → Q) → ζ} {f : LV × LV → GK α} {p : ζ → IP _ _ β} {R} (hb : b = b' ∧ b ≤ 64)
    (h : ∀ y m (c : Cell0 π), Got ρ 0 b y m c → Tr γ ρ sd j (f y) (p (φ ((cA π).wd ((cA π).cw c)))) R) : Tr γ ρ sd j (s.step 0 b >>= f) (chal ((cA π).rd b' φ) p) R :=
  hb.1 ▸ tk_step md hb.2 fun y m c G n l k o x z => by beta_reduce; rw [G.chal]; exact h y m c G n l k o x z
include md in
theorem tr_stepc {ζ L b b' len} {φ : (ℕ → Q) → ζ} {f : LV × LV → GK α} {P : List Q → Prop} {_ : ∀ m, Decidable (P m)} {p : List Q → ζ → IP _ _ β} {R} (hb : b = b' ∧ b ≤ 64)
    (h : ∀ y m (c : Cell0 π), Got ρ L b y m c → Tr γ ρ sd j (f y) (check (P m) (p m (φ ((cA π).wd ((cA π).cw c))))) R) : Tr γ ρ sd j (s.step L b >>= f) (send len fun m => check (P m) (chal ((cA π).rd b' φ) (p m))) R :=
  hb.1 ▸ tk_step md hb.2 fun y m c G n l k o x z => by
    have := h y m c G n l k o x z
    show Run _ _ _ _ _ _ _ (adv m c ((check _ (chal _ (p m))).andThen k)); unfold check at this ⊢; split_ifs at this ⊢; exacts [by rwa [G.chal], this]
theorem tr_map {δ} {m : GK α} {p : IP _ _ β} {R} {R' : α → δ → Prop} {ψ : β → δ} (h : Tr γ ρ sd j m p R) (g : ∀ a b, R a b → R' a (ψ b)) : Tr γ ρ sd j m (p.bind fun b => .ret (ψ b)) R' := by
  have := Tr.bind (f := pure) h fun a b r => tr_ret (g a b r); rwa [bind_pure] at this
include md cb
theorem rr_tr {ι} (e) (f : ι → ℕ) : ∀ (I : List ι) v l, (∀ i ∈ I, (f i ≤ 5 ∧ f i ≤ e * (f i - 1)) ∧ 2 ≤ e * (f i - 1) ∧ e * (f i - 1) ≤ 9) → Tr γ ρ sd j (I.mapM fun i => s.rnd (f i) e) (rr dK (ch π s.mx) rad e (I.map f) v l) ((C0).RRs (I.map f) v l)
  | [], v, l, _ => tr_ret ⟨rfl, by simp [dl], by simp [dl], .nil⟩
  | i :: I, v, l, h => by
    obtain ⟨h1, h2, h3⟩ := h i (.head _)
    rw [List.mapM_cons, List.map_cons, rr, rnd]; simp only [bind_assoc, pure_bind]
    obtain ⟨h0, h1⟩ := h1; generalize f i = m at *; generalize e * (m - 1) = n at *
    refine tr_step md (gx_ok (by interval_cases n <;> decide)) fun y M c G => Tr.bind (rr_tr e f I _ _ fun i m => h i (.tail _ m)) fun L o ⟨a1, a2, a3, a4⟩ => tr_ret ?_
    have p := pows_eq (C := C0) (co y 0) (n - 1) (by omega)
    rw [← pows, G.co (by omega)] at *
    have ad : ∀ d < m, s.ad m d = rad.a m d := fun d _ => if_congr Iff.rfl rfl (om_eq cb (by omega))
    have w : (C0).dl ((NL.R n).map fun i => g (pows (co y 0) (n - 1)) (i + 1) + .con (qs ((NL.R m).map fun d => s.ad m d * qp (List.replicate (i + 1) (s.om d))))) =
        (List.range n).map fun i => (C0).D (co y 0) ^ (i + 1) + ∑ e ∈ range m, rad.a m e * rad.om e ^ (i + 1) := List.map_map.trans (List.map_congr_left fun i u => by
      have := List.mem_range.mp u
      rw [Function.comp, D_add, p.2 _ (by omega), D_con, qs_eq]
      exact congrArg _ ((sum_R m _).trans (sum_congr rfl fun d x => by have := mem_range.mp x; rw [ad d this, qp_eq, List.prod_replicate, om_eq cb (by omega)]; rfl)))
    have l1 : ∀ d < m, (C0).D (g ((NL.R m).map fun d => sm (List.zipWith .sc (s.lag m d) (pows (co y 0) (n - 1)))) d) = rad.L m ((C0).D (co y 0)) d := fun d u => by
      have := lag_eq cb (by omega) u ((C0).D (co y 0))
      rw [NL.R, g_map _ u, D_sm, sc_hor _ _ _ 0 fun i t => ⟨by omega, by rw [p.2 i (by omega), zero_add]⟩, pow_zero, one_mul, this.2]
    refine ⟨congrArg _ a1, ?_, ?_, .cons ⟨by simp [NL.R], by simp [NL.R], fun d u => ⟨l1 d u, ?_⟩⟩ a4⟩
    · rw [a2, add_assoc]; refine congrArg _ (congrArg (· + _) ?_)
      rw [D_ipk _ _ n (by simp [NL.R])]
      exact sum_congr rfl fun i u => by have := mem_range.mp u; rw [D_g, w, NL.R, g_map _ this, G.ms (by omega)]; simp [this]
    · rw [a3, ← w]; simp [dl]
    · rw [Rad.P, ← l1 d u, ← ad d u, div_eq_inv_mul]; simp [g, NL.R, show d < m from u]
def qB (s : NL) (a : St) (b : ℕ) : GK St := do
    let b := 2 * b; let ne := if b + 1 < s.NI then 9 else 3; let y ← s.step (2 * ne - 2) (s.gx (if ne = 9 then 4 else 2)); let (p, q) := (co y 0, co y 1); let xp := [1, p, fr p 1]; let yp := [1, q, fr q 1]; let rr := g a.r b * g a.r (b + 1)
    let u := (List.range' 1 (ne - 1)).map fun i => g xp (i % 3) * g yp (i / 3) + if i < 3 then g a.r b else if i % 3 > 0 then rr else g a.r (b + 1)
    pure { a with v := ipk u ((NL.R (ne - 1)).map (ms y)) :: a.v, pw := a.pw ++ u, r := (a.r.set b p).set (b + 1) q }
theorem layer_eq (c x a l) : s.layer c x a l = (NL.R ((s.NI + 1) / 2)).foldlM (qB s) a >>= fun a => ((NL.R 6).mapM fun _ => s.rnd 4 3) >>= fun L => s.step 2 (s.gx 4) >>= fun y =>
    let hp := t3 (L.map (·.P)); let lp := t3 ((L.drop 3).map (·.P)); let u := if l = 3 then s.uTop c hp lp else s.uLow l a.w a.hi a.lo hp lp; let hi := t3 (L.map (·.L)); let f := fun i => (L.map (·.L)).getD i []
    let lo := [co y 0, u * ms y 0, u, co y 0 + u * ms y 0 + u, co y 1].map fun z => tn (tn (f 3) (f 4)) (tn (f 5) [z]); let y8 := bt ((NL.R 3).map fun i => [1, co y (3 + i)]) 0 3; let pb := tn y8 [co y 2] ++ tn (y8.take s.xq) [co y 6]
    pure ⟨(if l = 3 then [ipk pb (1 :: x.take 4 ++ [.con (ek s.id)]), ipk (pb.drop 8) (x.drop 4)] else []) ++ co y 0 * ms y 0 :: L.map (·.v) ++ a.v, a.pw ++ L.flatMap (·.w) ++ [g hi 63 * g (lo.getD 0 []) 63], a.r, a.rs ++ [a.r], s.pull l a.w hi lo, hi, lo,
      if l = 3 then (lo.take 3).flatMap fun z => (z.take 44).map (· * g hi 62) else a.cs, if l = 3 then pb else a.pb⟩ := by
  unfold layer qB uTop uLow pull; rfl
attribute [local irreducible] NL.step gb gx NL.mx lgb Coin.rd cA
attribute [local irreducible] Tr in
theorem q2_tr : ∀ (r d : LV) (a : St) k v l, a.r = d ++ r → d.length = 2 * k → d.length + r.length = s.NI → v = ((C0).dl a.v).sum → l = (C0).dl a.pw →
    Tr γ ρ sd j ((List.range' k ((r.length + 1) / 2)).foldlM (qB s) a) (q2 dK (ch π s.mx 2) ((cA π).rd (6 + s.mx) fun w => (w 0, w 1)) ((C0).dl r) v l)
      fun a' o => ∃ n v pw, a' = { a with v := v, pw := pw, r := d ++ n } ∧ n.length = r.length ∧ o = ((C0).dl n, ((C0).dl v).sum, (C0).dl pw)
  | [], d, a, k, _, _ => by rintro e - - rfl rfl; exact tr_ret ⟨[], _, _, by rw [← e], rfl, rfl⟩
  | [x], d, a, k, _, _ => by
    rintro e l n rfl rfl
    have g0 : g a.r (2 * k) = x := by simp [e, g, ← l]
    simp only [List.length_singleton] at n
    rw [show (C0).dl [x] = [(C0).D x] from rfl, q2]
    simp only [List.length_singleton, Nat.reduceAdd, Nat.reduceDiv, List.range'_one, List.foldlM_cons, List.foldlM_nil, bind_pure, qB, if_neg (show ¬ 2 * k + 1 < s.NI by omega), g0]
    refine tr_step md (gx_ok (by decide +kernel)) fun y m c G => ?_
    refine tr_ret ⟨[co y 0], _, _, by rw [e, ← l]; simp [List.set_eq_of_length_le]; exact ⟨rfl, rfl⟩, rfl, ?_⟩
    simp [G.co, G.ms, dl, TowerProofs.dot, sum_range_succ, List.range_succ, List.range', TowerProofs.cw, ipk, NL.R, g, add_comm, Cx.D]
  | x :: z :: r, d, a, k, _, _ => by
    rintro e l n rfl rfl
    have g0 : g a.r (2 * k) = x ∧ g a.r (2 * k + 1) = z := by simp [e, g, ← l]
    simp only [List.length_cons] at n
    rw [show ((x :: z :: r).length + 1) / 2 = (r.length + 1) / 2 + 1 by simp; omega, List.range'_succ, List.foldlM_cons]
    rw [qB, show (C0).dl (x :: z :: r) = (C0).D x :: (C0).D z :: (C0).dl r from rfl, q2]; simp only [if_pos (show 2 * k + 1 < s.NI by omega), g0, bind_assoc, pure_bind]
    refine tr_step md (gx_ok (by decide +kernel)) fun y m c G => ?_
    refine tr_map (q2_tr r (d ++ [co y 0, co y 1]) _ (k + 1) _ _ (by simp [e, ← l]) (by simp; omega) (by simp; omega) ?_ ?_) ?_
    · simp [G.co, G.ms, dl, TowerProofs.dot, sum_range_succ, List.range_succ, List.range', TowerProofs.cw, ipk, NL.R, g, Cx.D]; ring
    · simp [G.co, dl, List.range_succ, List.range', TowerProofs.cw, g, Cx.D]
    rintro _ _ ⟨t, v, pw, rfl, u, rfl⟩
    exact ⟨co y 0 :: co y 1 :: t, v, pw, by simp, by simp [u], by simp [G.co, dl]⟩
variable (π ρ s) in
/-- the state after layer l against the output of NL.core -/
def RC (x : LV) (l : ℕ) (a a' : St) (X : Co Q) : Prop := ∃ pb : LV, a'.r.length = s.NI ∧ X.r = (C0).dl a'.r ∧ a'.rs = a.rs ++ [a'.r] ∧ X.l = (C0).dl a'.pw ∧ a'.pw ≠ [] ∧ (C0).In a'.hi a'.lo X.k X.E X.c1 ∧ a'.w = s.pull l a.w a'.hi a'.lo ∧
  (pb.length ≤ 16 ∧ ∀ i < 16, (C0).D (g pb i) = if i < 8 + s.xq then X.c2 * X.mo i else 0) ∧ a'.cs = (if l = 3 then (a'.lo.take 3).flatMap fun z => (z.take 44).map (· * g a'.hi 62) else a.cs) ∧ a'.pb = (if l = 3 then pb else a.pb) ∧
  ((C0).dl a'.v).sum = X.v + if l = 3 then (C0).D (ipk pb (1 :: x.take 4 ++ [.con (ek s.id)])) + (C0).D (ipk (pb.drop 8) (x.drop 4)) else 0
omit md cb in
theorem pb_ok {Y : LV} {a b : Tm} {n} (l : Y.length = 8) : (tn Y [a] ++ tn (Y.take n) [b]).length ≤ 16 ∧ ∀ i < 16, (C0).D (g (tn Y [a] ++ tn (Y.take n) [b]) i) = if i < 8 + n then 1 * ((if i < 8 then (C0).D a else (C0).D b) * (C0).D (g Y (i % 8))) else 0 := by
  have t : ∀ (u : LV) w i, (C0).D (g (tn u [w]) i) = (C0).D w * (C0).D (g u i) := fun u w i => by rw [D_tn (m := 1) _ rfl one_pos, Nat.div_one, Nat.mod_one, mul_comm]; rfl
  refine ⟨by simp [tn_len, l]; omega, fun i _ => ?_⟩
  by_cases u : i < 8
  · rw [if_pos (by omega), if_pos u, Nat.mod_eq_of_lt u, one_mul, ← t]; exact congrArg _ (List.getD_append _ _ _ _ (by simp [tn_len, l, u]))
  · rw [show g (_ ++ _) i = g (tn (Y.take n) [b]) (i - 8) from (List.getD_append_right _ _ _ _ (by simp [tn_len, l]; omega)).trans (by simp [tn_len, l, g]), t, if_neg u, show i % 8 = i - 8 by omega]
    split
    · rw [one_mul, show g (Y.take n) (i - 8) = g Y (i - 8) by simp [g, List.getElem?_take_of_lt (show i - 8 < n by omega)]]
    · rw [show g (Y.take n) (i - 8) = 0 from List.getD_eq_default _ _ (by simp; omega)]; exact mul_zero _
attribute [local irreducible] pull uTop uLow
theorem core_tr {cq ZN H nr inst G o xq} (c x) {a : St} {l U v} (la : a.r.length = s.NI) (hv : v = ((C0).dl a.v).sum)
    (hU : ∀ hp lp P, (C0).Two hp lp P → (C0).D (if l = 3 then s.uTop c hp lp else s.uLow l a.w a.hi a.lo hp lp) = TowerProofs.dot 4096 P U) :
    Tr γ ρ sd j (s.layer c x a l) ((nlQ (cA π) cq s.NI ZN H nr inst G o xq s.mx).core dK ((C0).dl a.r) U v ((C0).dl a.pw)) (RC π ρ s x l a) := by
  rw [layer_eq md cb, hv, NL.R, List.range_eq_range', ← la]
  refine Tr.bind (q2_tr md cb a.r [] a 0 _ _ rfl rfl (by simpa using la) rfl rfl) ?_
  rintro _ _ ⟨n, v, pw, rfl, ln, rfl⟩
  refine Tr.bind (rr_tr md cb 3 (fun _ => 4) (List.range 6) _ _ (by simp)) fun L o h => ?_
  refine tr_step md (gx_ok (by decide +kernel)) fun y m z G => ?_
  refine tr_ret ?_
  have P := (six h rfl (F := (·.P)) (fun _ _ r => ⟨r.2.1, fun d u => (r.2.2 d u).2⟩) 0).1
  have E := fun t => (six h rfl (F := (·.L)) (fun _ _ r => ⟨r.1, fun d u => (r.2.2 d u).1⟩) t).2
  have u := hU _ _ _ P
  have b := bt_eq (C := C0) (f := (NL.R 3).map fun i => [1, co y (3 + i)]) (F := mon (List.ofFn fun i : Fin 3 => (cA π).wd ((cA π).cw z) (3 + i))) (by simp [NL.R, List.range_succ, mon, dl, G.co]) 7 0 3 (by omega) (by simp [NL.R])
  dsimp only [List.nil_append, nlQ] at u ⊢
  generalize ite (l = 3) (s.uTop ..) _ = t at u ⊢
  refine ⟨_, ln.trans la, rfl, rfl, ?_, by simp, ⟨rfl, fun k a => ?_⟩, rfl, ⟨(pb_ok (π := π) (ρ := ρ) (Y := bt ((List.range 3).map fun i => [1, co y (3 + i)]) 0 3) b.1).1, fun i a => ?_⟩, rfl, rfl, ?_⟩
  · have := (E (co y 0)).2.2 4095 (by omega); rw [s4_top] at this
    simp only [h.2.2.1, dl, List.map_append, List.map_cons, List.map_nil, D_mul, List.getD_cons_zero]
    exact congrArg _ (congrArg (· :: []) ((congrArg₂ _ (G.co (by omega)) rfl).trans this.symm))
  · have E' : ∀ t c, c = (C0).D t → (C0).Two _ _ fun x => c * wt rad.L o.1 x := fun t c e => e ▸ E t
    interval_cases k <;> exact E' _ _ (by simp [← u, G.co, G.ms])
  · exact ((pb_ok b.1).2 i a).trans (if_congr Iff.rfl (congrArg _ (congrArg₂ _ (if_congr Iff.rfl (G.co (i := 2) (by omega)).symm (G.co (i := 6) (by omega)).symm) (b.2 _ (Nat.mod_lt _ (by omega))))) rfl)
  · split_ifs <;> simp [h.2.1, dl, G.co, G.ms] <;> ring
end GeneratorTree
end TowerProofs.ReferenceVerifier
