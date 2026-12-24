import TowerProofs.OneTreeCommitment
/-! The word program's commitment: pinned rows over K, the combination Y sent in clear, t columns. -/
open Finset Polynomial Classical
namespace TowerProofs.SlotPrograms
open IP SeededPinCounts
/-- n points, w pinned rows of degree < k, row w = the mask V, r + 1 seeds, agreement As; key = the test of a column's first lanes -/
structure PC (K Qq Msg Cell S : Type) [Field K] where
  (n w k r As t : ℕ)
  pt : Fin n → K
  B : ℕ → K[X]
  key : S → Prop
  dU : S → ℕ → K
  dK : Msg → ℕ → K
  seed : Cell → Fin (r + 1) → K × K
  qch : Cell → Option Qq
  ps : Qq → Fin t → Fin n
variable {K Qq Msg Cell S : Type} [Field K] [Fintype K] [Fintype Qq]
/-- row coefficients, weights, value: the claim v = <A, sum co_i f_i> -/
abbrev Cl (K : Type) := (ℕ → K) × (ℕ → K) × K
namespace PC
variable (P : PC K Qq Msg Cell S)
abbrev O := (Fin (P.r + 1) → K × K) × K[X]
def Ag (o : P.O) (x : Fin P.n) (c : S) : Prop := P.key c ∧ o.2.eval (P.pt x) = P.dU c P.w + ∑ i : Fin P.w, zv P.B id o.1 i (P.pt x) * P.dU c i
def Yg (a : Cl K) (y : ℕ → K) (x : Fin P.n) (c : S) : Prop := (cmb P.B P.k y).eval (P.pt x) = ∑ i : Fin P.w, a.1 i * P.dU c i
def ck (o : P.O) (a : Cl K) (y : ℕ → K) (q : Qq) (c : Fin P.t → S) : Prop := a.2.2 = dot P.k a.2.1 y ∧ ∀ j, P.Ag o (P.ps q j) (c j) ∧ P.Yg a y (P.ps q j) (c j)
noncomputable def rd (o : P.O) (z : Cl K × Msg × Qq) : IOP Msg Cell S P.O := readF 0 P.t (fun j => P.ps z.2.2 j) fun c => if P.ck o z.1 (P.dK z.2.1) z.2.2 c then .ret o else .rej
def tl (a : Cl K) : IP Msg Cell (Cl K × Msg × Qq) := send P.k fun y => chal P.qch fun q => ret (a, y, q)
/-- after the commitment and the seeds s -/
noncomputable def V (front : IP Msg Cell (Cl K)) (s : Fin (P.r + 1) → K × K) : IOP Msg Cell S P.O :=
  .send (P.k + P.r) fun g => (front.bind P.tl).andThen (P.rd (s, cmb P.B (P.k + P.r) (P.dK g)))
def Fit (u : Tab S) (o : P.O) (f : ℕ → ℕ → K) : Prop := P.As ≤ #{x : Fin P.n | ∃ c, u x = some c ∧ P.Ag o x c ∧ ∀ i < P.w, P.dU c i = (cmb P.B P.k (f i)).eval (P.pt x)} + P.r
/-- the extractor -/
noncomputable def ex (T : List (Tab S)) (o : P.O) : ℕ → ℕ → K := epsilon (P.Fit (T.headD fun _ => none) o)
/-- it reads keyed columns only -/
theorem ex_key {T T' : List (Tab S)} (h : ∀ x c, P.key c → ((T.headD fun _ => none) x = some c ↔ (T'.headD fun _ => none) x = some c)) (o) : P.ex T o = P.ex T' o := by
  unfold ex; congr 1; funext f; unfold Fit; congr 3; ext x
  simp only [mem_filter, mem_univ, true_and]; exact exists_congr fun c => and_congr_left fun a => h x c a.1.1
variable [Fintype Cell]
structure OK (ε : ℝ) : Prop where
  e0 : 0 ≤ ε
  pt : Function.Injective P.pt
  mon : Mon P.B
  As : P.k + 3 * P.r + 1 ≤ P.As
  w0 : 0 < P.w
  seed : Draw ε ((P.w / Fintype.card K) ^ (P.r + 1) * P.n.choose (P.k + 2 * P.r + 1) / (P.As - (P.r + 1)).choose (P.k + P.r)) fun c => some (P.seed c)
  q : ∃ μ, (∀ I : Finset (Fin P.n), #I < P.As → (pr fun w => ∀ j, P.ps w j ∈ I) ≤ μ) ∧ Draw ε μ P.qch
theorem coin_draw {C α : Type} [Fintype C] {ε δ Φ T} {φ : Cell → C} (d : Draw ε δ fun c => some (φ c)) {k : C → IOP Msg Cell S α} (b : C → Prop) (hb : pr b ≤ δ) (h : ∀ c, ¬ b c → (k c).Safe ε Φ T) :
    (IOP.coin 0 fun c => k (φ c)).Safe ε Φ T := by
  show (_ : ℝ) ≤ _
  rw [card_pr]; gcongr
  exact (pr_mono fun y n => ⟨_, rfl, by_contra fun x => n (h _ x)⟩).trans (d b hb)
variable {P} {ε : ℝ} (h : P.OK ε)
include h
theorem tl_safe {u : Tab S} {o a Φ} (hI : ∀ y, a.2.2 = dot P.k a.2.1 y → #{x : Fin P.n | ∃ c, u x = some c ∧ P.Ag o x c ∧ P.Yg a y x c} < P.As) :
    Safe ε (fun z => IOP.Safe ε Φ (P.rd o z) [u]) (P.tl a) := fun y => by
  obtain ⟨μ, m, d⟩ := h.q
  by_cases e : a.2.2 = dot P.k a.2.1 (P.dK y)
  · refine safe_chal d _ (m _ (hI _ e)) fun q n => readF_safe _ _ _ fun c r => ?_
    rw [if_neg fun x => n fun j => mem_filter.mpr ⟨mem_univ _, c j, r j, x.2 j⟩]; trivial
  · refine safe_chal0 h.e0 fun q => readF_safe _ _ _ fun c _ => ?_
    rw [if_neg fun x => e x.1]; trivial
/-- Round-by-round knowledge for any front that keeps false claims false (hW) and nonzero row vectors nonzero (hN). -/
theorem sound {front} {Rel : (ℕ → ℕ → K) → Prop}
    (hW : ∀ f, ¬ Rel f → Safe ε (fun a => a.2.2 ≠ dot P.k a.2.1 fun c => ∑ i : Fin P.w, a.1 i * f i c) front)
    (hN : ∀ e : ℕ → K, (∃ i < P.w, e i ≠ 0) → Safe ε (fun a => ∑ i : Fin P.w, a.1 i * e i ≠ 0) front) (u) :
    IOP.Safe ε (fun T o => Rel (P.ex T o)) (.coin 0 fun c => P.V front (P.seed c)) [u] := by
  have As := h.As
  let U : Fin P.w → Fin P.n → K := fun i x => ((u x).map (P.dU · i)).getD 0
  have cnt := (Nat.cast_le (α := ℝ)).mpr (pin_basis (AlgebraicClosure K) h.mon h.pt U (fun x => ((u x).map (P.dU · P.w)).getD 0) P.k P.r P.As (by omega) (by omega) Function.injective_id)
  rw [Nat.cast_mul, card_pr] at cnt
  refine coin_draw h.seed _ ((le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))).mpr (le_of_mul_le_mul_right
    ((mul_right_comm _ _ _).le.trans (cnt.trans (le_of_eq ?_))) (Nat.cast_pos.mpr Fintype.card_pos))) fun s n g => ?_
  · have : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
    rw [← one_add_mul, show 1 + (P.w - 1) = P.w by have := h.w0; omega]; simp [div_pow, mul_pow]; field_simp
  dsimp only
  have dG := cmb_deg h.mon (P.k + P.r) (P.dK g)
  generalize cmb P.B (P.k + P.r) (P.dK g) = G at dG ⊢
  rw [safe_andThen]
  by_cases ok : Rel (epsilon (P.Fit u (s, G)))
  · refine safe_true h.e0 _ fun _ => readF_safe _ _ _ fun _ _ => ?_
    split_ifs; exacts [ok, trivial]
  let A : Finset (Fin P.n) := {x | ∃ c, u x = some c ∧ P.Ag (s, G) x c}
  by_cases hS : P.As ≤ #A
  swap
  · exact (safe_true h.e0 _ fun _ => trivial).bind fun _ _ => tl_safe h fun _ _ =>
      lt_of_le_of_lt (card_le_card (t := A) fun x m => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp m).2.imp fun _ a => ⟨a.1, a.2.1⟩⟩) (by omega)
  obtain ⟨D, hD⟩ : ∃ D : K[X], ∀ i, ∃ p, Sol P.pt P.k P.r A (U i) D p := by
    by_contra z
    exact n ⟨_, dG, A, hS, fun x m => by obtain ⟨c, e, a⟩ := (mem_filter.mp m).2; simpa only [U, e, Option.map_some, Option.getD_some, Algebra.algebraMap_self, RingHom.id_apply] using a.2, z⟩
  choose p hp using hD
  have D0 := (hp ⟨0, h.w0⟩).1; have dD := (hp ⟨0, h.w0⟩).2.1
  have on : ∀ {x : Fin P.n} {c}, u x = some c → P.Ag (s, G) x c → ∀ i : Fin P.w, D.eval (P.pt x) * P.dU c i = (p i).eval (P.pt x) := fun {x c} e a i => by
    simpa only [U, e, Option.map_some, Option.getD_some] using (hp i).2.2.2 x (mem_filter.mpr ⟨mem_univ _, c, e, a⟩)
  have rts : ∀ (q : K[X]) (I : Finset (Fin P.n)) (n : ℕ), q ≠ 0 → q.degree < n → (∀ x ∈ I, q.eval (P.pt x) = 0) → #I < n := fun q I n a b c => by
    by_contra z; exact a (eq_zero_of_degree_lt_of_eval_index_eq_zero I h.pt.injOn (b.trans_le (by exact_mod_cast not_lt.mp z)) c)
  refine Safe.bind (φ := fun a => ∀ y, ∑ i : Fin P.w, p i * C (a.1 i) = D * cmb P.B P.k y → a.2.2 ≠ dot P.k a.2.1 y) ?_ fun a x => ?_
  · by_cases W : ∃ f, P.Fit u (s, G) f
    · have fit := epsilon_spec W
      generalize epsilon (P.Fit u (s, G)) = f at *
      have : ∀ i : Fin P.w, p i = D * cmb P.B P.k (f i) := fun i => by
        by_contra z
        have := rts _ _ (sub_ne_zero.mpr z) (deg_sub_lt (hp i).2.2.1 (deg_mul_lt dD (cmb_deg h.mon _ _) le_rfl))
          (I := {x : Fin P.n | ∃ c, u x = some c ∧ P.Ag (s, G) x c ∧ ∀ i < P.w, P.dU c i = (cmb P.B P.k (f i)).eval (P.pt x)}) fun x m => by
          obtain ⟨c, e, a, b⟩ := (mem_filter.mp m).2; rw [eval_sub, eval_mul, ← b i i.2, on e a, sub_self]
        unfold Fit at fit; omega
      refine (hW f ok).mono fun a z y e c => z (c.trans (sum_congr rfl fun c m => congrArg _ (sub_eq_zero.mp (cmb_inj h.mon _ (fun c => y c - ∑ i : Fin P.w, a.1 i * f i c) ?_ c (mem_range.mp m)))))
      simp only [this, mul_assoc, ← mul_sum] at e
      have := mul_left_cancel₀ D0 e
      simp only [cmb, map_sub, sub_mul, sum_sub_distrib, sub_eq_zero, map_sum, map_mul, sum_mul] at this ⊢
      rw [← this, sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    · obtain ⟨i, n⟩ : ∃ i : Fin P.w, ∀ q : K[X], q.degree < (P.k : ℕ) → p i ≠ D * q := by
        by_contra n; push Not at n
        choose q dq eq using n
        choose f ef using fun i => cmb_ex h.mon _ _ (dq i)
        refine W ⟨fun i => if l : i < P.w then f ⟨i, l⟩ else 0, hS.trans ((card_le_card fun x m => ?_).trans ((card_union_le _ {x | D.eval (P.pt x) = 0}).trans
          (Nat.add_le_add_left (Nat.lt_succ_iff.mp (rts D _ _ D0 ((natDegree_lt_iff_degree_lt D0).mp (by omega)) fun x m => (mem_filter.mp m).2)) _)))⟩
        obtain ⟨c, e, a⟩ := (mem_filter.mp m).2
        by_cases z : D.eval (P.pt x) = 0
        · simp [z]
        exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, c, e, a, fun i l => mul_left_cancel₀ z (by simp only [dif_pos l]; rw [← ef, ← eval_mul, ← eq, on e a ⟨i, l⟩])⟩)
      obtain ⟨φ, p1, p2⟩ := dual _ _ _ n
      refine (hN (fun i => if l : i < P.w then φ (p ⟨i, l⟩) else 0) ⟨i, i.2, by simpa using p1⟩).mono fun a z y e _ => z ?_
      have := p2 _ (cmb_deg h.mon _ y)
      rw [← e] at this
      simpa only [map_sum, mul_comm (p _), C_mul', map_smul, smul_eq_mul, Fin.is_lt, dif_pos] using this
  have dP : (∑ i : Fin P.w, p i * C (a.1 i)).degree < (P.k + P.r : ℕ) := (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun i _ => by
    rw [mul_comm]; exact deg_mul_lt (natDegree_C _).le (hp i).2.2.1 le_rfl)
  refine tl_safe h fun y e => (rts _ _ _ (sub_ne_zero.mpr fun z => x y z e) (deg_sub_lt dP (deg_mul_lt dD (cmb_deg h.mon _ _) le_rfl)) fun x m => ?_).trans_le (by omega)
  obtain ⟨c, e, a1, a2⟩ := (mem_filter.mp m).2
  simp only [eval_sub, eval_mul, show eval _ _ = _ from a2, eval_finsetSum, eval_C, ← on e a1, mul_sum, sub_eq_zero]
  exact sum_congr rfl fun _ _ => by ring
end PC
#print axioms PC.sound
end TowerProofs.SlotPrograms
