import MaskedHiding.ChainDefs
import Reproof.Expectations
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law
variable {W Ω Msg Val Co Nn Sn Sn' St Wd J A V Z Rc Sp α β : Type} (c : Chunk Val Co Nn Sn St Sp)
namespace Chunk
theorem cnt_succ (j : ℕ) : c.cnt (j + 1) = if c.last j then c.cnt j + 1 else c.cnt j := by
  unfold cnt; rw [range_add_one, filter_insert]
  split_ifs
  · rw [card_insert_of_notMem (by simp)]
  · rfl
theorem cnt_mono {i j : ℕ} (h : i ≤ j) : c.cnt i ≤ c.cnt j :=
  card_le_card (filter_subset_filter _ (range_mono h))
theorem cnt_inj {i j : ℕ} (a : c.last i) (b : c.last j) (e : c.cnt i = c.cnt j) : i = j := by
  have k : ∀ {i j}, c.last i → i < j → c.cnt i < c.cnt j := fun {i j} a l => by
    have := c.cnt_mono (show i + 1 ≤ j from l); rw [cnt_succ, if_pos a] at this; omega
  rcases lt_trichotomy i j with l | l | l
  · have := k a l; omega
  · exact l
  · have := k b l; omega
theorem keep_len (l : List α) : (c.keep l).length = c.cnt l.length := by
  induction l with
  | nil => simp [keep, cnt]
  | cons y l ih => rw [keep, List.length_cons, cnt_succ]; split_ifs <;> simp [ih]
theorem coins_len (l : List Val) : (c.coins l).length = c.cnt l.length := by simp [coins, keep_len]
theorem coins_cons (y) (l : List Val) :
    c.coins (y :: l) = if c.last l.length then c.dec y :: c.coins l else c.coins l := by
  simp only [coins, keep]; split_ifs <;> rfl
theorem fed_len' (P : List Val → α) (l : List Val) : (fed P l).length = l.length := by
  induction l with
  | nil => rfl
  | cons y l ih => simp [fed, ih]
theorem keep_fed (P : List Co → Msg) (r : Sp) (l : List Val) :
    (c.keep (fed (fun cs => (P (c.coins cs), r)) l)).map Prod.fst = fed P (c.coins l) := by
  induction l with
  | nil => rfl
  | cons y l ih => simp only [fed, keep, fed_len', coins_cons]; split_ifs <;> simp [fed, ih]
def spread (r : Sp) : ℕ → List Msg → List (Msg × Sp)
  | 0, ms => ms.map (·, r)
  | n + 1, ms => (ms.take 1).map (·, r) ++ spread r n (if c.last n then ms.tail else ms)
theorem view_eq (P : Prover Ω Msg Co J A) (r ω) (l : List Val) :
    (c.prover P).view (r, ω) l = c.spread r l.length (P.view ω (c.coins l)) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    have : (c.prover P).view (r, ω) (y :: l) = (P.msg ω (c.coins (y :: l)), r) :: (c.prover P).view (r, ω) l := rfl
    rw [this, ih, List.length_cons, spread, coins_cons]
    split_ifs <;> rfl
theorem law_eq {P P' : Prover Ω Msg Co J A} {l : List Val}
    (h : P.mask.map (fun ω => P.view ω (c.coins l)) = P'.mask.map fun ω => P'.view ω (c.coins l)) :
    (c.prover P).mask.map (fun ω => (c.prover P).view ω l)
      = (c.prover P').mask.map fun ω => (c.prover P').view ω l := by
  refine ext_E fun f => ?_
  have e : ∀ P : Prover Ω Msg Co J A, ((c.prover P).mask.map fun ω => (c.prover P).view ω l).E f = c.sp.E fun r =>
      (P.mask.map fun ω => P.view ω (c.coins l)).E fun v => f (c.spread r l.length v) := fun P => by
    rw [E_map, show (c.prover P).mask = c.sp.bind fun r => P.mask.map fun ω => (r, ω) from rfl]
    simp only [E_bind, E_map, view_eq]
  rw [e, e, h]

variable [AddCommGroup A] [AddCommGroup V] {I : Iop W Ω Msg Co Nn Sn' St J A V}
theorem inP : ∀ l, (c.iop I).InP l → I.InP (c.coins l)
  | [], _ => trivial
  | y :: l, h => by
    have g : c.First (l.length + 1) → I.go (c.coins (y :: l)) := h.2.2
    rw [coins_cons] at g ⊢
    split_ifs at g ⊢ with k
    · exact ⟨inP l h.1, h.2.1 k, g fun i e => by rwa [← Nat.succ.inj e]⟩
    · exact inP l h.1
theorem plan (F : c.Fits I) (y) : ∀ l, (c.iop I).Plan y l → I.Plan (c.dec y) (c.coins l)
  | [], _ => trivial
  | a :: l, h => by
    rw [coins_cons]
    split_ifs with k
    · exact ⟨plan F y l h.1, fun e => congrArg _ (h.2 (c.cnt_inj k F.last (by rw [← coins_len, e]; exact F.s.symm)))⟩
    · exact plan F y l h.1
variable [Finite A]
theorem cols {P : Prover Ω Msg Co J A} (h : I.Cols P) : (c.iop I).Cols (c.prover P) := by
  refine ⟨fun j => ext_E fun f => ?_, fun ω l j a e => h.2 ω.2 (c.coins l) j a ?_⟩
  · rw [← h.1 j]; simp [prover]
  · rw [← e, Prover.view, ← c.keep_fed _ ω.1]; rfl
theorem len_le (F : c.Fits I) {l : List Val} (h : l.length ≤ c.n) : (c.coins l).length ≤ I.n := by
  rw [coins_len, ← F.n]; exact c.cnt_mono h
theorem hypWI (F : c.Fits I) {m : ℝ} (h : I.HypWI m) : (c.iop I).HypWI m :=
  ⟨h.key, h.salt, fun w r => c.cols (h.cols w r), fun w w' l a b p n =>
    c.law_eq (h.law w w' _ a b (c.inP l p) (c.len_le F n))⟩
theorem hyp (F : c.Fits I) {m : ℝ} (h : I.Hyp m) : (c.iop I).Hyp m where
  key := h.key
  salt := h.salt
  cols w r := c.cols (h.cols w r)
  cols' y r := c.cols (h.cols' _ (r.elim id fun e => e ▸ F.y0))
  lt := by
    by_contra n
    have := c.cnt_mono (show c.n ≤ c.s from not_lt.mp n)
    have := h.lt; rw [F.n, F.s] at *; omega
  num := F.num
  ps l e := by
    have e' : l.length = c.s := e
    funext y
    show (c.last l.length → I.pass (c.coins l) (c.dec y)) = (I.ps (c.dec y) ∨ y = c.y0)
    rw [h.ps _ (by rw [coins_len, e', F.s]), e']; simp only [F.last, true_imp_iff, eq_iff_iff]
    exact ⟨.inl, fun r => r.elim id fun e => e ▸ F.y0⟩
  law w y l a b p q n := c.law_eq (h.law w _ _ a (b.elim id fun e => e ▸ F.y0) (c.inP l p) (c.plan F y l q) (c.len_le F n))

omit [Finite A] in
theorem mass [LinearOrder Nn] [Fintype J] {H : Hsh (Msg × Sp) Val Nn St Wd J A V Z Rc} {j wd} {δ : ℝ}
    (a : c.Alone H j wd) (h : Mass I (H.via Co wd) (c.cnt j) δ) : Mass (c.iop I) H j δ := by
  obtain ⟨wd', h1, h2⟩ := h
  obtain rfl : wd = wd' := funext fun m =>
    h1 0 (fun j => H.h j 0) m (List.replicate (c.cnt j) m) (fun _ => none) (by simp)
  refine ⟨fun m => wd m.1, a.2, fun w l ms u r p e => ?_⟩
  obtain ⟨G, hG⟩ : ∃ G : Sp → List Msg → List (Msg × Sp), ∀ s ω,
      fed ((c.prover (I.P w)).msg (s, ω)) l = G s (fed ((I.P w).msg ω) (c.coins l)) := by
    rcases l with _ | ⟨y, l⟩
    · exact ⟨fun _ _ => [], fun _ _ => rfl⟩
    · refine ⟨fun s => c.spread s l.length, fun s ω => ?_⟩
      rw [coins_cons, if_pos (a.1 _ e.symm)]; exact c.view_eq _ s ω l
  have k : ∀ s ω, fed ((c.prover (I.P w)).msg (s, ω)) l = ms ↔ G s ((c.keep ms).map Prod.fst) = ms ∧
      fed ((I.P w).msg ω) (c.coins l) = (c.keep ms).map Prod.fst := fun s ω => by
    constructor
    · rintro rfl
      have := c.keep_fed ((I.P w).msg ω) s l
      exact ⟨(congrArg _ this).trans (hG s ω).symm, this.symm⟩
    · rintro ⟨x, y⟩; rw [hG, y, x]
  have q := h2 w _ ((c.keep ms).map Prod.fst) u r (c.inP l p) (by rw [coins_len, e])
  show Pr (c.sp.bind fun r => (I.P w).mask.map fun ω => (r, ω)) (fun ω => fed ((c.prover (I.P w)).msg ω) l = ms ∧
    wd ((I.P w).msg ω.2 (c.coins l)) = u) ≤ δ * Pr (c.sp.bind fun r => (I.P w).mask.map fun ω => (r, ω))
      fun ω => fed ((c.prover (I.P w)).msg ω) l = ms
  simp only [Pr, E_bind, E_map, k] at q ⊢
  rw [← E_mul]
  refine E_mono _ fun s => ?_
  by_cases g : G s ((c.keep ms).map Prod.fst) = ms
  · simp only [g, true_and]; convert q
  · simp [g]

omit [Finite A] in
theorem massTop [LinearOrder Nn] [Fintype J] [Finite Val] [Nonempty Val] [Finite Co] [Nonempty Co] (F : c.Fits I)
    {H : Hsh (Msg × Sp) Val Nn St Wd J A V Z Rc} {j wd} {δ p : ℝ} (e : c.s = j + 1) (l : c.last j)
    (a : c.Alone H j wd) (h : MassTop I (H.via Co wd) δ 1)
    (h4 : ∀ st, ((unif Val).Pr fun y => c.nxt y = st) ≤ p) : MassTop (c.iop I) H δ p := by
  obtain ⟨i, h1, h2, h3, -⟩ := h
  obtain rfl : c.cnt j = i := by have := F.s; rw [e, cnt_succ, if_pos l] at this; omega
  exact ⟨j, e, c.mass a h2, fun cs y k _ => h3 _ _ (by rw [coins_len, k]), h4⟩
end Chunk
end MaskedHiding
