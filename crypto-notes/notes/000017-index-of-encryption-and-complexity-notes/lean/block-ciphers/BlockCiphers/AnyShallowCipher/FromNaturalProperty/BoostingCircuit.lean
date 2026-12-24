import BlockCiphers.AnyShallowCipher.FromWitnesses.OccamsRazor

/-! Smooth boosting: the weighted vote of weak learners, and the size of a circuit that computes it. -/

noncomputable section
namespace BlockCiphers.AnyShallowCipher
open Filter Pke Pke.Keys Classical

structure Words (w B : ℕ) where
  enc : ℤ → V w
  dec : V w → ℤ
  dec_enc : ∀ z : ℤ, |z| ≤ (B : ℤ) → dec (enc z) = z

theorem exists_words {w B : ℕ} (h : 2 * B + 1 ≤ 2 ^ w) : Nonempty (Words w B) := by
  obtain ⟨e, he⟩ := exists_code (Fin (2 * B + 1)) (k := w) (by simpa using h)
  refine ⟨fun z => if h : (z + B).toNat < 2 * B + 1 then e ⟨_, h⟩ else 0,
    fun y => if h : ∃ i, e i = y then (h.choose.val : ℤ) - B else 0, fun z hz => ?_⟩
  have := abs_le.1 hz
  have lt : (z + B).toNat < 2 * B + 1 := by omega
  simp only [dite_eq_left lt]
  have ex : ∃ i, e i = e ⟨_, lt⟩ := ⟨_, rfl⟩
  rw [dite_eq_left ex, he ex.choose_spec]
  simp only
  omega

def cost (w : ℕ) : ℕ := 2 ^ (2 * w) * (8 * w + 8)
variable {w B : ℕ} (Wd : Words w B) {α : Type} [Pke.Bits α]
def Num (f : α → ℤ) (s : ℕ) : Prop := ∃ F : α → V w, HasCirc F s ∧ ∀ a, Wd.dec (F a) = f a
variable {Wd}

theorem Num.mono {f : α → ℤ} {s t : ℕ} (h : Num Wd f s) (le : s ≤ t) : Num Wd f t := let ⟨F, c, e⟩ := h; ⟨F, c.mono le, e⟩
theorem Num.congr {f g : α → ℤ} {s : ℕ} (h : Num Wd f s) (e : ∀ a, g a = f a) : Num Wd g s := (funext e : g = f) ▸ h
theorem Num.const {c : ℤ} (h : |c| ≤ B) (s : ℕ) : Num Wd (fun _ : α => c) s :=
  ⟨fun _ => Wd.enc c, (IsProj.const _).hasCirc, fun _ => Wd.dec_enc c h⟩
theorem Num.op (φ : ℤ → ℤ → ℤ) {f g : α → ℤ} {s t : ℕ} (hf : Num Wd f s) (hg : Num Wd g t) (b : ∀ a, |φ (f a) (g a)| ≤ B) :
    Num Wd (fun a => φ (f a) (g a)) (s + t + cost w) := by
  obtain ⟨F, cF, eF⟩ := hf
  obtain ⟨G, cG, eG⟩ := hg
  refine ⟨fun a => Wd.enc (φ (Wd.dec (F a)) (Wd.dec (G a))), HasCirc.comp₂ (φ := fun x y => Wd.enc (φ (Wd.dec x) (Wd.dec y)))
    ((HasCirc.table _).mono ?_) cF cG, fun a => by simp only [eF, eG]; exact Wd.dec_enc _ (b a)⟩
  simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, len_prod, len_fun, len_F2, cost, two_mul w, pow_add]
  exact Nat.mul_le_mul_left _ (by omega)
theorem Num.ofBits (φ : F2 × F2 → ℤ) (b : ∀ u, |φ u| ≤ B) {F : α → F2 × F2} {s : ℕ} (h : HasCirc F s) :
    Num Wd (fun a => φ (F a)) (s + cost w) := by
  refine ⟨fun a => Wd.enc (φ (F a)), ((HasCirc.table fun u => Wd.enc (φ u)).comp h).mono ?_, fun a => Wd.dec_enc _ (b _)⟩
  simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, len_prod, len_fun, len_F2, cost]
  have := Nat.mul_le_mul_right (8 * w + 8) (Nat.two_pow_pos (2 * w))
  omega
theorem Num.bit (φ : ℤ → F2) {f : α → ℤ} {s : ℕ} (h : Num Wd f s) : HasCirc (fun a => φ (f a)) (s + cost w) := by
  obtain ⟨F, c, e⟩ := h
  refine (((HasCirc.table fun u => φ (Wd.dec u)).comp c).congr fun a => by rw [e]).mono ?_
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, len_fun, len_F2, cost]
  have := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (show w ≤ 2 * w by omega)) (show w * 1 + 2 * 1 ≤ 8 * w + 8 by omega)
  omega
theorem Num.sum {τ : Type} {g : τ → α → ℤ} {s K : ℕ} (hg : ∀ i, Num Wd (g i) s) (b : ∀ i a, |g i a| ≤ K) (T : Finset τ) :
    T.card * K ≤ B → Num Wd (fun a => ∑ i ∈ T, g i a) (T.card * (s + cost w)) := by
  have bd (T : Finset τ) (a) : |∑ i ∈ T, g i a| ≤ (T.card * K : ℕ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => b i a).trans (by simp))
  induction T using Finset.cons_induction with
  | empty => exact fun _ => (Num.const (c := 0) (by simp) _).congr fun _ => Finset.sum_empty
  | cons i T hi ih =>
    intro h
    have := Num.op (· + ·) (hg i) (ih (le_trans (by rw [Finset.card_cons]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)) h))
      fun a => by have := (bd (Finset.cons i T hi) a).trans (Int.ofNat_le.2 h); rwa [Finset.sum_cons] at this
    refine (this.congr fun a => Finset.sum_cons ..).mono ?_
    rw [Finset.card_cons, Nat.succ_mul]; omega
theorem Num.find {C : Type} {good : C → α → Prop} [∀ c a, Decidable (good c a)] {val : C → α → ℤ} {s : ℕ} (hB : 1 ≤ B) (b : ∀ c a, |val c a| ≤ 1)
    (h : ∀ c, Num Wd (fun a => if good c a then val c a else 2) s) (l : List C) :
    Num Wd (fun a => (l.find? fun c => decide (good c a)).elim 0 (val · a)) (l.length * (s + cost w)) := by
  have bd (o : Option C) (a) : |o.elim 0 (val · a)| ≤ (B : ℤ) := by
    have : (1 : ℤ) ≤ B := by exact_mod_cast hB
    cases o with
    | none => simp
    | some c => exact (b c a).trans this
  induction l with
  | nil => exact Num.const (c := 0) (by simp) _
  | cons c l ih =>
    have e (a) : ((c :: l).find? fun c => decide (good c a)).elim 0 (val · a) =
        (fun r y => if r = 2 then y else r) (if good c a then val c a else 2) ((l.find? fun c => decide (good c a)).elim 0 (val · a)) := by
      have := abs_le.1 (b c a)
      by_cases g : good c a
      · simp only [List.find?_cons, g, decide_true, ite_true, Option.elim]; rw [ite_eq_right (by omega)]
      · simp only [List.find?_cons, g, decide_false, ite_false, ite_true]
    refine ((Num.op (fun r y => if r = 2 then y else r) (h c) ih fun a => ?_).congr e).mono ?_
    · exact le_of_eq_of_le (congrArg abs (e a).symm) (bd _ a)
    · rw [List.length_cons, Nat.succ_mul]; omega

/-! The boosting algorithm. -/
def sg (b : F2) : ℤ := if b = 0 then 1 else -1
def hv (u : F2 × F2) : ℤ := if u.1 = u.2 then 0 else sg u.2
def wt (K : ℕ) (N : ℤ) : ℤ := max 0 (min K (K - N))
theorem sg_cases (b : F2) : sg b = 1 ∨ sg b = -1 := by unfold sg; split <;> simp
theorem hv_cases (u : F2 × F2) : hv u = 0 ∨ hv u = 1 ∨ hv u = -1 := by unfold hv; split; simp; exact .inr (sg_cases _)
theorem abs_hv (u : F2 × F2) : |hv u| ≤ 1 := by rcases hv_cases u with h | h | h <;> rw [h] <;> decide
theorem abs_sh (b : F2) (u : F2 × F2) : |sg b * hv u| ≤ 1 := by
  rcases hv_cases u with h | h | h <;> rcases sg_cases b with k | k <;> rw [h, k] <;> decide
theorem wt_nonneg (K : ℕ) (N : ℤ) : 0 ≤ wt K N := by unfold wt; omega
theorem wt_le (K : ℕ) (N : ℤ) : wt K N ≤ K := by unfold wt; omega
theorem abs_term (K : ℕ) (N c : ℤ) (h : |c| ≤ 1) : |wt K N * c| ≤ K := by
  rw [abs_mul, abs_of_nonneg (wt_nonneg K N)]
  have := wt_le K N; have := wt_nonneg K N; have := abs_nonneg c
  nlinarith
def pot (K : ℕ) (N : ℤ) : ℤ := if N ≤ 0 then 2 * K * N else if N ≤ K then 2 * K * N - N * (N - 1) else K * K + K
theorem pot_le (K : ℕ) (N : ℤ) : pot K N ≤ K * K + K := by
  have : (0 : ℤ) ≤ K := Int.natCast_nonneg K
  unfold pot
  split
  · nlinarith
  · split
    · next a b => nlinarith [mul_nonneg (show 0 ≤ (K : ℤ) - N by omega) (show 0 ≤ (K : ℤ) - N + 1 by omega)]
    · exact le_rfl
theorem pot_succ (K : ℕ) (N : ℤ) : pot K (N + 1) = pot K N + 2 * wt K N := by
  have : (0 : ℤ) ≤ K := Int.natCast_nonneg K
  unfold pot
  by_cases a : N + 1 ≤ 0
  · rw [ite_eq_left a, ite_eq_left (by omega), show wt K N = K by unfold wt; omega]; ring
  by_cases b : N + 1 ≤ K
  · rw [ite_eq_right a, ite_eq_left b, show wt K N = K - N by unfold wt; omega]
    by_cases c : N ≤ 0
    · rw [ite_eq_left c, show N = 0 by omega]; ring
    · rw [ite_eq_right c, ite_eq_left (by omega)]; ring
  · rw [ite_eq_right a, ite_eq_right b, show wt K N = 0 by unfold wt; omega]
    by_cases c : N ≤ 0
    · rw [ite_eq_left c, show N = 0 by omega, show (K : ℤ) = 0 by omega]; ring
    · rw [ite_eq_right c]
      split
      · rw [show N = K by omega]; ring
      · ring
theorem pot_step (K : ℕ) (N c : ℤ) (h : |c| ≤ 1) : 2 * (wt K N * c) ≤ pot K (N + c) - pot K N + 2 := by
  have := abs_le.1 h
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = -1) with rfl | rfl | rfl
  · simp
  · rw [pot_succ]; omega
  · have := pot_succ K (N + -1)
    rw [show N + -1 + 1 = N by omega] at this
    have : wt K (N + -1) ≤ wt K N + 1 := by unfold wt; omega
    omega

section
variable {X C : Type} {m : ℕ} (K : ℕ) (h : C → (X → F2) × X → F2 × F2) (xs : Fin m → X) (l : List C)
def score (T : X → F2) (u : Fin m → ℤ) (c : C) : ℤ := ∑ q, wt K (sg (T (xs q)) * u q) * (sg (T (xs q)) * hv (h c (T, xs q)))
def pick (T : X → F2) (u : Fin m → ℤ) : Option C := l.find? fun c => decide (7 * (m : ℤ) ≤ 2 * score K h xs T u c)
def vote (T : X → F2) : ℕ → X → ℤ
  | 0 => fun _ => 0
  | i + 1 => fun x => vote T i x + (pick K h xs l T fun q => vote T i (xs q)).elim 0 fun c => hv (h c (T, x))
theorem abs_elim (o : Option C) (a) : |o.elim 0 fun c => hv (h c a)| ≤ 1 := by
  cases o with
  | none => simp
  | some c => exact abs_hv _
theorem abs_vote (T : X → F2) (i : ℕ) (x : X) : |vote K h xs l T i x| ≤ i := by
  induction i with
  | zero => simp [vote]
  | succ i ih =>
    have := abs_elim h (pick K h xs l T fun q => vote K h xs l T i (xs q)) (T, x)
    refine (abs_add_le _ _).trans ?_
    push_cast; omega

variable [Fintype X] [Pke.Bits X] {K h}
theorem vote_num {s t : ℕ} (hh : ∀ c, HasCirc (h c) s) (hB : 2 ≤ B) (hK : K ≤ B) (hm : m * K ≤ B) (ht : t ≤ B) :
    Num Wd (fun a : (X → F2) × X => vote K h xs l a.1 t a.2) (t * ((m + 1) * ((l.length + 1) * ((m + 1) * (s + 7 * cost w))))) := by
  have B1 : (2 : ℤ) ≤ B := by exact_mod_cast hB
  let pt (a : (X → F2) × X) (o : Option (Fin m)) : X := o.elim a.2 xs
  have ppt (o) : IsProj fun a => pt a o := by
    cases o with
    | none => exact IsProj.id.snd
    | some q => exact .const _
  let nxt (a : (X → F2) × X) (u : Option (Fin m) → ℤ) (o : Option (Fin m)) : ℤ :=
    (fun y z : ℤ => if |y + z| ≤ (B : ℤ) then y + z else 0) (u o) ((pick K h xs l a.1 fun q => u (some q)).elim 0 fun c => hv (h c (a.1, pt a o)))
  have one (o) : Num Wd (fun b : ((X → F2) × X) × (Option (Fin m) → V w) => nxt b.1 (fun o => Wd.dec (b.2 o)) o)
      ((l.length + 1) * ((m + 1) * (s + 7 * cost w))) := by
    have st (o) : Num Wd (fun b : ((X → F2) × X) × (Option (Fin m) → V w) => Wd.dec (b.2 o)) 0 :=
      ⟨fun b => b.2 o, ((IsProj.apply o).comp IsProj.id.snd).hasCirc, fun _ => rfl⟩
    have hy (c o) : Num Wd (fun b : ((X → F2) × X) × (Option (Fin m) → V w) => hv (h c (b.1.1, pt b.1 o))) (s + cost w) :=
      Num.ofBits hv (fun u => (abs_hv u).trans (by omega)) ((hh c).comp_proj (.prodMk IsProj.id.fst.fst ((ppt o).comp IsProj.id.fst)))
    have lab (q) : Num Wd (fun b : ((X → F2) × X) × (Option (Fin m) → V w) => sg (b.1.1 (xs q))) (0 + cost w) :=
      Num.ofBits (fun u => sg u.1) (fun u => by rcases sg_cases u.1 with e | e <;> rw [e] <;> simp <;> omega)
        (F := fun b : ((X → F2) × X) × (Option (Fin m) → V w) => (b.1.1 (xs q), 0))
        (IsProj.prodMk ((IsProj.apply (xs q)).comp IsProj.id.fst.fst) (.const _)).hasCirc
    have K' : (K : ℤ) ≤ B := by exact_mod_cast hK
    have term (c q) : Num Wd (fun b : ((X → F2) × X) × (Option (Fin m) → V w) =>
        wt K (sg (b.1.1 (xs q)) * Wd.dec (b.2 (some q))) * hv (h c (b.1.1, xs q))) (s + 4 * cost w) := by
      have a := Num.op (fun y z => wt K (y * z)) (lab q) (st (some q)) fun b => by
        rw [abs_of_nonneg (wt_nonneg ..)]; exact (wt_le ..).trans K'
      exact (Num.op (· * ·) a (hy c (some q)) fun b => (abs_term _ _ _ (abs_hv _)).trans K').mono (by omega)
    have term' (c q) : Num Wd (fun b : ((X → F2) × X) × (Option (Fin m) → V w) =>
        wt K (sg (b.1.1 (xs q)) * Wd.dec (b.2 (some q))) * (sg (b.1.1 (xs q)) * hv (h c (b.1.1, xs q)))) (s + 6 * cost w) :=
      ((Num.op (· * ·) (term c q) (lab q) fun b => by
        rw [mul_assoc, mul_comm (hv _)]; exact (abs_term _ _ _ (abs_sh _ _)).trans K').congr fun b => by ring).mono (by omega)
    have sc (c) := Num.sum (K := K) (term' c) (fun q b => abs_term _ _ _ (abs_sh _ _)) Finset.univ (by simpa using hm)
    have cand (c) := Num.op (fun y z => if 7 * (m : ℤ) ≤ 2 * y then z else 2) (sc c) (hy c o) fun b => by
      split
      · exact (abs_hv _).trans (by omega)
      · simpa using B1
    have fd := Num.find (Wd := Wd) (good := fun c (b : ((X → F2) × X) × (Option (Fin m) → V w)) =>
      7 * (m : ℤ) ≤ 2 * score K h xs b.1.1 (fun q => Wd.dec (b.2 (some q))) c) (by omega) (fun c b => abs_hv _) cand l
    refine (Num.op (fun y z : ℤ => if |y + z| ≤ (B : ℤ) then y + z else 0) (st o) fd fun b => ?_).mono ?_
    · split
      · assumption
      · simp
    · simp only [Finset.card_univ, Fintype.card_fin]
      have a : m * (s + 6 * cost w + cost w) + (s + cost w) + cost w + cost w ≤ (m + 1) * (s + 7 * cost w) := by
        rw [show s + 6 * cost w + cost w = s + 7 * cost w by omega, Nat.add_mul m 1]; omega
      have b := Nat.mul_le_mul_left l.length a
      have c : cost w ≤ (m + 1) * (s + 7 * cost w) := by rw [Nat.add_mul m 1]; omega
      rw [Nat.add_mul l.length 1]; omega
  choose F cF eF using one
  let st : ℕ → (X → F2) × X → Option (Fin m) → V w := fun i a => Nat.rec (fun _ => Wd.enc 0) (fun _ S o => F o (a, S)) i
  have c := HasCirc.iterate (st := st) (step := fun _ b o => F o b) (n := t) ((IsProj.const _).hasCirc (s := 0))
    (fun i _ => HasCirc.pi_const cF) fun i _ x => rfl
  refine ⟨fun a => st t a none, ((IsProj.apply none).comp_circ c).mono (by simp), fun a => ?_⟩
  have inv : ∀ i ≤ t, ∀ o, Wd.dec (st i a o) = vote K h xs l a.1 i (pt a o) := by
    intro i
    induction i with
    | zero => exact fun _ o => Wd.dec_enc 0 (by simp)
    | succ i ih =>
      intro hi o
      refine (eF o (a, st i a)).trans ?_
      simp only [nxt, ih (by omega)]
      refine ite_eq_left ((abs_vote K h xs l a.1 (i + 1) (pt a o)).trans ?_)
      exact_mod_cast hi.trans ht
  exact inv t le_rfl none
end
end BlockCiphers.AnyShallowCipher
