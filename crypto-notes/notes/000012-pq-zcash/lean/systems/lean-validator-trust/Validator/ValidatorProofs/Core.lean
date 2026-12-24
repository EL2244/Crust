import Validator.ValidatorProofs.Run
/-! The rewinding theorem, for any notion of octet, body and bad coin that meets Iface. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace ByteValidator.Core
open TapeTheorems
variable {Pt Ans : Type} [Fintype Ans] [Nonempty Ans] {T N : ℕ}
structure Iface (Ans : Type) [Fintype Ans] [Nonempty Ans] (T : ℕ) (want : Run Ans T → Fin T → Set ℕ) (m : ℝ) where
  (Oct Grp Body Col Pre : Type)
  c0 : Col
  /-- the statement's Good; the steps of the seven round points; present groups; the places that a last answer opens -/
  good : Run Ans T → Oct → Prop
  step : Run Ans T → Oct → Fin 7 → Fin T
  gs : Run Ans T → Oct → Finset Grp
  pos : Ans → Set ℕ
  first : ∀ ω o i, good ω o → step ω o 0 ≤ step ω o i
  eight : ∀ ω o, good ω o → #(gs ω o) ≤ 8
  /-- the statement's want -/
  want_of : ∀ ω o, good ω o → (∀ i, (want ω (step ω o i)).Nonempty) ∧ pos (ω (step ω o 6)) ⊆ want ω (step ω o 0)
  of_want : ∀ ω j, ∀ p ∈ want ω j, ∃ o i, good ω o ∧ step ω o i = j ∧ (i = 0 → p ∈ pos (ω (step ω o 6)))
  /-- b is spelled in ω's own states and opens the digests and columns of group c -/
  Sp : Run Ans T → Oct → Grp → Body → Prop
  opened : ∀ ω o, good ω o → ∀ c ∈ gs ω o, ∃ b, Sp ω o c b
  col : Body → ℕ → Col
  /-- all that the verifier has read before the coin of round i, columns apart: header, ports, messages, earlier coins -/
  pre : Run Ans T → Oct → Grp → Body → Fin 7 → Pre
  /-- no label of G repeats in ω; no collision of H among strings spelled in ω and ω' -/
  Clean : Run Ans T → Prop
  Free : Run Ans T → Run Ans T → Prop
  back : ∀ ω ω' o o' i i', Clean ω → good ω o → good ω' o' → step ω o i = step ω' o' i' → Same (step ω o i) ω ω' →
    i = i' ∧ gs ω o = gs ω' o' ∧ step ω o 0 = step ω' o' 0
  bind : ∀ ω ω' o o' i c b b', Clean ω → Free ω ω' → good ω o → good ω' o' → step ω o i = step ω' o' i → Same (step ω o i) ω ω' → c ∈ gs ω o →
    Sp ω o c b → Sp ω' o' c b' → pre ω o c b i = pre ω' o' c b' i ∧
      (i = 0 → ∀ p ∈ pos (ω (step ω o 6)), p ∈ pos (ω' (step ω' o' 6)) → col b p = col b' p)
  /-- zero bits, a parsed coin, and the coin is bad; zero bits, and the last coin is accepted -/
  bad : Fin 7 → Pre → (ℕ → Col) → Ans → Prop
  small : ∀ i P f, 8 * (U Ans).P (bad i P f) ≤ m
  acc : Pre → (ℕ → Col) → Ans → Prop
  loc : ∀ P f f' a, (∀ p ∈ pos a, f p = f' p) → acc P f a → acc P f' a
noncomputable def least {X : Type} (Q : Fin N → X → Prop) : Option (Fin N × X) :=
  if h : ∃ z : Fin N × X, Q z.1 z.2 ∧ ∀ k x, Q k x → z.1 ≤ k then some h.choose else none
theorem least_spec {X : Type} {Q : Fin N → X → Prop} {k x} (h : Q k x) : ∃ z, least Q = some z ∧ Q z.1 z.2 ∧ z.1 ≤ k := by
  obtain ⟨k', ⟨x', a⟩, b⟩ := wellFounded_lt.has_min {k | ∃ x, Q k x} ⟨k, x, h⟩
  have e : ∃ z : Fin N × X, Q z.1 z.2 ∧ ∀ k x, Q k x → z.1 ≤ k := ⟨(k', x'), a, fun k x q => not_lt.1 (b k ⟨x, q⟩)⟩
  exact ⟨_, dif_pos e, e.choose_spec.1, e.choose_spec.2 k x h⟩
theorem least_mem {X : Type} {Q : Fin N → X → Prop} {z} (h : least Q = some z) : Q z.1 z.2 := by
  unfold least at h; split_ifs at h with x; cases h; exact x.choose_spec.1
namespace Iface
variable {want : Run Ans T → Fin T → Set ℕ} {m : ℝ} (I : Iface Ans T want m) (ask : List Ans → Pt) (clear : Pt → Ans → Ans)
/-- The premise of knowledge for group c with body b: an oracle f under which no coin of the run is bad and accepted last coins inside the
covered places are dense; at a covered place, f is a column spelled in a rerun that was read, under the same first point. -/
def Known (ω : Run Ans T) (τ : Fin N → Run Ans T) (o : I.Oct) (c : I.Grp) (b : I.Body) : Prop :=
  let t := I.step ω o 0; let n := reads ask clear want ω τ t; let A := cover ask clear want ω τ t n
  ∃ f : ℕ → I.Col, (∀ i ≠ 6, ¬ I.bad i (I.pre ω o c b i) f (ω (I.step ω o i))) ∧ m < (U Ans).P (fun a => I.pos a ⊆ A ∧ I.acc (I.pre ω o c b 6) f a) ∧
    ∀ p ∈ A, ∃ k : Fin N, k.1 < n ∧ let ω' := rerun ask clear ω t (τ k)
      ∃ o' b', I.good ω' o' ∧ I.step ω' o' 0 = t ∧ I.Sp ω' o' c b' ∧ p ∈ I.pos (ω' (I.step ω' o' 6)) ∧ f p = I.col b' p
/-- No clash, no collision with a run read, a good octet with accepted bodies, and yet a group is not known. -/
def Fail (ω : Run Ans T) (τ : Fin N → Run Ans T) : Prop :=
  I.Clean ω ∧ (∀ j (k : Fin N), k.1 < reads ask clear want ω τ j → I.Free ω (rerun ask clear ω j (τ k))) ∧ ∃ o, ∃ b : I.Grp → I.Body, I.good ω o ∧
    (∀ c ∈ I.gs ω o, I.Sp ω o c (b c) ∧ I.acc (I.pre ω o c (b c) 6) (I.col (b c)) (ω (I.step ω o 6))) ∧ ∃ c ∈ I.gs ω o, ¬ I.Known ask clear ω τ o c (b c)
variable {ask clear}
noncomputable def tbl (r : Fin N → Run Ans T) (t : Fin T) (c : I.Grp) (p : ℕ) : I.Col :=
  (least fun k (x : I.Oct × I.Body) => I.good (r k) x.1 ∧ I.step (r k) x.1 0 = t ∧ I.Sp (r k) x.1 c x.2 ∧ p ∈ I.pos (r k (I.step (r k) x.1 6))).elim
    I.c0 fun z => I.col z.2.2 p
def Bad (r : Fin N → Run Ans T) (t : Fin T) (G : Finset I.Grp) (i : Fin 7) (P : I.Grp → I.Pre) (a : Ans) : Prop :=
  let Acc := fun (n : ℕ) a => I.pos a ⊆ {p | ∃ k : Fin N, k.1 < n ∧ p ∈ want (r k) t} ∧ ∀ c ∈ G, I.acc (P c) (I.tbl r t c) a
  if i = 6 then ∃ n, (U Ans).P (Acc n) ≤ m ∧ Acc n a else ∃ c ∈ G, I.bad i (P c) (I.tbl r t c) a
theorem Bad.congr {r : Fin N → Run Ans T} {t G i P P' a} (e : ∀ c ∈ G, P c = P' c) (h : I.Bad r t G i P a) : I.Bad r t G i P' a := by
  unfold Bad at h ⊢
  split_ifs at h ⊢
  · simpa +contextual only [e] using h
  · obtain ⟨c, x, y⟩ := h
    exact ⟨c, x, e c x ▸ y⟩
def BadAt (R : Fin T → Fin N → Run Ans T) (j : Fin T) (a : Ans) : Prop :=
  ∃ z, (least fun k (x : I.Oct × Fin 7 × (I.Grp → I.Body)) => I.good (R j k) x.1 ∧ I.step (R j k) x.1 x.2.1 = j ∧
      ∀ c ∈ I.gs (R j k) x.1, I.Sp (R j k) x.1 c (x.2.2 c)) = some z ∧
    I.Bad (R (I.step (R j z.1) z.2.1 0)) (I.step (R j z.1) z.2.1 0) (I.gs (R j z.1) z.2.1) z.2.2.1 (fun c => I.pre (R j z.1) z.2.1 c (z.2.2.2 c) z.2.2.1) a
theorem bad_small (m0 : 0 ≤ m) (R : Fin T → Fin N → Run Ans T) (j) : (U Ans).P (I.BadAt R j) ≤ m := by
  unfold BadAt
  cases e : least _ with
  | none => exact ((Law.P_mono _ fun _ ⟨_, x, _⟩ => nomatch x).trans (Law.P_false _).le).trans m0
  | some z =>
    have g := I.eight _ _ (least_mem e).1
    simp only [Option.some.injEq, exists_eq_left', Bad]
    split_ifs
    · exact chain _ _ (fun _ _ l _ y => ⟨fun p x => (y.1 x).imp fun _ => .imp_left (·.trans_le l), y.2⟩) _ m0
    · refine (Law.P_exists _ _ _).trans ((sum_le_card_nsmul _ _ (m / 8) fun c _ => (le_div_iff₀' (by norm_num)).2 (I.small _ _ _)).trans ?_)
      have : (#(I.gs (R j z.1) z.2.1) : ℝ) ≤ 8 := by exact_mod_cast g
      rw [nsmul_eq_mul]; nlinarith
theorem point {ω : Run Ans T} {τ : Fin N → Run Ans T} (h : I.Fail ask clear ω τ) (lt : ∀ j, reads ask clear want ω τ j ≠ N) :
    ∃ j, I.BadAt (fun t k => if t ≤ j then rerun ask clear ω t (τ k) else τ k) j (ω j) := by
  obtain ⟨cl, fr, o, b, g, ac, c, hc, nk⟩ := h
  have cv := fun j => (reads_spec (ask := ask) (clear := clear) (want := want) ω τ j).resolve_right (lt j)
  let r := fun t k => rerun ask clear ω t (τ k)
  let t := I.step ω o 0
  have src : ∀ c ∈ I.gs ω o, ∀ p ∈ cover ask clear want ω τ t (reads ask clear want ω τ t), ∃ k : Fin N, k.1 < reads ask clear want ω τ t ∧ ∃ o' b',
      I.good (r t k) o' ∧ I.step (r t k) o' 0 = t ∧ I.Sp (r t k) o' c b' ∧ p ∈ I.pos (r t k (I.step (r t k) o' 6)) ∧ I.tbl (r t) t c p = I.col b' p := by
    rintro c hc p ⟨k, l, x⟩
    obtain ⟨o', i, g', s, y⟩ := I.of_want _ _ _ x
    obtain ⟨rfl, e, -⟩ := I.back _ _ _ _ _ _ cl g g' s.symm (same_rerun _ _ _)
    obtain ⟨b', sp⟩ := I.opened _ _ g' c (e ▸ hc)
    obtain ⟨z, z1, z2, z3⟩ := least_spec (Q := fun k (x : I.Oct × I.Body) => I.good (r t k) x.1 ∧ I.step (r t k) x.1 0 = t ∧ I.Sp (r t k) x.1 c x.2 ∧
      p ∈ I.pos (r t k (I.step (r t k) x.1 6))) (k := k) (x := (o', b')) ⟨g', s, sp, y rfl⟩
    exact ⟨z.1, lt_of_le_of_lt z3 l, _, _, z2.1, z2.2.1, z2.2.2.1, z2.2.2.2, by rw [tbl, z1]; rfl⟩
  suffices ∃ i, I.Bad (r t) t (I.gs ω o) i (fun c => I.pre ω o c (b c) i) (ω (I.step ω o i)) by
    obtain ⟨i, bd⟩ := this
    obtain ⟨p, x⟩ := (I.want_of _ _ g).1 i
    obtain ⟨k, l, x⟩ := cv _ x
    obtain ⟨o', i', g', s, -⟩ := I.of_want _ _ _ x
    have : ∀ c, ∃ β, c ∈ I.gs _ o' → I.Sp _ o' c β := fun c => by
      by_cases y : c ∈ I.gs (r (I.step ω o i) k) o'
      exacts [(I.opened _ _ g' c y).imp fun _ x _ => x, ⟨b c, (absurd · y)⟩]
    choose β hβ using this
    obtain ⟨⟨k', o', i', β⟩, z1, ⟨g', s, sp⟩, z3⟩ := least_spec (Q := fun k (x : I.Oct × Fin 7 × (I.Grp → I.Body)) => I.good (r (I.step ω o i) k) x.1 ∧
      I.step (r (I.step ω o i) k) x.1 x.2.1 = I.step ω o i ∧ ∀ c ∈ I.gs (r (I.step ω o i) k) x.1, I.Sp (r (I.step ω o i) k) x.1 c (x.2.2 c))
      (k := k) (x := (o', i', β)) ⟨g', s, hβ⟩
    obtain ⟨rfl, e1, e2⟩ := I.back _ _ _ _ _ _ cl g g' s.symm (same_rerun _ _ _)
    have e3 := fun c hc => (I.bind _ _ _ _ _ c _ _ cl (fr _ k' (lt_of_le_of_lt z3 l)) g g' s.symm (same_rerun _ _ _) hc (ac c hc).1 (sp c (e1 ▸ hc))).1
    refine ⟨I.step ω o i, _, by simp only [le_refl, if_true]; exact z1, ?_⟩
    simp only [le_refl, if_true]
    rw [← e1, ← e2]
    simp only [I.first _ _ i g, if_true]
    exact bd.congr I e3
  by_contra n
  refine nk ⟨I.tbl (r t) t c, fun i l x => n ⟨i, (if_neg l).mpr ⟨c, hc, x⟩⟩, not_le.1 fun x => n ⟨6, ?_⟩, src c hc⟩
  rw [Bad, if_pos rfl]
  refine ⟨_, le_trans (Law.P_mono _ fun a y => ⟨y.1, y.2 c hc⟩) x, (I.want_of _ _ g).2.trans (cv _), fun c hc => I.loc _ _ _ _ (fun p y => ?_) (ac c hc).2⟩
  obtain ⟨k, l, o', b', g', s, sp, q, e⟩ := src c hc p (cv _ ((I.want_of _ _ g).2 y))
  exact ((I.bind _ _ _ _ 0 c _ _ cl (fr _ k l) g g' s.symm (same_rerun _ _ _) hc (ac c hc).1 sp).2 rfl p y q).trans e.symm
/-- **The rewinding bound.** c bounds the mean number of reruns read (cost gives T/4). -/
theorem bound (m0 : 0 ≤ m) (N0 : 0 < N) {c : ℝ}
    (hc : (U _).E (fun ω => (U (Fin N → Run Ans T)).E fun τ => ∑ j, (reads ask clear want ω τ j : ℝ)) ≤ c) :
    (U (Run Ans T × (Fin N → Run Ans T))).P (fun z => I.Fail ask clear z.1 z.2) ≤ T * m + c / N := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast N0
  refine (E_pair _).trans_le ((Law.E_mono _ fun ω => Law.E_mono _ (g := fun τ => ind (∃ j, I.BadAt (fun t k => if t ≤ j then rerun ask clear ω t (τ k)
    else τ k) j (ω j)) + (∑ j, (reads ask clear want ω τ j : ℝ)) / N) fun τ => ?_).trans ?_)
  · by_cases x : ∀ j, reads ask clear want ω τ j ≠ N
    · exact le_add_of_le_of_nonneg (ind_mono fun h => I.point h x) (by positivity)
    · obtain ⟨j, x⟩ := not_forall.1 x
      refine (ind_le_one _).trans (le_add_of_nonneg_of_le (ind_nonneg _) ((one_le_div n0).2 ?_))
      exact le_trans (by rw [not_not.1 x]) (single_le_sum (f := fun j => (reads ask clear want ω τ j : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ j))
  · simp only [Law.E_add, Law.E_div]
    refine add_le_add ((Law.E_comm _ _ _).trans_le (Law.E_le _ fun τ => (union (fun j ω => I.BadAt (fun t k => if t ≤ j then
      rerun ask clear ω t (τ k) else τ k) j) (fun j ω ω' e => ?_) fun j ω => I.bad_small m0 _ j).trans_eq (by simp))) (div_le_div_of_nonneg_right hc n0.le)
    refine congrArg (I.BadAt · j) (funext fun t => funext fun k => ?_)
    split_ifs with l
    exacts [by rw [(e.mono l).rerun], rfl]
end Iface
end ByteValidator.Core
#print axioms ByteValidator.Core.Iface.bound
#print axioms ByteValidator.Core.cost
