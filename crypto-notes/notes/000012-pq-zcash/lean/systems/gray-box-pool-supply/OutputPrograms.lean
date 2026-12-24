import ProbabilityTools
import CellGates
open Finset QueryDatabase Polynomial FeedForward
namespace GrayBox
/-- An arbitrary program, as functions. The mask a0 and the key nk read the seed s only, and the mask Nf of a
nullifier reads nk and the position only. The mask (M0, Mp) of a note may read all of z = (s, ak, k). -/
structure Prog (S Z Nk K V E N : Type*) [Field K] where
  (a0 : S → V) (nk : S → Nk) (M0 : Z → K) (Mp : Z → E) (Nf : Nk → Kˣ → N)

/-- What a payer commits to for one output, before the challenge chi: any mask, value and address. -/
structure Out (K V E : Type*) where
  (M0 : K) (Mp : E) (Vv : K) (a : V)

variable {S Ak Kx J1 J2 K V E N : Type*} [Field K] [Field E] [AddCommGroup V] [Module K V]
  [AddCommGroup Ak] [Fintype J1] [Fintype J2] [DecidableEq J1] [DecidableEq J2]
  [Fintype S] [Fintype Ak] [Fintype Kx] [Fintype V] [Fintype E]
  (em : Ak →+ (J2 → K)) (G : Prog S (S × Ak × Kx) (J1 → K) K V E N)

/-- The vector (nk, ak). -/
def Prog.key (s : S) (ak : Ak) : J1 ⊕ J2 → K := Sum.elim (G.nk s) (em ak)
/-- The address a = a0 + R (nk, ak), where R j is column j of the matrix, packed into words. -/
def Prog.addr (R : J1 ⊕ J2 → V) (z : S × Ak × Kx) : V := G.a0 z.1 + ∑ j, G.key em z.1 z.2.1 j • R j
/-- Failure event 0: two pairs (s, ak) with one address and different keys. -/
def Prog.BadA (R : J1 ⊕ J2 → V) : Prop :=
  ∃ z z', G.key em z.1 z.2.1 ≠ G.key em z'.1 z'.2.1 ∧ G.addr em R z = G.addr em R z'

theorem lin_dens {J : Type*} [Fintype J] [DecidableEq J] (d : J → K) (c : V) :
    Dens (fun R : J → V => d ≠ 0 ∧ ∑ j, d j • R j = c) (1 / Fintype.card V) := by
  by_cases h : d = 0
  · exact Dens.none (fun _ a => a.1 h) (by positivity)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  refine (dens_shift (fun R : J → V => ∑ j, d j • R j) (fun v => Pi.single i ((d i)⁻¹ • v)) (fun x v => ?_) c).mono
    (fun _ a => a.2) le_rfl
  simp only [Pi.add_apply, smul_add, sum_add_distrib, add_right_inj]
  rw [sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), Pi.single_eq_same, smul_inv_smul₀ hi]

omit [Field E] [Fintype E] [Fintype Kx] in
/-- **Lemma 3**, counted over unordered pairs of seeds. -/
theorem bad_a_density :
    Dens (G.BadA em) (Fintype.card S * (Fintype.card S + 1) / 2 * Fintype.card Ak / Fintype.card V) := by
  classical
  have key : ∀ (R : J1 ⊕ J2 → V) (z z' : S × Ak × Kx), G.key em z.1 z.2.1 ≠ G.key em z'.1 z'.2.1 →
      G.addr em R z = G.addr em R z' → Sum.elim (G.nk z.1 - G.nk z'.1) (em (z.2.1 - z'.2.1)) ≠ 0 ∧
        ∑ j, Sum.elim (G.nk z.1 - G.nk z'.1) (em (z.2.1 - z'.2.1)) j • R j = G.a0 z'.1 - G.a0 z.1 := by
    intro R z z' n e
    have k : Sum.elim (G.nk z.1 - G.nk z'.1) (em (z.2.1 - z'.2.1)) = G.key em z.1 z.2.1 - G.key em z'.1 z'.2.1 := by
      funext j; cases j <;> simp [Prog.key]
    simp only [k, Pi.sub_apply, sub_smul, sum_sub_distrib]
    refine ⟨sub_ne_zero.mpr n, ?_⟩
    rw [sub_eq_sub_iff_add_eq_add, add_comm]; exact e
  refine (Dens.union (univ : Finset (Sym2 S × Ak)) _ fun p _ =>
    lin_dens (Sum.elim (G.nk p.1.out.1 - G.nk p.1.out.2) (em p.2)) (G.a0 p.1.out.2 - G.a0 p.1.out.1)).mono ?_ (le_of_eq ?_)
  · rintro R ⟨z, z', n, e⟩
    have o : s((s(z.1, z'.1)).out.1, (s(z.1, z'.1)).out.2) = s(z.1, z'.1) := Quot.out_eq _
    rcases Sym2.eq_iff.mp o with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨(s(z.1, z'.1), z.2.1 - z'.2.1), mem_univ _, by simpa only [a, b] using key R z z' n e⟩
    · exact ⟨(s(z.1, z'.1), z'.2.1 - z.2.1), mem_univ _, by simpa only [a, b] using key R z' z n.symm e.symm⟩
  · rw [card_univ, Fintype.card_prod, Sym2.card, Nat.cast_mul, Nat.cast_choose_two]
    push_cast; ring

variable (pack : K × V → E × E)
/-- The note commitment y(M, V, a, chi). -/
def rowy (M0 : K) (Mp : E) (Vv : K) (a : V) (chi : E) : K × E :=
  (M0 + Vv, Mp + chi * (pack (Vv, a)).1 + chi ^ 2 * (pack (Vv, a)).2)
def Out.y (o : Out K V E) (chi : E) := rowy pack o.M0 o.Mp o.Vv o.a chi
/-- The conclusion of Lemma 4 fails: an opening of the commitment with another value or address. -/
def Prog.BadR (R : J1 ⊕ J2 → V) (o : Out K V E) (chi : E) : Prop :=
  ∃ z Vv, rowy pack (G.M0 z) (G.Mp z) Vv (G.addr em R z) chi = o.y pack chi ∧ (Vv, G.addr em R z) ≠ (o.Vv, o.a)

theorem quad (a b c : E) : Dens (fun x => (b, c) ≠ 0 ∧ a + x * b + x ^ 2 * c = 0) (2 / Fintype.card E) := by
  by_cases h : (b, c) = 0
  · exact Dens.none (fun _ a => a.1 h) (by positivity)
  refine (dens_poly (C c * X ^ 2 + C b * X + C a) (fun e => h ?_) 2 natDegree_quadratic_le).mono
    (fun x hx => ?_) (by simp)
  · have h1 := congrArg (coeff · 1) e
    have h2 := congrArg (coeff · 2) e
    simp [coeff_X, coeff_C, coeff_X_pow] at h1 h2
    simp [h1, h2]
  · simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]; linear_combination hx.2

omit [Fintype V] [DecidableEq J1] [DecidableEq J2] in
/-- **Lemma 4.** -/
theorem bad_r_density (hp : pack.Injective) (R : J1 ⊕ J2 → V) (o : Out K V E) :
    Dens (G.BadR em pack R o) (2 * Fintype.card (S × Ak × Kx) / Fintype.card E) := by
  refine (Dens.union (univ : Finset (S × Ak × Kx)) _ fun z _ => quad (G.Mp z - o.Mp)
    ((pack (o.M0 + o.Vv - G.M0 z, G.addr em R z)).1 - (pack (o.Vv, o.a)).1)
    ((pack (o.M0 + o.Vv - G.M0 z, G.addr em R z)).2 - (pack (o.Vv, o.a)).2)).mono ?_ (le_of_eq ?_)
  · rintro chi ⟨z, Vv, e, n⟩
    simp only [rowy, Out.y, Prod.mk.injEq] at e
    obtain rfl : Vv = o.M0 + o.Vv - G.M0 z := by linear_combination e.1
    refine ⟨z, mem_univ _, fun h => n (hp ?_), by linear_combination e.2⟩
    simp only [Prod.mk_eq_zero, sub_eq_zero] at h
    exact Prod.ext h.1 h.2
  · rw [card_univ]; ring

omit [Field E] [Fintype E] [Fintype Kx] [Fintype S] [Fintype Ak] [Fintype V] [DecidableEq J1] [DecidableEq J2] in
/-- Outside event 0, an address fixes (nk, ak). -/
theorem keys_eq {R} (h : ¬ G.BadA em R) {z z'} (e : G.addr em R z = G.addr em R z') :
    G.nk z.1 = G.nk z'.1 ∧ em z.2.1 = em z'.2.1 := by
  have k : G.key em z.1 z.2.1 = G.key em z'.1 z'.2.1 := by_contra fun n => h ⟨_, _, n, e⟩
  exact ⟨funext fun j => congrFun k (.inl j), funext fun j => congrFun k (.inr j)⟩

section NullifierItems
variable [AddCommGroup N] [Module K N] [Fintype N] {Y X H : Type*} [DecidableEq Y] [Fintype Y] [Fintype X]
/-- The value of an item at (eta, eta'): a record item (c, some i) is c + i eta, and a dummy item (c, none) is c + eta'. -/
def nfp (a : N × Option Kˣ) (c : N × N) : N := match a.2 with
  | some i => a.1 + (i : K) • c.1
  | none => a.1 + c.2

/-- **Lemma 5**, one item. -/
theorem nf_unif (a : N × Option Kˣ) (c : N) : Dens (fun w => nfp a w = c) (1 / Fintype.card N) := by
  rcases a with ⟨a, _ | i⟩
  · exact dens_shift _ (fun v => (0, v)) (fun x v => by simp [nfp, add_assoc]) c
  · exact dens_shift _ (fun v => ((i : K)⁻¹ • v, 0)) (fun x v => by simp [nfp, add_assoc, smul_inv_smul₀ i.ne_zero]) c

/-- **Lemma 5**, two items of one challenge. -/
theorem nf_same (a b : N × Option Kˣ) : Dens (fun w => a.2 ≠ b.2 ∧ nfp a w = nfp b w) (1 / Fintype.card N) := by
  by_cases h : a.2 = b.2
  · exact Dens.none (fun _ a => a.1 h) (by positivity)
  have : ∃ σ : N → N × N, ∀ x v, nfp a (x + σ v) - nfp b (x + σ v) = nfp a x - nfp b x + v := by
    rcases a with ⟨a, _ | i⟩ <;> rcases b with ⟨b, _ | j⟩
    · exact absurd rfl h
    · exact ⟨fun v => (0, v), fun x v => by simp [nfp]; abel⟩
    · exact ⟨fun v => (0, -v), fun x v => by simp [nfp]; abel⟩
    · have n : (i : K) - j ≠ 0 := sub_ne_zero.mpr fun e => h (by simp [Units.ext e])
      refine ⟨fun v => (((i : K) - j)⁻¹ • v, 0), fun x v => ?_⟩
      have := smul_inv_smul₀ n v
      rw [sub_smul] at this
      simp only [nfp, Prod.fst_add, smul_add]
      conv_rhs => rw [← this]
      abel
  obtain ⟨σ, hσ⟩ := this
  exact (dens_shift (fun w => nfp a w - nfp b w) σ hσ 0).mono (fun _ e => sub_eq_zero.mpr e.2) le_rfl

/-- Among at most g items of one challenge, two of different kind or position meet with density at most g²/(2|N|). -/
theorem nf_inside (T : Finset (N × Option Kˣ)) (g : ℕ) (hg : T.card ≤ g) :
    Dens (fun w => ∃ a ∈ T, ∃ b ∈ T, a.2 ≠ b.2 ∧ nfp a w = nfp b w) (g ^ 2 / 2 * (1 / Fintype.card N)) := by
  classical
  refine (Dens.union (T.powersetCard 2) (fun U w => ∃ a b, U = {a, b} ∧ a.2 ≠ b.2 ∧ nfp a w = nfp b w)
    (e := 1 / Fintype.card N) fun U hU => ?_).mono ?_ ?_
  · obtain ⟨x, y, n, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hU).2
    refine (nf_same x y).mono ?_ le_rfl
    rintro w ⟨a, b, e, d, m⟩
    have ha : a ∈ ({x, y} : Finset _) := e ▸ by simp
    have hb : b ∈ ({x, y} : Finset _) := e ▸ by simp
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [absurd rfl d, ⟨d, m⟩, ⟨d.symm, m.symm⟩, absurd rfl d]
  · rintro w ⟨a, ha, b, hb, d, m⟩
    refine ⟨{a, b}, mem_powersetCard.mpr ⟨?_, card_pair fun e => d (by rw [e])⟩, a, b, rfl, d, m⟩
    exact insert_subset ha (singleton_subset_iff.mpr hb)
  · rw [card_powersetCard, Nat.cast_choose_two]
    have : (T.card : ℝ) ≤ g := by exact_mod_cast hg
    have : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
    gcongr
    nlinarith

/-- Failure event 7 on a trace of queries. C l d lists the items of the record challenge d, and ok l d is the test
that its answer must pass. -/
def Event7 (q : H → Y) (C : List (Y × X) → H → Finset (N × Option Kˣ)) (ok : List (Y × X) → H → X → Prop)
    (eta : X → N × N) (l : List (Y × X)) : Prop :=
  ∃ d d' x x' a a', Rec q C l d x a ∧ Rec q C l d' x' a' ∧ ok l d x ∧ ok l d' x' ∧
    (d ≠ d' ∨ a.2 ≠ a'.2) ∧ nfp a (eta x) = nfp a' (eta x')

omit [Fintype N] [Fintype Y] [Fintype X] in
/-- Each of the page's three coincidences is an instance of event 7: items of two challenges, record items of
different positions, and a dummy item with a record item. -/
theorem event7_of {q : H → Y} {C : List (Y × X) → H → Finset (N × Option Kˣ)} {ok : List (Y × X) → H → X → Prop}
    {eta : X → N × N} {l d d' x x' a a'} (r : Rec q C l d x a) (r' : Rec q C l d' x' a') (o : ok l d x)
    (o' : ok l d' x') (m : nfp a (eta x) = nfp a' (eta x'))
    (h : d ≠ d' ∨ (∃ i i', i ≠ i' ∧ a.2 = some i ∧ a'.2 = some i') ∨ (∃ i, a.2 = none ∧ a'.2 = some i)) :
    Event7 q C ok eta l := by
  refine ⟨d, d', x, x', a, a', r, r', o, o', h.imp_right ?_, m⟩
  rintro (⟨i, i', n, e, e'⟩ | ⟨i, e, e'⟩) <;> simp [*]

/-- **Theorem 3, the classical bound.** The challenge d is asked under the parameter set par l d, fixed before it, and
an answer under the set p is valid with density ρ p. The page's C is g, which bounds the number of items, and C-bar is
gb, which bounds ρ times that number. -/
theorem nullifier_bound {Par : Type*} (q : H → Y) (hq : q.Injective) (C : List (Y × X) → H → Finset (N × Option Kˣ))
    (hC : Stable q C) (par : List (Y × X) → H → Par) (hP : Stable q par) (ok : Par → X → Prop) (eta : X → N × N)
    (ρ : Par → ℝ) (hρ : ∀ p, 0 ≤ ρ p) (hr : ∀ p, Reg (ok p) eta (ρ p)) (g : ℕ) (gb : ℝ) (g0 : 0 ≤ gb)
    (hg : ∀ l h, (C l h).card ≤ g) (hb : ∀ l h, ρ (par l h) * (C l h).card ≤ gb)
    (Q : ℕ) (t : DT Y X) (hQ : t.depthLE Q) :
    PrLe t (Event7 q C (fun l d => ok (par l d)) eta) ((Q ^ 2 * gb ^ 2 + Q * g * gb) / (2 * Fintype.card N)) := by
  have hok : ∀ p, Dens (ok p) (ρ p) := fun p =>
    ((hr p).push (hρ p) (R := fun _ => True) (e := 1) (by simp [Dens])).mono (fun _ a => ⟨a, trivial⟩) (by simp)
  have a := pair_rom q hq C hC (fun l d => ok (par l d)) (fun p l d e => by simp only [hP p l d e])
    (fun a x => nfp a (eta x)) (fun l d => ρ (par l d)) gb _ (fun _ _ => hρ _) g0 (by positivity) hb
    (fun _ _ => hok _) (fun _ _ a c => (hr _).push (hρ _) (nf_unif a c)) Q t hQ
  have b := one_rom q hq (fun l d => (par l d, C l d)) (fun p l d e => by simp only [hP p l d e, hC p l d e])
    (fun _ T x => ok T.1 x ∧ ∃ a ∈ T.2, ∃ b ∈ T.2, a.2 ≠ b.2 ∧ nfp a (eta x) = nfp b (eta x))
    (g * gb / 2 * (1 / Fintype.card N)) (by positivity)
    (fun l h => ((hr _).push (hρ _) (nf_inside (C l h) _ le_rfl)).mono (fun _ a => a) (by
      have u : ((C l h).card : ℝ) ≤ g := by exact_mod_cast hg l h
      have v := mul_le_mul u (hb l h) (mul_nonneg (hρ _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))) Q t hQ
  rw [prLe_iff] at *
  refine (a.or b).mono ?_ (le_of_eq (by ring))
  rintro G ⟨d, d', x, x', a, a', r, r', o, o', n, m⟩
  by_cases e : d = d'
  · subst e
    obtain rfl := Option.some.inj (r.1.symm.trans r'.1)
    exact .inr ⟨d, x, r.1, o, a, r.2, a', r'.2, n.resolve_left (by simp), m⟩
  · exact .inl ⟨d, d', x, x', a, a', e, r, r', o, o', m⟩

end NullifierItems
end GrayBox
#print axioms GrayBox.bad_a_density
#print axioms GrayBox.bad_r_density
#print axioms GrayBox.nf_unif
#print axioms GrayBox.nf_same
#print axioms GrayBox.event7_of
#print axioms GrayBox.nullifier_bound
