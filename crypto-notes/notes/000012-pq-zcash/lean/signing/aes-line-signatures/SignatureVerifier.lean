import RoundChallengeBounds
import RoundByRoundChains
/-! The line protocol as a Proto, and the logs that hold an accepting run of the verifier. -/
open Finset BigOperators Sum
namespace Line
open OracleChains Par
set_option linter.unusedSectionVars false
variable {F E L I Mk κ τ : Type} [Field F] [Field E] [AddCommGroup L] [Algebra F E]
  [CharP F 2] [CharP E 2] [Fintype Mk] [Fintype κ] [Fintype τ] [Finite E] [Finite F]
  {Fs Ad Pay Dt Lb Xs Y Dat C : Type} [Fintype Y] [Nonempty Y] [Fintype Xs] [Finite C]
local notation "V" => Cont F E I Mk

lemma nc_fib {z : Y → Prop} {c : Y → C} {f : ℕ} (h : ∀ a, {y | z y ∧ c y = a}.ncard ≤ f) (p : C → Prop)
    {n : ℕ} (hn : {a | p a}.ncard ≤ n) : Pr (fun y => z y ∧ p (c y)) ≤ (n * f : ℕ) / Fintype.card Y := by
  rw [Pr_eq]; gcongr
  rw [Set.ncard_eq_toFinset_card] at hn
  exact le_trans (Set.ncard_le_ncard fun y hy => by exact ⟨c y, by simpa using hy.2, hy.1, rfl⟩)
    ((nc_union _ _ f fun a _ => h a).trans (Nat.mul_le_mul_right _ hn))

/-- wire format: parsers are arbitrary total functions; challenge decoders are given by fibre sizes -/
structure Wire (S : Par F E L I Mk κ τ) (T : Tr Ad Pay Dt Lb (τ × Xs) Y) (Fs Dat C : Type) where
  n1 : ℕ
  n2 : ℕ
  n3 : ℕ
  salt : List Dat → Fs
  root : List Dat → Ad → Lb
  rel : Y → List Dat → Rel S
  R : List Dat → E × E
  P : List Dat → τ → L
  A : List Dat → ℕ → E
  xs : Xs → F
  asm : List Dt → V
  /-- what call 0 determines, F-linearly -/
  p0 : V →ₗ[F] (I → F)
  hp0 : ∀ w w', w.getLast? = w'.getLast? → p0 (asm w) = p0 (asm w')
  g : Y → E × E
  hg : Function.Injective g
  z2 : Y → Prop
  c2 : Y → C
  f2 : ℕ
  h2 : ∀ a, {y | z2 y ∧ c2 y = a}.ncard ≤ f2
  γ : C → L
  hγ : Function.Injective γ
  al : C → E
  fa : ℕ
  hal : ∀ a, {c | al c = a}.ncard ≤ fa
  z3 : Y → Prop
  x : Y → τ → F
  f3 : ℕ
  h3 : ∀ a, {y | z3 y ∧ x y = a}.ncard ≤ f3
  q : Fin T.h → ℝ
  q0 : ∀ l, 0 ≤ q l
  hq : ∀ a b, Pr (T.lab a · = b) ≤ q (T.lvl a)
  /-- host rounds after the third challenge (fold): Hst .. v l4 = the claim about v left by the calls l4 is true -/
  Hst : Y → List (Dat × Y) → List (Dat × Y) → List (Dat × Y) → (τ → V) → List (Dat × Y) → Prop
  hH : ∀ ak l1 l2 l3 v l4 d, z2 (top ak l2) → z3 (top ak l3) → Z (rel ak (l1.map (·.1))) (al (c2 (top ak l2))) (S.mB v) (S.mM v)
      (S.Dx (x (top ak l3))) ≠ ∑ j ∈ S.J, A (l3.map (·.1)) j * S.Dx (x (top ak l3)) ^ (S.d - j) →
    (∀ l, l <:+ l4 → l ≠ [] → ¬ Hst ak l1 l2 l3 v l) →
    Pr (fun y => Hst ak l1 l2 l3 v ((d, y) :: l4)) ≤ (S.d * f3 : ℕ) / Fintype.card Y

namespace Wire
variable {S : Par F E L I Mk κ τ} {T : Tr Ad Pay Dt Lb (τ × Xs) Y} (ω : Wire S T Fs Dat C)
def pts (Λ : Set ((τ × Xs) × List Dt)) : Set (τ × F × V) := (fun b => (b.1.1, ω.xs b.1.2, ω.asm b.2)) '' Λ
/-- the call-0 part of the slope extends to a valid witness -/
def Key (ρ : Rel S) (U : V) : Prop := ∃ U' : V, Valid ρ U'.1.1 ∧ ω.p0 U' = ω.p0 U
abbrev ds (l : List (Dat × Y)) := l.map Prod.fst
def B (ak : Y) (l : List (Dat × Y)) (Λ : Set ((τ × Xs) × List Dt)) : Prop :=
  (l.length = ω.n1 + 1 ∧ S.badRound1 (ω.pts Λ) (ω.g (top ak l))) ∨
  (∃ l1 l2, l = l2 ++ l1 ∧ l1.length = ω.n1 + 1 ∧ l2.length = ω.n2 + 1 ∧ ω.z2 (top ak l2) ∧
    badRound2 (ω.rel ak (ds l1)) (ω.pts Λ) (ω.g (top ak l1)) (ω.R (ds l2)) (ω.al (ω.c2 (top ak l2)))
      (ω.γ (ω.c2 (top ak l2)))) ∨
  (∃ l1 l2 l3, l = l3 ++ (l2 ++ l1) ∧ l1.length = ω.n1 + 1 ∧ l2.length = ω.n2 + 1 ∧ l3.length = ω.n3 + 1 ∧
    ω.z2 (top ak l2) ∧ ω.z3 (top ak l3) ∧
    badRound3 (ω.rel ak (ds l1)) (ω.Key (ω.rel ak (ds l1))) (ω.pts Λ) (ω.g (top ak l1)) (ω.R (ds l2))
      (ω.al (ω.c2 (top ak l2))) (ω.γ (ω.c2 (top ak l2))) (ω.P (ds l3)) (ω.A (ds l3)) (ω.x (top ak l3)))
variable (T) in
/-- P(w,u) = τ C(NL + w + u m_0, 2) -/
def PP (c : ℕ × ℕ) : ℕ :=
  Fintype.card τ * (Fintype.card Xs * T.kk 0 T.h + c.1 + c.2 * T.kk 1 T.h).choose 2
/-- |Y| * eps(w,u) -/
def en (c : ℕ × ℕ) : ℕ :=
  max ((PP T c + 1).choose 2 * S.n ^ 2) (max ((PP T c + (S.s - 1) * ω.fa) * ω.f2) (S.d * ω.f3))

lemma small {c Λ} (h : T.Small c Λ) :
    ∃ Λ' : Finset (τ × F × V), ω.pts Λ = Λ' ∧ (pairs Λ').card ≤ 2 * PP T c := by
  classical
  obtain ⟨s, -, hs⟩ := ((h Set.univ _ ⟨univ, le_rfl, by simp⟩).image
    fun b => (b.1.1, ω.xs b.1.2, ω.asm b.2)).exact
  have e : ω.pts Λ = s := by ext a; simp [hs, pts]
  refine ⟨s, e, pairs_le _ _ fun t => ?_⟩
  obtain ⟨s', h1, h2⟩ := (h {p | p.1 = t} _ ⟨univ.image (t, ·), card_image_le, by
    rintro ⟨_, x⟩ rfl; simp⟩).image fun b => (b.1.1, ω.xs b.1.2, ω.asm b.2)
  refine le_trans (Set.ncard_le_ncard (t := s') fun a ha => h2 a ?_) (by rwa [Set.ncard_coe_finset])
  obtain ⟨b, hb, rfl⟩ : a ∈ ω.pts Λ := e ▸ ha.1
  exact ⟨b, ⟨hb, ha.2⟩, rfl⟩

lemma slope_mono {Λ Λ' : Set (τ × F × V)} (h : Λ ⊆ Λ') {U} : Slope Λ U → Slope Λ' U :=
  fun ⟨e, x, v, x', v', a, b, c⟩ => ⟨e, x, v, x', v', h a, h b, c⟩

lemma nokey_mono {Λ Λ' ρ} (k : ∀ b ∈ Λ', ∃ w, (b.1, w) ∈ Λ ∧ w.getLast? = b.2.getLast?)
    (nk : ¬ ∃ U, Slope (ω.pts Λ) U ∧ ω.Key ρ U) : ¬ ∃ U, Slope (ω.pts Λ') U ∧ ω.Key ρ U := by
  rintro ⟨_, ⟨e, x, u, x', u', ⟨b, hb, q⟩, ⟨b', hb', q'⟩, c, rfl⟩, U', kv, ke⟩
  obtain ⟨w, w1, w2⟩ := k b hb
  obtain ⟨w', w1', w2'⟩ := k b' hb'
  simp only [Prod.mk.injEq] at q q'
  refine nk ⟨_, ⟨e, x, ω.asm w, x', ω.asm w', ⟨_, w1, by simp [q]⟩, ⟨_, w1', by simp [q']⟩, c, rfl⟩,
    U', kv, ?_⟩
  simp only [ke, map_smul, map_add, ω.hp0 _ _ w2, ω.hp0 _ _ w2', q, q']

noncomputable def protoCons : Proto T Fs Dat where
  n1 := ω.n1
  salt d l := ω.salt (d :: ds l)
  root d l := ω.root (d :: ds l)
  B := ω.B
  ε c := ω.en c / Fintype.card Y
  ε0 c := by positivity
  q := ω.q
  q0 := ω.q0
  hq := ω.hq
  mono := by
    intro ak l Λ Λ' h k
    have m : ω.pts Λ ⊆ ω.pts Λ' := Set.image_mono h
    rintro (⟨e, b⟩ | ⟨l1, l2, e1, e2, e3, e4, b⟩ | ⟨l1, l2, l3, e1, e2, e3, e4, e5, e6, ⟨v, hv, a⟩, nk⟩)
    · exact .inl ⟨e, b.imp (fun ⟨U, U', a, b, c⟩ => ⟨U, U', slope_mono m a, slope_mono m b, c⟩)
        fun ⟨e, x, v, v', a, b, c⟩ => ⟨e, x, v, v', m a, m b, c⟩⟩
    · exact .inr (.inl ⟨l1, l2, e1, e2, e3, e4, b.imp
        (fun ⟨e, x, v, x', v', a, b, c⟩ => ⟨e, x, v, x', v', m a, m b, c⟩)
        fun ⟨U, a, c⟩ => ⟨U, slope_mono m a, c⟩⟩)
    · exact .inr (.inr ⟨l1, l2, l3, e1, e2, e3, e4, e5, e6, ⟨v, fun e => m (hv e), a⟩, ω.nokey_mono k nk⟩)
  rbr := by
    intro ak l d Λ c sm nb
    obtain ⟨Λ', eΛ, hP⟩ := ω.small sm
    by_cases q : ∃ y, ω.B ak ((d, y) :: l) Λ
    swap; · exact (Pr_false fun y h => q ⟨y, h⟩).trans_le (by positivity)
    have fin : ∀ {n : ℕ}, n ≤ ω.en c → (n : ℝ) / Fintype.card Y ≤ ω.en c / Fintype.card Y :=
      fun h => by gcongr
    obtain ⟨y0, ⟨e, -⟩ | ⟨l1, _ | ⟨_, l2⟩, e1, e2, e3, -⟩ | ⟨l1, l2, _ | ⟨_, l3⟩, e1, e2, e3, e4, e5, -⟩⟩ := q
    · refine le_trans (Pr_mono ?_) ((nc_fib (z := fun _ => True) (c := ω.g) (f := 1) (fun a =>
        (Set.ncard_le_one (Set.toFinite _)).2 fun _ h _ h' => ω.hg (h.2.trans h'.2.symm)) _
        (round1 (S := S) Λ' _ hP)).trans (fin (by rw [mul_one]; exact le_max_left _ _)))
      rintro y (⟨-, b⟩ | ⟨_, _, f, _, _, -⟩ | ⟨_, _, _, f, _, _, -⟩)
      · exact ⟨trivial, eΛ ▸ b⟩
      all_goals (have := congrArg List.length f; simp at this e; omega)
    · simp at e3
    · cases e1
      have n1 : ¬ S.badRound1 Λ' (ω.g (top ak l1)) := fun b =>
        nb l1 (List.suffix_append _ _) (by omega) (.inl ⟨e2, eΛ ▸ b⟩)
      refine le_trans (Pr_mono ?_) ((nc_fib ω.h2 _ (round2 (ω.rel ak (ds l1)) ω.γ ω.hγ ω.al _ ω.hal Λ' _ hP _
        (ω.R (d :: ds l2)) n1)).trans (fin (le_max_of_le_right (le_max_left _ _))))
      rintro y (⟨f, -⟩ | ⟨_, _, f, f1, _, z, b⟩ | ⟨_, _, _, f, _, _, _, -⟩)
      · simp at f e3; omega
      · obtain ⟨rfl, rfl⟩ := List.append_inj' (s₁ := (d, y) :: l2) f (e2.trans f1.symm)
        exact ⟨z, eΛ ▸ b⟩
      · have := congrArg List.length f; simp at this e3; omega
    · simp at e4
    · cases e1
      have n1 : ¬ S.badRound1 (ω.pts Λ) (ω.g (top ak l1)) := fun b =>
        nb l1 ((List.suffix_append _ _).trans (List.suffix_append _ _)) (by omega) (.inl ⟨e2, b⟩)
      have n2 := fun b => nb (l2 ++ l1) (List.suffix_append _ _) (by simp; omega)
        (.inr (.inl ⟨l1, l2, rfl, e2, e3, e5, b⟩))
      refine le_trans (Pr_mono ?_) ((nc_fib ω.h3 _ (round3 (ω.rel ak (ds l1)) (ω.Key (ω.rel ak (ds l1)))
        (fun U h => ⟨U, h, rfl⟩) _ _ _ _ _ (ω.P (d :: ds l3)) (ω.A (d :: ds l3)) n1 n2)).trans
        (fin (le_max_of_le_right (le_max_right _ _))))
      rintro y (⟨f, -⟩ | ⟨_, _, f, _, _, -⟩ | ⟨_, _, _, f, f1, f2, _, _, z, b⟩)
      · simp at f; omega
      · have := congrArg List.length f; simp at this; omega
      · obtain ⟨rfl, f'⟩ := List.append_inj' (s₁ := (d, y) :: l3) f (by simp [*])
        obtain ⟨rfl, rfl⟩ := List.append_inj' f' (e2.trans f1.symm)
        exact ⟨z, b⟩

def badHost (ak : Y) (l : List (Dat × Y)) (Λ : Set ((τ × Xs) × List Dt)) : Prop :=
  ∃ l1 l2 l3 l4, l = l4 ++ (l3 ++ (l2 ++ l1)) ∧ l1.length = ω.n1 + 1 ∧ l2.length = ω.n2 + 1 ∧
    l3.length = ω.n3 + 1 ∧ l4 ≠ [] ∧ ω.z2 (top ak l2) ∧ ω.z3 (top ak l3) ∧
    (∃ v : τ → V, (∀ e, (e, ω.x (top ak l3) e, v e) ∈ ω.pts Λ) ∧
      (∀ e, S.G' (ω.γ (ω.c2 (top ak l2))) (S.G (ω.g (top ak l1)) (v e) + ω.x (top ak l3) e • ω.R (ds l2)) =
        ω.P (ds l3) e) ∧ ω.Hst ak l1 l2 l3 v l4) ∧
    ¬ ∃ U, Slope (ω.pts Λ) U ∧ ω.Key (ω.rel ak (ds l1)) U

/-- the bad predicate B, together with badHost for the host rounds -/
noncomputable def proto : Proto T Fs Dat :=
  { ω.protoCons with
    B ak l Λ := ω.B ak l Λ ∨ ω.badHost ak l Λ
    mono := fun ak l Λ Λ' h k b => b.imp (ω.protoCons.mono ak l Λ Λ' h k)
      fun ⟨l1, l2, l3, l4, e0, e1, e2, e3, e4, e5, e6, ⟨v, hv, a⟩, nk⟩ =>
        ⟨l1, l2, l3, l4, e0, e1, e2, e3, e4, e5, e6, ⟨v, fun e => Set.image_mono h (hv e), a⟩,
          ω.nokey_mono k nk⟩
    rbr := by
      intro ak l d Λ c sm nb
      by_cases q : ∃ y, ω.badHost ak ((d, y) :: l) Λ
      swap
      · exact (Pr_mono fun y h => h.resolve_right fun b => q ⟨y, b⟩).trans
          (ω.protoCons.rbr ak l d Λ c sm fun l2 s n b => nb l2 s n (.inl b))
      obtain ⟨y0, l1, l2, l3, _ | ⟨_, l4⟩, e0, e1, e2, e3, e4, e5, e6, ⟨v, hv, hP, -⟩, nk⟩ := q
      · exact absurd rfl e4
      cases e0
      have s3 : l3 ++ (l2 ++ l1) <:+ _ := List.suffix_append l4 _
      have s2 : l2 ++ l1 <:+ _ := (List.suffix_append _ _).trans s3
      have nb' := fun l s (n : ω.n1 < l.length) => nb l s n
      have n1 := fun b => nb' l1 ((List.suffix_append _ _).trans s2) (by omega) (.inl (.inl ⟨e1, b⟩))
      have n2 := fun b => nb' _ s2 (by simp; omega) (.inl (.inr (.inl ⟨l1, l2, rfl, e1, e2, e5, b⟩)))
      refine le_trans (Pr_mono ?_) ((ω.hH ak l1 l2 l3 v l4 d e5 e6 (fun z => nb' _ s3 (by simp; omega)
        (.inl (.inr (.inr ⟨l1, l2, l3, rfl, e1, e2, e3, e5, e6, ⟨v, hv, hP, z⟩, nk⟩)))) ?_).trans ?_)
      · rintro y ((⟨f, -⟩ | ⟨_, _, f, _, _, -⟩ | ⟨_, _, _, f, _, _, _, -⟩) |
          ⟨_, _, _, _, f, f1, f2, f3, _, _, _, ⟨v', hv', hP', b⟩, -⟩)
        · simp at f; omega
        · have := congrArg List.length f; simp at this; omega
        · have := congrArg List.length f; simp at this; omega
        · obtain ⟨rfl, g⟩ := List.append_inj' (s₁ := (d, y) :: l4) f (by simp [e1, e2, e3, f1, f2, f3])
          obtain ⟨rfl, g'⟩ := List.append_inj' g (by simp [e1, e2, f1, f2])
          obtain ⟨rfl, rfl⟩ := List.append_inj' g' (e1.trans f1.symm)
          rwa [show v = v' from funext fun e =>
            (pass_pair _ n1 n2 (hv e) (hv' e) ((hP e).trans (hP' e).symm)).1 rfl]
      · rintro l ⟨t, rfl⟩ ne b
        exact nb' (l ++ (l3 ++ (l2 ++ l1))) ⟨t, by simp⟩ (by simp; omega)
          (.inr ⟨l1, l2, l3, l, rfl, e1, e2, e3, ne, e5, e6, ⟨v, hv, hP, b⟩, nk⟩)
      · show _ ≤ (ω.en c : ℝ) / Fintype.card Y
        gcongr; exact le_max_of_le_right (le_max_right _ _) }

local notation "Log" => List (((Fs × Ad × Pay) ⊕ (ℕ × Y × Dat)) × Y)
/-- D holds the chains of an accepting run, and D with D0 holds its τ paths. The run ends with the equation for Z
(the verifier V) or, after the calls l4, with the host's claim (V'). -/
def Accept (D0 D : Log) (ak : Y) (l1 : List (Dat × Y)) : Prop :=
  ∃ l2 l3 l4, l1.length = ω.n1 + 1 ∧ l2.length = ω.n2 + 1 ∧ l3.length = ω.n3 + 1 ∧
    Ch D ak (l4 ++ (l3 ++ (l2 ++ l1))) ∧ ω.z2 (top ak l2) ∧ ω.z3 (top ak l3) ∧
    ∃ (i : τ → Xs) (w : τ → List Dt), (∀ e, ω.xs (i e) = ω.x (top ak l3) e ∧
        T.Op (sel (ω.salt (ds l1)) (D ++ D0)) ∅ (e, i e) T.h (ω.root (ds l1)) (w e)) ∧
      ((Acc (ω.rel ak (ds l1)) (ω.g (top ak l1)) (ω.al (ω.c2 (top ak l2))) (ω.γ (ω.c2 (top ak l2)))
        (ω.x (top ak l3)) (ω.R (ds l2)) (ω.P (ds l3)) (ω.A (ds l3)) fun e => ω.asm (w e)) ∨
       (l4 ≠ [] ∧ (∀ e, S.G' (ω.γ (ω.c2 (top ak l2))) (S.G (ω.g (top ak l1)) (ω.asm (w e)) +
          ω.x (top ak l3) e • ω.R (ds l2)) = ω.P (ds l3) e) ∧
        ω.Hst ak l1 l2 l3 (fun e => ω.asm (w e)) l4))
/-- the list of the commitment l1, without wildcards, has a slope that extends to a valid witness -/
def Ext (D0 D : Log) (ak : Y) (l1 : List (Dat × Y)) : Prop :=
  ∃ U, Slope (ω.pts (T.Lam (sel (ω.salt (ds l1)) (D ++ D0)) ∅ (ω.root (ds l1)))) U ∧ ω.Key (ω.rel ak (ds l1)) U
def Win (D0 D : Log) : Prop := ∃ ak l1, ω.Accept D0 D ak l1 ∧ ¬ ω.Ext D0 D ak l1

theorem win_bad {D0 D} (h : ω.Win D0 D) : ∃ ρ, ω.proto.bad D0 D ρ ∅ := by
  obtain ⟨ak, _ | ⟨⟨d, ρ⟩, l0⟩, ⟨l2, l3, l4, e1, e2, e3, c, z2, z3, i, w, o, a | a⟩, nk⟩ := h
  · simp at e1
  · simp at e1
  · refine ⟨ρ, ak, l0, d, l3 ++ l2, Nat.succ.inj e1, by simpa using c.suffix, .inl <| .inr (.inr
      ⟨_, l2, l3, List.append_assoc .., e1, e2, e3, z2, z3, ⟨_, fun e => ?_, a⟩, nk⟩)⟩
    exact ⟨((e, i e), w e), .inr (o e).2, by simp [(o e).1]⟩
  · refine ⟨ρ, ak, l0, d, l4 ++ (l3 ++ l2), Nat.succ.inj e1, by simpa using c, .inr
      ⟨_, l2, l3, l4, by simp, e1, e2, e3, a.1, z2, z3, ⟨_, fun e => ?_, a.2⟩, nk⟩⟩
    exact ⟨((e, i e), w e), .inr (o e).2, by simp [(o e).1]⟩

#print axioms win_bad
end Wire
end Line
