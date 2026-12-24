import MaskedHiding.TopUpperLevels
open Finset Classical Module
noncomputable section
namespace MaskedHiding.HidingStatements
open Reproofs Law MaskedHiding

theorem hybrid_mask {Ω : Type} [Finite Ω] [AddCommGroup Ω] {s : ℕ} {V : Fin s → Type} [∀ i, Finite (V i)]
    [∀ i, Nonempty (V i)] (φ : ∀ i, Ω → V i) (S : Fin s → Set Ω) [∀ i, Nonempty (S i)]
    (ha : ∀ x i j, j < i → ∀ σ ∈ S i, φ j (x + σ) = φ j x)
    (hb : ∀ x i, (unif (S i)).map (fun σ => φ i (x + σ)) = unif (V i)) :
    (unif Ω).map (fun x i => φ i x) = unif (∀ i, V i) := sweep φ S ha hb

theorem sweep_rank {Ω V : Type} [Finite Ω] [AddCommGroup Ω] [Finite V] [AddCommGroup V] (φ : Ω → V)
    (S : AddSubgroup Ω) (x : Ω) (L : S →+ V) (hL : Function.Surjective L)
    (h : ∀ σ : S, φ (x + σ) - φ x = L σ) : (unif S).map (fun σ => φ (x + σ)) = unif V := by
  rw [← onto_unif L hL (φ x)]; simp only [← h, add_sub_cancel]

/-- n messages; ν is the law of the strategy's coins. -/
theorem equal_traces {Msg C Ω Ω' R : Type} (Ps : List C → Prop) (μ : Law Ω) (μ' : Law Ω')
    (P : Ω → List C → Msg) (P' : Ω' → List C → Msg) (n : ℕ)
    (h : ∀ c, Ps c → c.length < n → μ.map (fun x => msgs (P x) c) = μ'.map fun x => msgs (P' x) c)
    (ν : Law R) (Γ : R → List Msg → C) :
    (ν.bind fun r => μ.map fun x => (r, trace Ps (P x) (Γ r) n))
      = ν.bind fun r => μ'.map fun x => (r, trace Ps (P' x) (Γ r) n) := by
  refine congrArg ν.bind (funext fun r => ext_E fun f => ?_)
  simpa using congrArg (fun l => Law.E l fun v => f (r, v)) (trace_law Ps (Γ r) μ μ' P P' n h)

theorem traces_full {Msg C Ω Ω' : Type} (Ps : List C → Prop) (μ : Law Ω) (μ' : Law Ω')
    (P : Ω → List C → Msg) (P' : Ω' → List C → Msg) (n : ℕ)
    (h : ∀ c, Ps c → c.length + 1 = n → μ.map (fun x => msgs (P x) c) = μ'.map fun x => msgs (P' x) c)
    (hext : ∀ c, Ps c → c.length < n → ∃ e, Ps (e ++ c) ∧ (e ++ c).length + 1 = n) :
    ∀ c, Ps c → c.length < n → μ.map (fun x => msgs (P x) c) = μ'.map fun x => msgs (P' x) c :=
  fun c hc hn => by
    obtain ⟨e, a, b⟩ := hext c hc hn
    exact prefix_law μ μ' P P' e c (h _ a b)

open Top
variable {s : Shape} {E K In T : Type} [Field E] [Field K] [Algebra (ZMod 2) E] [Algebra E K]
  [Algebra (ZMod 2) K] [IsScalarTower (ZMod 2) E K] [Finite E] [Finite K] [Finite T]
  (P : Prog s E K In) (c : Top.Coins s E K In) (ev : T → Pl s → E)

/-- the identity for c₂, from `Complete` -/
theorem top_complete_second (u : In) (h : Complete P c u) (x) : (c.z + c.z ^ 2) * c2 P c u x
    = dot (A2 c c.z (pub P c u x)) (D2 P c u x c.z) + c0 P c u x + c.z * c.v (pub P c u x) :=
  top_complete_identity P c u h x c.z

theorem top_view_blocks (hR : P.Rd) (h : Top.Pass P c ev) (u : In) :
    (unif (Mask s E K)).map (blocks P c ev u) = unif _ := blocks_unif P c ev u hR h

/-- reb sorts the pieces into the head and χ; recon adds π[j], e₂ and the opened symbols of π by the formulas eqs and opnPi -/
theorem top_view_determined (h : Top.Pass P c ev) (u) (hu : Complete P c u) (x) :
    view P c ev u x (c2 P c u x) = recon c ev (reb (blocks P c ev u x)) := by
  rw [reb_blocks, c2_eq P c u hu h.2.1.1 h.2.1.2, view_recon P c ev u h.2.1]

/-- u₀ is ANY input, valid or not, such as the table with client bits 0 -/
theorem top_view_any_input (hR : P.Rd) (h : Top.Pass P c ev) (u u₀ : In) (hu : Complete P c u) (z₀ : K)
    (hz : c.z = z₀) : (unif (Mask s E K)).map (fun x => view P c ev u₀ x (c2star P c u₀ x z₀))
      = (unif (Mask s E K)).map fun x => view P c ev u x (c2 P c u x) := by
  subst hz; rw [star_sim P c ev u₀ hR h, real_sim P c ev u hR h hu]

theorem top_view_sampler (hR : P.Rd) (h : Top.Pass P c ev) (u : In) (hu : Complete P c u) :
    (unif (Mask s E K)).map (fun x => view P c ev u x (c2 P c u x)) = sim c ev :=
  real_sim P c ev u hR h hu

/-- in `sim` the 15 equations are solvable, and D'' is uniform among the solutions -/
theorem sampler_fibre (h : Top.Pass P c ev) (a : Head s E K T) (b) (D : Pl s → K) :
    ((unif (Pl s → K)).cond (eqs c a) b).w D = if eqs c a D = b
      then (Nat.card ((s.Jn → K) × K) : ℝ) / Nat.card (Pl s → K) else 0 := by
  have e : ((unif (Pl s → K)).map (eqs c a)).w b = (Nat.card ((s.Jn → K) × K) : ℝ)⁻¹ := by
    rw [eqs_unif P c ev h, w_unif]
  have n : ((unif (Pl s → K)).map (eqs c a)).w b ≠ 0 := by
    rw [e]; exact inv_ne_zero (by exact_mod_cast Nat.card_pos.ne')
  rw [Law.cond, dif_neg n]
  simp only [e, Finsupp.smul_apply, Finsupp.filter_apply, w_unif, inv_inv, smul_eq_mul, mul_ite,
    mul_zero, div_eq_mul_inv]

/-- All real words up to d' are jointly uniform, and d' is uniform given the words before it: for every
input, for the prover (md = none) and for P*(z°) (md = some z°).  The second claim needs (T4) only. -/
theorem top_view_words (md : Option K) (hm : ∀ z, md = some z → z ≠ 0 ∧ z ≠ 1) (h4 : Top.T4 c ev)
    (u : In) :
    (P.Rd → T1a P c → Top.T2 c → (unif (Mask s E K)).map (fun x =>
      (((pub P c u x, c0 P c u x, cw P c md u x), pins P c u x), d1 P c u x)) = unif _) ∧
    UnifGiven (unif (Mask s E K))
      (fun x => ((pub P c u x, c0 P c u x, cw P c md u x), pins P c u x)) (d1 P c u) :=
  ⟨fun hR h1 h2 => words_unif P c ev u hR h1 h2 h4 hm,
    (d1_given P c ev u h4 hm).comp fun a => (a.1, pinWords c a.2)⟩

theorem early_one_law {C Msg : Type} (Y : Early P C Msg) (hR : P.Rd) (u u' : In)
    (hu : ∀ cs, Complete P (Y.co cs) u) (hu' : ∀ cs, Complete P (Y.co cs) u') (Γ : List Msg → C) (n : ℕ) :
    (unif (Mask s E K)).map (fun x => trace Y.Ps (Y.msg none u x) Γ n)
      = (unif (Mask s E K)).map fun x => trace Y.Ps (Y.msg none u' x) Γ n :=
  trace_law _ _ _ _ _ _ n fun cs hc _ =>
    early_fed P u Y hR u' (by simp [Md]) (by simp [Md]) cs hc (fun _ => hu cs) fun _ => hu' cs

/-- the hypothesis of `equal_traces` for the prover and P*(z°) on any input u₀, and equal traces against every
strategy whose coin z is z° whenever D'' is sent -/
theorem early_one_law_star {C Msg : Type} (Y : Early P C Msg) (hR : P.Rd) (u u₀ : In)
    (hu : ∀ cs, Complete P (Y.co cs) u) (z₀ : K) (h0 : z₀ ≠ 0) (h1 : z₀ ≠ 1) :
    (∀ cs, Y.Ps cs → (5 ≤ Y.stage cs → (Y.co cs).z = z₀) →
      (unif (Mask s E K)).map (fun x => msgs (Y.msg none u x) cs)
        = (unif (Mask s E K)).map fun x => msgs (Y.msg (some z₀) u₀ x) cs) ∧
    ∀ (Γ : List Msg → C) (n : ℕ),
      (∀ m, Y.Ps (chal Γ m) → 5 ≤ Y.stage (chal Γ m) → (Y.co (chal Γ m)).z = z₀) →
      (unif (Mask s E K)).map (fun x => trace Y.Ps (Y.msg none u x) Γ n)
        = (unif (Mask s E K)).map fun x => trace Y.Ps (Y.msg (some z₀) u₀ x) Γ n := by
  have a := fun cs hc hz => early_fed P u Y hR u₀ (md := none) (md' := some z₀) (by simp [Md])
    (by simp [Md, h0, h1]) cs hc (fun _ => hu cs) hz
  refine ⟨a, fun Γ n h => ?_⟩
  have e := fun Q => (trace_congr (Ps := Y.Ps)
    (Ps' := fun cs => Y.Ps cs ∧ (5 ≤ Y.stage cs → (Y.co cs).z = z₀)) Q Γ
    (fun m => ⟨fun b => ⟨b, h m b⟩, And.left⟩) n).1
  simp only [e]
  exact trace_law _ _ _ _ _ _ n fun cs hc _ => a cs hc.1 hc.2

/-- Upper levels written out (an instance of `Early`): coins before c₀ are fed, the strategy Γ gives z
and all later coins.  Real traces of two valid inputs have one law; if Γ answers the words with z° or
with 0 or 1, P*(z°) on any input has that law. -/
theorem upper_levels {M : Type} (U : Upper (s := s) (E := E) (K := K) M T) (hr : 0 < U.r) (hR : P.Rd)
    (h1 : T1a P c) (h2 : Top.T2 c) (h3 : Top.T3 c) (h4 : Top.T4 c (Empty.elim : Empty → Pl s → E))
    (u : In) (hu : Complete P c u) (Γ : List (Words s K ⊕ M) → K) (n : ℕ) :
    let law := fun md u => (unif (Mask s E K)).map fun x => trace (U.Ps c) (U.msg P c md u x) Γ n
    (∀ u', Complete P c u' → law none u = law none u') ∧
    ∀ u₀ z₀, z₀ ≠ 0 → z₀ ≠ 1 → (∀ m, Γ [m] = z₀ ∨ Γ [m] = 0 ∨ Γ [m] = 1) →
      law none u = law (some z₀) u₀ := by
  have cz : ∀ u, Complete P c u → ∀ cs, Complete P ((U.early P c hr h1 h2 h3 h4).co cs) u :=
    fun u hu cs x => by have := hu x; exact this
  have a1 := fun u' hu' => early_one_law P (U.early P c hr h1 h2 h3 h4) hR u u' (cz u hu) (cz u' hu') Γ n
  have a2 := fun u₀ z₀ a b => (early_one_law_star P (U.early P c hr h1 h2 h3 h4) hR u u₀
    (cz u hu) z₀ a b).2 Γ n
  have e1 : (U.early P c hr h1 h2 h3 h4).Ps = U.Ps c := rfl
  have e2 : (U.early P c hr h1 h2 h3 h4).msg = U.msg P c := rfl
  rw [e1, e2] at a1 a2
  refine ⟨a1, fun u₀ z₀ a b h => a2 u₀ z₀ a b fun m hp hs => ?_⟩
  have z : ∀ m : List (Words s K ⊕ M), m ≠ [] → ∃ a, zOf (chal Γ m) = Γ [a] := by
    intro m
    induction m with
    | nil => simp
    | cons a m ih =>
      rcases m with _ | ⟨b, m⟩
      · exact fun _ => ⟨a, rfl⟩
      · exact fun _ => by simpa only [chal, zOf_cons] using ih (by simp)
  have ne : chal Γ m ≠ [] := fun e => by
    have hs' : 5 ≤ (if chal Γ m = [] then 4 else 5) := hs
    rw [if_pos e] at hs'; omega
  obtain ⟨a, e⟩ := z m (by rintro rfl; exact ne rfl)
  have := hp.2.1 ne
  show zOf _ = _
  rw [e] at this ⊢
  exact (h a).elim id fun k => (k.elim this.1 this.2).elim

omit [Finite T] in
/-- The prover of `upper_levels` goes on when points repeat: it is enough that the points drawn, with any repeats, lie among points that pass. -/
theorem upper_repeats {M T' : Type} (U : Upper (s := s) (E := E) (K := K) M T) {ev : T' → Pl s → E} (h4 : Top.T4 c ev)
    (cs : List K) (l : cs.length = U.r) (z : zOf cs ≠ 0 ∧ zOf cs ≠ 1) (h : ∀ t, U.pts cs t ∈ Set.range ev) : U.Ps c cs := by
  have k : ∀ t : Set.range (U.pts cs), ∃ t', ev t' = t.1 := fun ⟨_, t, e⟩ => e ▸ h t
  choose e he using k
  refine ⟨l.le, fun _ => z, fun _ => ?_⟩
  simpa only [he] using T4_comp c ev e (fun a b y => Subtype.ext (by rw [← he, y, he])) h4
end MaskedHiding.HidingStatements
