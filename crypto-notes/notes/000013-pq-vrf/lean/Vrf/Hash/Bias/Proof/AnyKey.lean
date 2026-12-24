import Vrf.Hash.Bias.Proof.Bridge
import Vrf.Hash.Bias.Proof.Fresh
import Vrf.Hash.Bias.Proof.Tables
/-! The bound for any key. All points under one key are merged into one point with a long answer. -/
noncomputable section
namespace Vrf.Hash.Bias
open Classical Common Quantum Quantum.Textbook Vrf.Database
variable {X Y Key In Show : Type} (S : Paths X Y Key In) (W : Key → List (In × Y) → Prop)

abbrev Long := Y × (In × (S.Dg ⊕ S.Sec) → Y)
def cls (x : X) : Option (Key × In × (S.Dg ⊕ S.Sec)) := (S.spot some x).map fun u => (u.1.1, u.1.2, u.2)
theorem cls_keyed (a t) : cls S (S.keyed (a, t)) = some (a.1, a.2, t) := by
  rw [cls, Paths.spot_keyed (l := a) (fun _ _ _ h h' => Option.some.inj (h.trans h'.symm)) rfl]; rfl
theorem names_cls : Names (cls S) := fun x x' i h h' => by
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨u', hu', e⟩ := Option.map_eq_some_iff.1 h'
  obtain ⟨_, ⟨⟩, rfl⟩ := Paths.spot_some hu
  obtain ⟨_, ⟨⟩, rfl⟩ := Paths.spot_some hu'
  simp only [Prod.mk.injEq] at e
  rw [show u' = u from Prod.ext (Prod.ext e.1 e.2.1) e.2.2]
def short (D : Entries (X ⊕ Key) (Long S)) (x : X) (y : Y) : Prop := ∃ ω, (.inl x, (y, ω)) ∈ D
def anyGame : Game (X ⊕ Key) (Long S) Empty Unit Unit Empty where
  start := .pure ()
  draw _ k := k.elim
  next _ k := k.elim
  wins _ D := S.Clash (short S D) ∨ ∃ pk y, (.inr pk, y) ∈ D ∧ S.Shown (short S D) (fun i => some (pk, i)) y.2 (W pk)
  load _ i := i.elim
  top := 1
variable {S W} [Fintype Y] [Nonempty Y] [Fintype In] [Fintype S.Dg] [Fintype S.Sec] {γ ε : ℝ}
theorem anyGame_ok (ok : S.Ok γ) (hε : 0 ≤ ε) (hW : ∀ pk, pr (unif (In → Y)) (Meets (W pk)) ≤ ε) (N : ℕ) :
    (anyGame S W).Priced N (ε + N * (1 / Fintype.card Y + γ)) 0 fun _ => 0 := by
  have hc : (0 : ℝ) ≤ 1 / Fintype.card Y + γ := add_nonneg (by positivity) ok.rare.1
  refine ⟨⟨fun s _ => ⟨?_, fun i => i.elim⟩, fun s D D' _ h => ⟨?_, fun i => i.elim⟩, fun s D x f n _ => ?_,
    fun _ _ _ i => i.elim, fun _ _ k => k.elim⟩, fun _ _ => rfl, fun _ k => k.elim, fun _ _ k => k.elim⟩
  · simp [anyGame, Paths.Clash, short]
  · have m x y (_ : S.Plain x) : short S D x y → short S D' x y := fun ⟨ω, e⟩ => ⟨ω, h e⟩
    exact Or.imp (·.mono m) fun ⟨pk, y, a, b⟩ => ⟨pk, y, h a, b.mono m⟩
  obtain ⟨n, n'⟩ := not_or.1 n
  cases x with
  | inl x =>
    have m {i} (y : Long S) a b (_ : S.Plain a) : short S (@insert _ _ (@Finset.instInsert _ i) (.inl x, y) D) a b →
        short S D a b ∨ (a = x ∧ b = y.1) :=
      fun ⟨ω, e⟩ => ((@Finset.mem_insert _ i ..).1 e).elim (fun e => .inr (by cases e; exact ⟨rfl, rfl⟩)) fun e => .inl ⟨ω, e⟩
    refine le_trans (pr_mono _ (E' := fun y : Long S => S.feeds x y.1 (.inl x) ∨ ∃ d ∈ D, y.1 = d.2.1 ∨ S.feeds x y.1 d.1) ?_) ?_
    · rintro y (w | ⟨pk, z, a, w⟩)
      · obtain ⟨x', -, ω, e⟩ := (w.mono (m y)).new n
        exact .inr ⟨_, e, .inl rfl⟩
      · have a : (.inr pk, z) ∈ D := by simpa using a
        rcases ok.feeds (w.mono (m y)) fun k => n' ⟨pk, z, a, k⟩ with ⟨_, rfl | ⟨-, _, ω, e⟩, k⟩ | ⟨l, _, ⟨⟩, k⟩
        · exact .inl k
        · exact .inr ⟨_, e, .inr k⟩
        · exact .inr ⟨_, a, .inr k⟩
    · refine (pr_fst fun y => S.feeds x y (.inl x) ∨ ∃ d ∈ D, y = d.2.1 ∨ S.feeds x y d.1).trans_le
        ((ok.meets D (·.2.1) (·.1) x).trans ?_)
      have : (D.card + 1 : ℝ) ≤ N := by exact_mod_cast f.2.1
      nlinarith
  | inr pk =>
    have m {i} (y : Long S) a b (_ : S.Plain a) : short S (@insert _ _ (@Finset.instInsert _ i) (.inr pk, y) D) a b →
        short S D a b :=
      fun ⟨ω, e⟩ => ⟨ω, by simpa using e⟩
    refine le_trans (pr_mono _ (E' := fun y : Long S => S.Shown (short S D) (fun i => some (pk, i)) y.2 (W pk)) ?_) ?_
    · rintro y (w | ⟨pk', z, a, w⟩)
      · exact absurd (w.mono (m y)) n
      · rcases (by simpa only [Finset.mem_insert] using a : _ = _ ∨ _) with a | a
        · cases a; exact w.mono (m _)
        · exact absurd ⟨_, _, a, w.mono (m _)⟩ n'
    · refine (pr_snd fun ω => S.Shown (short S D) (fun i => some (pk, i)) ω (W pk)).trans_le
        ((pr_le_of (ok.fresh (fun x y y' ⟨ω, a⟩ ⟨ω', b⟩ => ?_) n _)).trans
        ((hW pk).trans (le_add_of_nonneg_right (by positivity))))
      cases f.1 _ a _ b rfl; rfl
theorem shows_le (ok : S.Ok γ) (hε : 0 ≤ ε) {V : Show → Program X Y (List ((Key × In) × Y))} {n N : ℕ}
    (hV : ∀ σ, S.Checks n some (V σ)) (hW : ∀ pk, ¬ W pk [] ∧ pr (unif (In → Y)) (Meets (W pk)) ≤ ε)
    {A : Program X Y Show} {e} (sf : Safe (fun _ => true) A n N e) :
    shows V W A ≤ e (ε + N * (1 / Fintype.card Y + γ)) 0 := by
  choose V' same plain backs using hV
  let rd : Reading X Y (X ⊕ Key) (Long S) := fun x => .inr (merged (cls S) x, part (cls S) x)
  let E (L : List ((Key × In) × Y)) := ∃ pk w, W pk w ∧ ∀ z ∈ w, ((pk, z.1), z.2) ∈ L
  have b := bridge (Γ := anyGame S W) (h := fun x t => (·, t) <$> rd.asks Unit Empty x) (h' := fun x t => (·, t) <$> rd.direct x)
    sf (add_nonneg hε (mul_nonneg N.cast_nonneg (add_nonneg (by positivity) ok.rare.1))) le_rfl
    (anyGame_ok ok hε (fun pk => (hW pk).2) N) rfl rfl (fun x s _ => ⟨_, plain_asks x, rfl⟩) (fun _ _ h => absurd rfl h)
    (fun x t D => by simp [serve_asks]) (fun _ => rd) (fun σ _ => V' σ) (fun σ _ => plain σ) (fun L _ => E L) ?_ (by simp)
  · refine le_trans (le_of_eq_of_le ?_ (pr_le_of (p := random ((A >>= V).via (unmerge (cls S)))) (E := E) (random_le fun g => ?_))) b
    · rw [random_unmerge (names_cls S)]; rfl
    · rw [serve_still, bind_map_left]
      refine le_of_eq ?_
      show mean (fixed g ((A >>= V).via rd.direct)) _ = _
      simp only [fixed_seq, fixed_map, fixed_direct, same, mean_bind, mean_map, id]
  · rintro g σ t r D hr hD ⟨pk, w, hw, sub⟩
    have bk z (hz : z ∈ w) : S.Backs (rd.hash g) r.2 (pk, z.1) z.2 := by
      obtain ⟨a, ⟨⟩, h⟩ := backs σ _ r.1 r.2 hr _ (sub z hz); exact h
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil w fun e => (hW pk).1 (e ▸ hw)
    obtain ⟨s, -, h, -⟩ := bk z hz
    refine .inr ⟨pk, g (.inr pk), by simpa [merged, cls_keyed] using hD _ h _ rfl,
      Paths.shown_of (fun z hz => ⟨_, rfl, bk z hz⟩) (fun x hx p => ⟨(g (.inl x)).2, ?_⟩) ?_ ⟨w, hw, fun _ h => h⟩⟩
    · simpa [rd, Reading.hash, merged, part, cls, Paths.spot_plain p] using hD _ hx _ rfl
    · rintro l _ ⟨⟩ t; simp [rd, Reading.hash, merged, part, cls_keyed]
theorem anyKey (claim : PricedClaim) : AnyKey := by
  intro X Y Key In Show _ _ _ S V W n γ ε ok hV hε hW c
  have := ok.finite.1; have := ok.finite.2.1
  let := Fintype.ofFinite S.Dg; let := Fintype.ofFinite S.Sec
  have hc : 0 ≤ c := add_nonneg (by positivity) ok.rare.1
  refine ⟨fun A q h => (shows_le ok hε hV hW ((safe claim _ n).1 A q h)).trans (le_of_eq ?_),
    fun A q d k h => (shows_le ok hε hV hW ((safe claim _ n).2 A q d k h)).trans (le_of_eq ?_)⟩
  · push_cast; ring
  · rw [Real.sqrt_zero, add_zero, mul_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
end Vrf.Hash.Bias
