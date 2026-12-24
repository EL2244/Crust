import EvaluationWithoutOT.OneOracle.Fixing.Source

/-!
# Where the keys are few, an attacker knows them all

A protocol may use the oracle with a tiny security parameter, at which tags and keys can be guessed. Like the paper's
algorithm Init, we begin by looking up all the keys there. At the other security parameters the findings that follow are
too few to make a public key predictable.
-/

noncomputable section
namespace EvaluationWithoutOT
open Classical

variable {Addr Req Ans : Type} (S : ℕ → Service Addr Req Ans)

/-- The key has a security parameter of at most `Y`, at which there are fewer than `Y` keys. -/
structure Key.Short (Y : ℕ) (k : Key) : Prop where
  le : k.κ ≤ Y
  valid : k.Valid S
  few : (S k.κ).keys < Y

def shortKeys (Y : ℕ) : Finset Key :=
  ((Finset.range (Y + 1) ×ˢ (Finset.univ : Finset Role) ×ˢ Finset.range Y).image
    fun (κ, j, a) => Key.mk κ j a).filter (Key.Short S Y)

/-- The findings that give the public keys of all the short keys. -/
def initialFindings (Y : ℕ) (O : Tables Addr) : Finset (Finding Addr) := (shortKeys S Y).image (findingFor S O)

variable {S} {s Y : ℕ} {O : Tables Addr} {k : Key}

theorem mem_shortKeys : k ∈ shortKeys S Y ↔ k.Short S Y := by
  rw [shortKeys, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun short => Finset.mem_image.2 ⟨(k.κ, k.role, k.val), by simp [short.le, lt_trans short.valid short.few], rfl⟩

theorem card_initialFindings : (initialFindings S Y O).card ≤ (Y + 1) * (2 * Y) :=
  Finset.card_image_le.trans ((Finset.card_filter_le ..).trans (Finset.card_image_le.trans (by simp)))

theorem small_initialFindings (hO : O ∈ (tablesLaw S s).support) (le : Y ≤ s) :
    ∀ f ∈ initialFindings S Y O, f.Small S s :=
  Finset.forall_mem_image.2 fun _ hk => small_findingFor hO ((mem_shortKeys.1 hk).le.trans le)

/-- The short keys can be revealed without making `E` less likely. -/
theorem exists_raises_initialFindings (le : Y ≤ s) {E : Tables Addr → Prop} {c : ℝ} (hc : 0 ≤ c)
    (normal : ∀ O, E O → (findings S s).Normal O) (likely : c < (tablesLaw S s).pr E) :
    ∃ O ∈ (tablesLaw S s).support, E O ∧ (findings S s).Raises E c (initialFindings S Y O) := by
  have start : (findings S s).Raises E c ∅ := by
    have all : (findings S s).All ∅ = fun _ => True := funext fun _ => by simp [Evidence.All]
    simpa only [Evidence.Raises, all, Law.pr_true, mul_one, true_and] using show c < (findings S s).μ.pr E from likely
  have certifies : (findings S s).Certifies (initialFindings S Y) fun _ => (1 : ℝ) := fun O _ normal =>
    have free {k} (hk : k ∈ shortKeys S Y) : CollisionFree S O k.κ := normal _ ((mem_shortKeys.1 hk).le.trans le)
    ⟨Finset.forall_mem_image.2 fun k hk => holds_findingAt (H := ⟨k.κ, _⟩) (free hk) none,
      fun O' _ all => ⟨Finset.image_congr fun k hk =>
        (findingFor_eq (free hk) (mem_shortKeys.1 hk).valid (all _ (Finset.mem_image_of_mem _ hk))).1, rfl⟩⟩
  obtain ⟨O, hO, e, raises⟩ := start.refine certifies normal hc
  exact ⟨O, hO, e, by rwa [Finset.empty_union] at raises⟩

/-- After the short keys and at most `Y` more findings, the other public keys are still unpredictable. -/
theorem isSpreadSource_given {h : Finset (Finding Addr)} (le : Y ≤ s) (normal : (findings S s).Normal O)
    (few : h.card ≤ Y) (pos : 0 < (tablesLaw S s).pr ((findings S s).All (initialFindings S Y O ∪ h))) :
    IsSpreadSource S Y ((findings S s).given (initialFindings S Y O ∪ h))
      (revealedKeys S (initialFindings S Y O ∪ h)) := by
  refine ⟨(isSource_given pos).mono le, fun k small valid new => ?_⟩
  have many : Y ≤ (S k.κ).keys := not_lt.1 fun lt => new <| mem_revealedKeys.2
    ⟨⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (mem_shortKeys.2 ⟨small, valid, lt⟩)), rfl,
      findingFor_keys (normal _ (small.trans le)) valid⟩, valid⟩
  have elsewhere : ∀ f ∈ initialFindings S Y O, (S f.header.κ).keys < Y :=
    Finset.forall_mem_image.2 fun _ hk => (mem_shortKeys.1 hk).few
  exact ⟨many, given_spread pos (small.trans le) valid new (h' := h)
    (fun f hf e => (Finset.mem_union.1 hf).resolve_left fun old => not_lt.2 many (e ▸ elsewhere f old))
    (few.trans many)⟩

end EvaluationWithoutOT
