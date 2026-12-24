import Ledger.QueryTreeHop
/-! The hop and the chain of hybrids, on keyed programs -/
namespace KeyedHops
open Hide Finset Function
open scoped BigOperators
variable {τ ν : Type} [DecidableEq τ] [DecidableEq ν] {N : Nat} {H : τ → List Nat → Nat} {pos : τ → Nat}
  {S S' : List ν} {K : ν} {ρ : ν → Nat} {a : ν → τ × List Nat → Nat} {g : Nat → Bool}
theorem KT.IsKey.name : ∀ {x : KT τ ν}, x.IsKey S K → x.name = some K
  | .atom _, e => congrArg some e | .k .., e => congrArg some e.1
/-- S' is S with the real function of K, or K :: S with outputs by name -/
structure Mode (H pos) (S S' : List ν) (K : ν) (ρ : ν → Nat)
    (a : ν → τ × List Nat → Nat) : Prop where
  nK : K ∉ S
  mode : (S' = S ∧ ∀ c x, a c x = keyed H pos (ρ K) x) ∨ (S' = K :: S ∧ ∀ c x, a c x = ρ c)
variable (m : Mode H pos S S' K ρ a)
include m
theorem Mode.under (x : KT τ ν) (h : x.name ≠ some K) : x.under S' = x.under S := by
  rcases m.mode with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
  cases n : x.name <;> simp_all [KT.under]
theorem Mode.not (x : KT τ ν) (h : x.under S) : x.name ≠ some K := fun e => by
  simp [KT.under, e, m.nK] at h
theorem Mode.key : ∀ {x : KT τ ν}, x.IsKey S K → x.ev H pos S' ρ = ρ K
  | .atom _, h => congrArg ρ h
  | .k c t key l, h => by simp [KT.ev, m.under key (m.not key h.2), h.2, h.1]
mutual
theorem Mode.ev : ∀ (x : KT τ ν) f, x.Free S K →
    (x.q H pos S K f).run a g ρ = (f (x.ev H pos S' ρ)).run a g ρ
  | .w _, _, _ => rfl
  | .atom c, f, h => rfl
  | .h t l, f, h => by simp only [KT.q, KT.ev]; exact Mode.evs l _ h
  | .k c t key l, f, h => by
    by_cases u : key.under S = true
    · simp [KT.q, KT.ev, u, m.under key (m.not key u), Qt.run]
    obtain ⟨h3, h4⟩ := h.resolve_left u
    rcases h4 with h4 | h4
    · simp only [KT.q, KT.ev, u, h4.name, if_true, if_false, Bool.false_eq_true, Mode.evs l _ h3, Qt.run, m.key h4]
      rcases m.mode with ⟨e, r⟩ | ⟨e, r⟩
      · rw [r, if_neg (e ▸ u)]
      · rw [r, if_pos (by simp [e, KT.under, h4.name])]
    · simp only [KT.q, KT.ev, u, h4.1, if_false, Bool.false_eq_true, m.under key h4.1,
        Mode.ev key _ h4.2, Mode.evs l _ h3]
theorem Mode.evs : ∀ (l : List (KT τ ν)) f, KT.Frees S K l →
    (KT.qs H pos S K l f).run a g ρ = (f (KT.evs H pos S' ρ l)).run a g ρ
  | [], _, _ => rfl
  | x :: l, f, h => by simp only [KT.qs, KT.evs, Mode.ev x _ h.1, Mode.evs l _ h.2]
end
theorem Mode.run : ∀ p : Pg τ ν, p.Free S K →
    (p.q H pos S K).run a (· = ρ K) ρ = p.run H pos S' ρ
  | .ret _, _ => rfl
  | .val x k, h => by simp only [Pg.q, Pg.run, m.ev x _ h.1, Mode.run _ (h.2 _)]
  | .neq x y k, h => by
    have ih := Mode.run k h.2
    rcases h.1 with ⟨a, b⟩ | ⟨n, a, b | ⟨n', b⟩⟩
    · simp [Pg.q, Pg.run, a.name, m.ev y _ b, Qt.run, ih, m.key a, eq_comm]
    · simp [Pg.q, Pg.run, n, b.name, m.ev x _ a, Qt.run, ih, m.key b]
    · simp only [Pg.q, Pg.run, n, n', if_false, m.ev x _ a, m.ev y _ b]
      split <;> simp [*, Qt.run]
omit m
/-- the advantage of the reduction at the turn of K, over its coins -/
def redAdv [Fintype ν] (N : Nat) (H : τ → List Nat → Nat) (pos : τ → Nat) (S : List ν) (K : ν)
    (x₀ : τ × List Nat) (p : Pg τ ν) : ℚ :=
  𝔼 ρ : ν → Fin N, adv N (keyed H pos) (p.red H pos S K (fun c => ρ c) x₀)
theorem hop [Fintype ν] (hN : 0 < N) {p : Pg τ ν} {x₀ Q} (nK : K ∉ S) (fr : p.Free S K)
    (sp : (p.q H pos S K).Sep K) (ok : (p.q H pos S K).Ok x₀ Q []) :
    game H pos N S p ≤ game H pos N (K :: S) p + Q / N + redAdv N H pos S K x₀ p := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  refine le_trans (le_of_eq ?_)
    ((Qt.hop hN (keyed H pos) x₀ _ ok).trans (add_le_add (add_le_add ?_ le_rfl) le_rfl))
  · rw [game, resample hN K, expect_comm, resample hN K fun ρ => avg N _]
    refine Eq.trans (expect_congr rfl fun ρ _ => ?_) (expect_comm _ _ _).symm
    simp only [coe_upd]
    refine Eq.trans ?_ ((Qt.sep hN (ρ := fun c => ρ c) (a := fun k _ => keyed H pos k)
      (g := fun k x => decide (x = k)) _ sp).trans (avg_fin _))
    rw [avg_fin]
    refine expect_congr rfl fun v _ => congrArg ind ?_
    rw [← Mode.run (a := fun _ => keyed H pos v) ⟨nK, .inl ⟨rfl, by simp⟩⟩ p fr]; simp
  · refine expect_le_expect fun ρ _ => ind_mono fun h => ?_
    rw [← Mode.run (ρ := fun c => ρ c) (a := fun c _ => ρ c) ⟨nK, .inr ⟨rfl, fun _ _ => rfl⟩⟩ p fr]
    exact Qt.run_mono (by simp) _ h
/-- keys that are never called or tested cost nothing -/
theorem chain' [Fintype ν] (hN : 0 < N) {p : Pg τ ν} {x₀ : ν → τ × List Nat} {Q} {ε : ℚ} (used : ν → Bool) :
    ∀ ks : List ν, (∀ K S, K :: S <:+ ks → K ∉ S ∧ p.Free S K ∧ (p.q H pos S K).Sep K ∧
      (p.q H pos S K).Ok (x₀ K) Q [] ∧ if used K then redAdv N H pos S K (x₀ K) p ≤ ε else (p.q H pos S K).NoUse) →
    game H pos N [] p ≤ game H pos N ks p + ks.countP used * (ε + Q / N)
  | [], _ => by simp
  | K :: S, h => by
    obtain ⟨a, b, s, c, d⟩ := h K S (List.suffix_refl _)
    have := chain' hN used S fun K' S' s => h K' S' (s.trans (List.suffix_cons _ _))
    split at d <;> rename_i u
    · have := hop hN a b s c
      simp only [List.countP_cons, u, if_true, Nat.cast_add, Nat.cast_one]; linarith
    · have e : game H pos N S p = game H pos N (K :: S) p := expect_congr rfl fun ρ _ => congrArg ind (by
        rw [← Mode.run (a := fun _ => keyed H pos (ρ K)) ⟨a, .inl ⟨rfl, fun _ _ => rfl⟩⟩ p b,
          ← Mode.run (a := fun c _ => ρ c) ⟨a, .inr ⟨rfl, fun _ _ => rfl⟩⟩ p b]
        exact Qt.noUse _ d)
      simpa [u, e] using this
end KeyedHops
