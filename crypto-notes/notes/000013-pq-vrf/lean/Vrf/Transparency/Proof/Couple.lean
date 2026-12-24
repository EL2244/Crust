import Vrf.Transparency.Proof.Teller
/-! # The distinguisher with a real or an ideal oracle is a game of the family -/
noncomputable section
namespace Vrf.Transparency.Labelling
open Classical Common Vrf.Nizk Vrf.Core Function
variable {G X U Y Key Pub Z P K S α β τ τ' ω : Type} {R : G → Type} {V : Z → Type} {N : ℕ}
  (L : Labelling R U Y Key Pub) {rel : S → Key × Key → Prop} {pubs : S → List Pub} {sup : X → U → Prop}
  (Γ : System rel V P K)

theorem proveOf_twin {lo : Low V S (Key × Key) P τ} {lo' : Low V S (Key × Key) P τ'} {Rl : τ → τ' → Prop}
    (hh : ∀ z t t', Rl t t' → Twin (fun r r' => r.1 = r'.1 ∧ Rl r.2 r'.2) (lo.hash z t) (lo'.hash z t'))
    (hp : ∀ σ w w' t t', Rl t t' → Twin (fun r r' => r.1 = r'.1 ∧ Rl r.2 r'.2) (lo.prove σ w t) (lo'.prove σ w' t'))
    (σ : S) {w w'} (i : Γ.σ) {t t'} (h : Rl t t') (who : Who) (e : who = .self → w = w') :
    Twin (fun r r' => r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧ Rl r.2.2 r'.2.2) (proveOf Γ lo σ w i t who) (proveOf Γ lo' σ w' i t' who) := by
  cases who
  · cases e rfl; cases w
    · exact .pure ⟨rfl, rfl, h⟩
    · exact ((Twin.serve hh _ h).mono fun _ _ e => ⟨e.1, rfl, e.2⟩).map
  · exact ((Twin.serve hh _ h).mono fun _ _ e => ⟨by rw [e.1], by rw [e.1], e.2⟩).map
  · exact ((hp σ w w' t t' h).mono fun _ _ e => ⟨e.1, rfl, e.2⟩).map

abbrev Gens (Pub : Type) (N : ℕ) := Fin N → Option (Bool × Pub)
variable (orc : Orc R X U Y Pub V ω) (two : Bool) (t : ℕ)
/-- Generation `j` is answered by the oracle. -/
def ByOracle (g : Gens Pub N) (j : Fin N) : Prop := ∃ l p, g j = some (l, p) ∧ source two t j l = .oracle
theorem tback_twin (flag : Prop) {Rh : Gens Pub N → Held X Y Key Pub N → ω → Held X Y Key Pub N → Prop}
    (keys : ∀ g s w s', Rh g s w s' → ∀ j, ¬ ByOracle two t g j → s.keys j = s'.keys j)
    (hpub : ∀ g s w s' j l, g j = none → Rh g s w s' → Twin (fun r r' => r.1 = r'.1 ∧ Rh (update g j (some (l, r.1))) r.2.1 r.2.2 r'.2)
      (L.tpub orc two t j l s w) (left (left (L.pubOf (plan two t flag) j l s'))))
    (hlabel : ∀ g s w s' j l p x, g j = some (l, p) → Rh g s w s' → Twin (fun r r' => r.1 = r'.1 ∧ Rh g r.2.1 r.2.2 r'.2)
      (L.tlabel orc two t j l x s w) (left (L.labelOf (plan two t flag) j l x s')))
    {F : Front R X U Y Key Pub V P S N α} {Post} (hF : Orderly L rel pubs sup Post F) {w : ω} (h0 : Rh (fun _ => none) Held.empty w Held.empty) :
    Twin (fun r r' => r.1 = r'.1 ∧ r.2.2.2.1 = r'.2.2.2.1 ∧ ∃ g w, Rh g r.2.1 w r'.2.1)
      (F.serve (L.tback Γ orc two t) (Held.empty, Γ.start, Γ.first, w)) (L.game Γ (plan two t flag) (sim Γ False) (Γ.first, []) F) := by
  refine (Order.Keeps.twin (Inv := fun m (u : Held X Y Key Pub N × Γ.σ × Γ.State × ω) u' => u.2.1 = u'.2.1 ∧ u.2.2.1 = u'.2.2.1 ∧
    Rh m.gens u.1 u.2.2.2 u'.1) ?_ hF ⟨rfl, rfl, h0⟩).mono fun r r' ⟨e, m, _, h⟩ => ⟨e, h.2.1, _, _, h.2.2⟩
  rintro c m ⟨s, i, o, w⟩ ⟨s', _, _, l'⟩ ok ⟨rfl, rfl, h⟩
  have hh z (t : Γ.State × ω) (t' : Γ.State × List (S × Key × Key)) (e : t.1 = t'.1 ∧ t.2 = w) :
      Twin (fun r r' => r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧ r.2.2 = w) ((simOn Γ).hash z t) ((sim Γ False).hash z t') := by
    simp only [simOn, sim, e.1]; exact .maps _ fun _ => ⟨rfl, rfl, e.2⟩
  rcases c with (((c | x) | z) | ⟨j, l⟩ | ⟨j, l, x⟩ | j | ⟨σ, j, j', l⟩) <;> simp only [tback, uni]
  · exact .maps _ fun _ => ⟨rfl, rfl, rfl, h⟩
  · exact .maps _ fun _ => ⟨rfl, rfl, rfl, h⟩
  · exact ((Twin.serve hh _ (s := (o, w)) (t := (o, l')) ⟨rfl, rfl⟩).own.mono fun r r' e => ⟨e.1, rfl, e.2.1, e.2.2 ▸ h⟩).map
  · exact ((hpub _ s w s' j l ok h).mono fun r r' e => ⟨e.1, rfl, rfl, e.2⟩).map
  · obtain ⟨p, ok⟩ := ok
    exact ((hlabel _ s w s' j l p x ok h).mono fun r r' e => ⟨e.1, rfl, rfl, e.2⟩).map
  · refine .pure ⟨?_, rfl, rfl, h⟩
    obtain ⟨p, ok⟩ := ok
    by_cases n : two ∧ j.val = t
    · simp [keyOf, plan, n]
    · suffices s.keys j = s'.keys j by simp [keyOf, plan, this]
      refine keys _ _ _ _ h j ?_
      rintro ⟨l, q, e, o⟩; cases ok.symm.trans e
      cases two <;> simp_all [source]
  · refine ((proveOf_twin Γ hh (fun σ _ _ t t' e => ?_) σ i (t := (o, w)) (t' := (o, l')) ⟨rfl, rfl⟩ _ fun e => ?_).own.mono
      fun r r' e => ⟨e.1, e.2.1, e.2.2.1, e.2.2.2 ▸ h⟩).map
    · simp only [simOn, sim, e.1, false_imp_iff, if_true]; exact .maps _ fun _ => ⟨rfl, rfl, e.2⟩
    · obtain ⟨l₀, p, p', g, g', ea, -⟩ := ok
      simp only [plan] at e
      split_ifs at e with h₁ h₂
      have : l = false := by simpa using fun e => h₂ (.inl e)
      subst this
      cases ea rfl _ _ _ g
      have n {i q} (g : m.gens i = some (false, q)) (n : two → i.val ≠ t) : ¬ ByOracle two t m.gens i := by
        rintro ⟨l, q, e, o⟩; cases g.symm.trans e
        cases two <;> simp_all [source]
      rw [Held.wit, Held.wit, keys _ _ _ _ h j (n g fun a b => h₂ (.inr ⟨a, .inl b⟩)), keys _ _ _ _ h j' (n g' fun a b => h₂ (.inr ⟨a, .inr b⟩))]

variable {two t}
theorem byOracle_update {g : Gens Pub N} {j i : Fin N} {l p} (h : g j = none) : ByOracle two t (update g j (some (l, p))) i ↔
    i = j ∧ source two t j l = .oracle ∨ i ≠ j ∧ ByOracle two t g i := by
  by_cases e : i = j
  · subst e; simp [ByOracle]
  · simp [ByOracle, e]
theorem ByOracle.eq {g : Gens Pub N} {j : Fin N} (h : ByOracle two t g j) : j.val = t := h.elim fun _ h => h.elim fun _ h => oracle_eq h.2
theorem byOracle_iff {g : Gens Pub N} {j : Fin N} {l p} (h : g j = some (l, p)) : ByOracle two t g j ↔ source two t j l = .oracle := by
  simp [ByOracle, h]
theorem no_oracle {g : Gens Pub N} {j : Fin N} {l} (h : g j = none) (o : source two t j l = .oracle) (i) : ¬ ByOracle two t g i :=
  fun b => by
    cases Fin.ext (b.eq.trans (oracle_eq o).symm)
    obtain ⟨_, _, e, -⟩ := b; cases h.symm.trans e
theorem ByOracle.unique {g : Gens Pub N} {i j : Fin N} {l} (b : ByOracle two t g i) (o : source two t j l = .oracle) : i = j :=
  Fin.ext (b.eq.trans (oracle_eq o).symm)

variable (two t)
structure RealRel (g : Gens Pub N) (s : Held X Y Key Pub N) (w : Option (Key × Pub)) (s' : Held X Y Key Pub N) : Prop where
  (marked : s.marked = s'.marked) (fakes : s.fakes = s'.fakes) (tables : s.tables = s'.tables)
  keys : ∀ j, ¬ ByOracle two t g j → s.keys j = s'.keys j
  here : ∀ j, ByOracle two t g j → ∃ k, w = some k ∧ s'.keys j = some k
  idle : (∀ j, ¬ ByOracle two t g j) → w = none
  new : ∀ j, g j = none → s'.keys j = none
theorem teller_real (read : K → Key × Key) (test : Bool) {F : Front R X U Y Key Pub V P S N Prop} {Post} (hF : Orderly L rel pubs sup Post F)
    (E : Env _ (Hashes R X U V)) : E.Pr (Prod.fst <$> (L.teller Γ read pubs two test t F).serve (L.realGen t) none) =
      E.Pr ((fun r => if test then L.test Γ read pubs r.2 else r.1) <$> L.game Γ (plan two t False) (sim Γ False) (Γ.first, []) F) := by
  rw [teller_serve _ _ _ _ _ fun _ _ => rfl]
  refine ((L.tback_twin Γ _ two t False (Rh := RealRel two t) (fun _ _ _ _ h => h.keys) ?_ ?_ hF
    ⟨rfl, rfl, rfl, fun _ _ => rfl, nofun, fun _ => rfl, fun _ _ => rfl⟩).mono ?_).pr_eq E
  · intro g s w s' j l n h
    rw [tpub]; split <;> rename_i o
    · obtain rfl := oracle_eq o
      simp only [realGen, pubOf, plan_oracle _ o, h.idle (no_oracle n o), h.new j n, Functor.map_map, left_map, if_false]
      refine .maps _ fun k => ⟨rfl, by simp [Held.note_marked, h.marked], by simp [h.fakes], by simp [h.tables], ?_, ?_, ?_, ?_⟩ <;>
        simp only [byOracle_update n, o]
      · intro i hi; simp only [and_true, not_or] at hi; simp [hi.1, h.keys i (no_oracle n o i)]
      · rintro i (⟨rfl, -⟩ | ⟨-, b⟩); exacts [⟨k, rfl, by simp⟩, absurd b (no_oracle n o i)]
      · intro hi; exact absurd (.inl ⟨rfl, trivial⟩) (hi j)
      · intro i hi; simp [(gens_none hi).1, h.new i (gens_none hi).2]
    · have nj : ¬ ByOracle two t g j := by simp [ByOracle, n]
      have u i p : ByOracle two t (update g j (some (l, p))) i ↔ ByOracle two t g i := by
        rw [byOracle_update n]; exact ⟨fun h => h.elim (fun h => absurd h.2 o) (·.2), fun h => .inr ⟨fun e => nj (e ▸ h), h⟩⟩
      simp only [pubOf, h.fakes, h.keys j nj]
      split <;> simp only [left_map, Functor.map_map] <;>
        refine .maps _ fun k => ⟨rfl, by simp [Held.note_marked, h.marked], by simp [h.fakes], by simp [h.tables], ?_, ?_, ?_, ?_⟩ <;>
        simp only [u, Held.note_keys]
      exacts [h.keys, h.here, h.idle, fun i hi => h.new i (gens_none hi).2,
        fun i hi => by by_cases e : i = j <;> simp [e, h.keys i hi],
        fun i hi => by rw [update_of_ne fun e : i = j => nj (e ▸ hi)]; exact h.here i hi, h.idle,
        fun i hi => by simp [(gens_none hi).1, h.new i (gens_none hi).2]]
  · intro g s w s' j l p x n h
    rw [tlabel]; split <;> rename_i o
    · obtain ⟨k, rfl, hk⟩ := h.here j ((byOracle_iff n).2 o)
      simp only [realGen, labelOf, plan_oracle _ o, hk, if_false]
      simp only [key_some, left_pure, pure_bind, bind_pure_comp, Functor.map_map, left_map, left_call]
      exact .maps _ fun _ => ⟨rfl, h⟩
    · simp only [labelOf, h.fakes, h.tables, h.keys j (mt (byOracle_iff n).1 o)]
      split <;> simp only [left_map, left_bind, _root_.map_bind, Functor.map_map] <;> refine .binds _ fun _ => .maps _ fun _ => ⟨rfl, ?_⟩
      · exact ⟨h.marked, rfl, rfl, h.keys, h.here, h.idle, h.new⟩
      · exact h
  · rintro r r' ⟨e, e', g, w, h⟩
    simp only [Labelling.test, e, e', h.marked]

structure IdealRel (g : Gens Pub N) (s : Held X Y Key Pub N) (w : Option Pub × List (X × Y)) (s' : Held X Y Key Pub N) : Prop where
  (marked : s.marked = s'.marked) (keys : s.keys = s'.keys)
  rest : ∀ j, ¬ ByOracle two t g j → s.fakes j = s'.fakes j ∧ s.tables j = s'.tables j
  here : ∀ j, ByOracle two t g j → ∃ p, w = (some p, s'.tables j) ∧ s'.fakes j = some p
  idle : (∀ j, ¬ ByOracle two t g j) → w = (none, [])
  new : ∀ j, g j = none → s'.fakes j = none ∧ s'.tables j = []
theorem teller_ideal (read : K → Key × Key) (test : Bool) {F : Front R X U Y Key Pub V P S N Prop} {Post} (hF : Orderly L rel pubs sup Post F)
    (E : Env _ (Hashes R X U V)) : E.Pr (Prod.fst <$> (L.teller Γ read pubs two test t F).serve (L.idealGen t) (none, [])) =
      E.Pr ((fun r => if test then L.test Γ read pubs r.2 else r.1) <$> L.game Γ (plan two t True) (sim Γ False) (Γ.first, []) F) := by
  rw [teller_serve _ _ _ _ _ fun _ _ => rfl]
  refine ((L.tback_twin Γ _ two t True (Rh := IdealRel two t) (fun _ _ _ _ h j _ => congrFun h.keys j) ?_ ?_ hF
    ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, nofun, fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩).mono ?_).pr_eq E
  · intro g s w s' j l n h
    rw [tpub]; split <;> rename_i o
    · obtain rfl := oracle_eq o
      simp only [idealGen, pubOf, plan_oracle _ o, plan_mark _ _ True, h.idle (no_oracle n o), (h.new j n).1, Functor.map_map,
        left_map, if_true]
      refine .maps _ fun k => ⟨rfl, by simp [Held.note_marked, h.marked], by simp [h.keys], ?_, ?_, ?_, ?_⟩ <;>
        simp only [byOracle_update n, o]
      · intro i hi; simp only [and_true, not_or] at hi; simp [hi.1, h.rest i (no_oracle n o i)]
      · rintro i (⟨rfl, -⟩ | ⟨-, b⟩); exacts [⟨k, by simp [(h.new i n).2], by simp⟩, absurd b (no_oracle n o i)]
      · intro hi; exact absurd (.inl ⟨rfl, trivial⟩) (hi j)
      · intro i hi; simp [(gens_none hi).1, h.new i (gens_none hi).2]
    · have nj : ¬ ByOracle two t g j := by simp [ByOracle, n]
      have u i p : ByOracle two t (update g j (some (l, p))) i ↔ ByOracle two t g i := by
        rw [byOracle_update n]; exact ⟨fun h => h.elim (fun h => absurd h.2 o) (·.2), fun h => .inr ⟨fun e => nj (e ▸ h), h⟩⟩
      simp only [pubOf, h.keys, (h.rest j nj).1, plan_other True o, plan_mark _ _ True]
      split <;> simp only [left_map, Functor.map_map] <;>
        refine .maps _ fun k => ⟨rfl, by simp [Held.note_marked, h.marked], by simp [h.keys], ?_, ?_, ?_, ?_⟩ <;>
        simp only [u, Held.note_fakes, Held.note_tables]
      exacts [fun i hi => by by_cases e : i = j <;> simp [e, h.rest i hi, h.rest j nj],
        fun i hi => by rw [update_of_ne fun e : i = j => nj (e ▸ hi)]; exact h.here i hi, h.idle,
        fun i hi => by simp [(gens_none hi).1, h.new i (gens_none hi).2],
        h.rest, h.here, h.idle, fun i hi => h.new i (gens_none hi).2]
  · intro g s w s' j l p x n h
    have ne i (hi : g i = none) : i ≠ j := by rintro rfl; cases n.symm.trans hi
    rw [tlabel]; split <;> rename_i o
    · obtain ⟨k, rfl, hk⟩ := h.here j ((byOracle_iff n).2 o)
      simp only [idealGen, labelOf, plan_oracle _ o, hk, if_true]
      simp only [keyless_some, left_pure, pure_bind, Functor.map_map, left_map, left_draw]
      refine .maps _ fun _ => ⟨rfl, h.marked, h.keys, fun i hi => ?_, fun i hi => ?_, fun hi => absurd ((byOracle_iff n).2 o) (hi j),
        fun i hi => by simpa [ne i hi] using h.new i hi⟩
      · simpa [show i ≠ j from fun e => hi (e ▸ (byOracle_iff n).2 o)] using h.rest i hi
      · cases hi.unique o; exact ⟨k, by simp, hk⟩
    · have nj := mt (byOracle_iff n).1 o
      simp only [labelOf, h.keys, h.rest j nj, plan_other True o]
      split <;> simp only [left_map, left_bind, _root_.map_bind, Functor.map_map] <;> refine .binds _ fun _ => .maps _ fun _ => ⟨rfl, ?_⟩
      · refine ⟨h.marked, rfl, fun i hi => ?_, fun i hi => ?_, h.idle, fun i hi => by simpa [ne i hi] using h.new i hi⟩
        · by_cases e : i = j <;> simp [e, h.rest i hi, h.rest j nj]
        · simpa [show i ≠ j from fun e => nj (e ▸ hi)] using h.here i hi
      · exact h
  · rintro r r' ⟨e, e', g, w, h⟩
    simp only [Labelling.test, e, e', h.marked]
end Vrf.Transparency.Labelling
