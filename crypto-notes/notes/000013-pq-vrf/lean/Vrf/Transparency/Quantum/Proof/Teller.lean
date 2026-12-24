import Vrf.Transparency.Quantum.Proof.Games
/-! # The distinguisher with a real or an ideal oracle is a game of the family (after `Proof/Couple.lean`) -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core Function Labelling
variable {G X U Y Key Pub Z P K S α β τ ω : Type} {R : G → Type} {V : Z → Type} {N : ℕ}
  (L : Labelling R U Y Key Pub) {rel : S → Key × Key → Prop} {pubs : S → List Pub} {sup : X → U → Prop} (T : Tester S (Key × Key) P V)
/-- The world after the first round: late generations are ideal, all proofs are simulated, and no generation is under test. -/
def late (F : Front R X U Y Key Pub V P S N α) : World (Pubs R X U) V α :=
  Prod.fst <$> (teller L T false N F).serve (idealGen L N) (none, [])
theorem ask_oracle {two t} {j : Fin N} {l} (flag : Prop) (o : source two t j l = .oracle) : (asking two t flag).ideal j l = flag :=
  plan_oracle flag o
theorem ask_other {two t} {j : Fin N} {l} (flag : Prop) (o : ¬ source two t j l = .oracle) :
    (asking two t flag).ideal j l = (asking two t False).ideal j l := plan_other flag o
theorem ask_mark (two t flag) (j : Fin N) (l) : (asking two t flag).mark j l = False := rfl
theorem note_false (s : Held X Y Key Pub N) (p) : s.note False p = s := if_neg id
abbrev Gen (R : G → Type) (X U Y Key Pub : Type) (V : Z → Type) (ω : Type) := (c : Tell ((G ⊕ X) ⊕ Z) X ⊕ Key) → ω →
  World (Pubs R X U) V (Two (Tell.Reply (Hashes R X U V) Y Pub) (fun _ => Bool) c × ω)
variable (orc : Gen R X U Y Key Pub V ω) (two : Bool) (t : ℕ)
def tpub (j : Fin N) (late : Bool) (s : Held X Y Key Pub N) (w : ω) : World (Pubs R X U) V (Pub × Held X Y Key Pub N × ω) :=
  if source two t j late = .oracle then (fun r => (r.1, s, r.2)) <$> orc (.inl .pub) w
  else (fun r => (r.1, r.2, w)) <$> left (left (L.pubOf (asking two t False) j late s))
def tlabel (j : Fin N) (late : Bool) (x : X) (s : Held X Y Key Pub N) (w : ω) : World (Pubs R X U) V (Y × Held X Y Key Pub N × ω) :=
  if source two t j late = .oracle then (fun r => (r.1, s, r.2)) <$> orc (.inl (.label x)) w
  else (fun r => (r.1, r.2, w)) <$> left (L.labelOf (asking two t False) j late x s)
/-- The distinguisher holds nothing of the generation under test, and a key or an ideal public key of each other one. -/
def Mine (g : Gens Pub N) (s : Held X Y Key Pub N) : Prop := ∀ j, (g j = none ∨ ByOracle two t g j → s.keys j = none ∧ s.fakes j = none) ∧
  (g j ≠ none → ¬ ByOracle two t g j → s.keys j ≠ none ∨ s.fakes j ≠ none)
/-- The notes on requests agree. -/
def Noted (g : Gens Pub N) (s' : Held X Y Key Pub N) : List (S × Fin N × Fin N) → List (S × Option (Key × Key)) → Prop :=
  List.Forall₂ fun a b => a.1 = b.1 ∧ g a.2.1 ≠ none ∧ g a.2.2 ≠ none ∧ b.2 = s'.wit a.2.1 a.2.2
theorem Noted.find {g : Gens Pub N} {s' : Held X Y Key Pub N} {l : List (S × Fin N × Fin N)} {l'} (h : Noted g s' l l') (σ : S) :
    (l.find? (·.1 = σ) = none ∧ l'.find? (·.1 = σ) = none) ∨ ∃ j j', l.find? (·.1 = σ) = some (σ, j, j') ∧
      l'.find? (·.1 = σ) = some (σ, s'.wit j j') ∧ g j ≠ none ∧ g j' ≠ none := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons a b _ _ e _ ih =>
    obtain ⟨σ', j, j'⟩ := a; obtain ⟨_, _⟩ := b; obtain ⟨rfl, n, n', rfl⟩ := e
    by_cases c : σ' = σ
    · subst c; exact .inr ⟨j, j', by simp, by simp, n, n'⟩
    · simpa [c] using ih
theorem wit_iff (s : Held X Y Key Pub N) (j j' k k') : decide (s.wit j j' = some (k, k')) =
    ((s.keys j).any (·.1 = k) && (s.keys j').any (·.1 = k')) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Held.wit]; cases s.keys j <;> cases s.keys j' <;> simp
variable (hpass : ∀ c w, orc (.inl (.pass c)) w = (·, w) <$> call c)
include hpass
theorem keys_orc (p : Prog G R α) (w) : (p.via fun g => call (R := Two (Tell.Reply (Hashes R X U V) Y Pub) fun _ : Key => Bool)
    (Sum.inl (Tell.pass (Sum.inl (Sum.inl g))))).serve orc w = (·, w) <$> left (left p) := by
  rw [serve_via, left, left, via_via, ← serve_still]; simp [hpass]
theorem own_orc (p : Prog Z V α) (w) : (p.via fun z => call (R := Two (Tell.Reply (Hashes R X U V) Y Pub) fun _ : Key => Bool)
    (Sum.inl (Tell.pass (Sum.inr z)))).serve orc w = (·, w) <$> own p := by
  rw [serve_via, own, ← serve_still]; simp [hpass]
theorem back_pub (j : Fin N) (l s u w) : (back L T two t (.pub j l) (s, u)).serve orc w =
    (fun r => ((r.1, r.2.1, u), r.2.2)) <$> tpub L orc two t j l s w := by
  simp only [back, tpub, pubOf]
  cases e : source two t j l <;> simp [keys_orc orc hpass, asking, plan, e, note_false]
theorem back_label (j : Fin N) (l x s u w) : (back L T two t (.label j l x) (s, u)).serve orc w =
    (fun r => ((r.1, r.2.1, u), r.2.2)) <$> tlabel L orc two t j l x s w := by
  simp only [back, tlabel, labelOf]
  cases e : source two t j l <;> simp [keys_orc orc hpass, asking, plan, e, hpass]
theorem teller_twin (flag : Prop) {Rh : Gens Pub N → Held X Y Key Pub N → ω → Held X Y Key Pub N → Prop}
    (keys : ∀ g s w s', Rh g s w s' → ∀ j, ¬ ByOracle two t g j → s.keys j = s'.keys j)
    (htest : ∀ g s w s' j k, Mine two t g s → ByOracle two t g j → Rh g s w s' → orc (.inr k) w = pure ((s'.keys j).any (·.1 = k), w))
    (hpub : ∀ g s w s' j l, g j = none → Rh g s w s' → Twin (fun r r' => r.1 = r'.1 ∧ Rh (update g j (some (l, r.1))) r.2.1 r.2.2 r'.2)
      (tpub L orc two t j l s w) (left (left (L.pubOf (asking two t flag) j l s'))))
    (hlabel : ∀ g s w s' j l p x, g j = some (l, p) → Rh g s w s' → Twin (fun r r' => r.1 = r'.1 ∧ Rh g r.2.1 r.2.2 r'.2)
      (tlabel L orc two t j l x s w) (left (L.labelOf (asking two t flag) j l x s')))
    {F : Front R X U Y Key Pub V P S N α} {Po} (hF : Orderly L rel pubs sup Po F) {w : ω} (h0 : Rh (fun _ => none) Held.empty w Held.empty) :
    Twin Eq (Prod.fst <$> (teller L T two t F).serve orc w) (Prod.fst <$> play L rel two t flag (tested T) (T.start, []) F) := by
  rw [teller, serve_map, serve_serve_pair, Functor.map_map, Functor.map_map]
  refine ((Order.Keeps.twin (Inv := fun (m : Rec X U Y Pub N) (u : (Held X Y Key Pub N × T.σ × List (S × Fin N × Fin N)) × ω)
    (u' : Held X Y Key Pub N × Unit × T.σ × List (S × Option (Key × Key))) => u.1.2.1 = u'.2.2.1 ∧
    Rh m.gens u.1.1 u.2 u'.1 ∧ Mine two t m.gens u.1.1 ∧ Noted m.gens u'.1 u.1.2.2 u'.2.2.2 ∧ L.Kept (asking two t flag) m u'.1) ?_ hF
    (s := ((Held.empty, T.start, []), w)) (t := (Held.empty, (), T.start, [])) ⟨rfl, h0, fun _ => ⟨fun _ => ⟨rfl, rfl⟩, fun n => (n rfl).elim⟩, List.Forall₂.nil, L.kept_empty _⟩).mono fun _ _ e => e.1).map
  rintro c m ⟨⟨s, i, l₁⟩, w⟩ ⟨s', ⟨⟩, _, l₂⟩ ok ⟨rfl, h, mine, noted, kept⟩
  dsimp only at h mine noted kept ⊢
  have key {j} (n : m.gens j ≠ none) (k) : (isKey t s j k).serve orc w = pure ((s'.keys j).any (·.1 = k), w) := by
    unfold isKey
    by_cases o : ByOracle two t m.gens j
    · obtain ⟨e, e'⟩ := (mine j).1 (.inr o)
      simp only [e, e', o.eq, and_self, if_true, serve_call]; exact htest _ _ _ _ j k mine o h
    · rw [← keys _ _ _ _ h j o]
      cases e : s.keys j
      · simp [((mine j).2 n o).resolve_left (fun n => n e)]
      · simp
  have more := L.uni_kept (idle rel V P) (asking two t flag) (tested T) c m (s', (), i, l₂) ok kept
  refine (Twin.leaves (Rel := fun r r' => r.1 = r'.1 ∧ r.2.1.2.1 = r'.2.2.2.1 ∧ Rh (Rec.next c m r.1).gens r.2.1.1 r.2.2 r'.2.1 ∧
    Mine two t (Rec.next c m r.1).gens r.2.1.1 ∧ (r.2.1.2.2 = l₁ ∧ r'.2.2.2.2 = l₂ ∨
      Noted (Rec.next c m r.1).gens r'.2.1 r.2.1.2.2 r'.2.2.2.2)) ?_ (Hop.leaves_true _) more).mono ?_
  swap
  · rintro r r' ⟨⟨e, e₁, e₂, e₃, e₄⟩, -, k⟩
    refine ⟨e, e₁, e₂, e₃, e₄.elim (fun e₄ => ?_) id, e ▸ k.1⟩
    rw [e₄.1, e₄.2, e]
    refine noted.imp fun a b n => ⟨n.1, (k.2.1 _ n.2.1).2 ▸ n.2.1, (k.2.1 _ n.2.2.1).2 ▸ n.2.2.1, ?_⟩
    rw [n.2.2.2, Held.wit, Held.wit, (k.2.1 _ n.2.1).1, (k.2.1 _ n.2.2.1).1]
  rcases c with (((c | x) | z) | ⟨j, l⟩ | ⟨j, l, x⟩ | j | ⟨σ, j, j', l⟩)
  · simp only [back, uni, serve_map, serve_call, hpass, Functor.map_map]; exact .maps _ fun _ => ⟨rfl, rfl, h, mine, .inl ⟨rfl, rfl⟩⟩
  · simp only [back, uni, serve_map, serve_call, hpass, Functor.map_map]; exact .maps _ fun _ => ⟨rfl, rfl, h, mine, .inl ⟨rfl, rfl⟩⟩
  · have e : ∀ x : Option (S × Key × Key), ((x.bind fun x => (l₁.find? (·.1 = x.1)).map (x.2, ·.2)).elim (pure false) fun x =>
        if x.2.1 = x.2.2 then (x.1.1 = x.1.2 && ·) <$> isKey t s x.2.1 x.1.1
        else do pure ((← isKey t s x.2.1 x.1.1) && (← isKey t s x.2.2 x.1.2))).serve orc w =
        pure (x.any fun x => (l₂.find? (·.1 = x.1)).any (·.2 = some x.2), w) := by
      rintro (_ | ⟨σ, k, k'⟩); rfl
      rcases noted.find σ with ⟨e, e'⟩ | ⟨j, j', e, e', n, n'⟩ <;> simp only [Option.bind_some, e, e', Option.any_some]
      · rfl
      simp only [Option.map_some, Option.elim_some]
      split <;> rename_i c
      · subst c; simp only [serve_map, key n, wit_iff, map_pure]
        cases s'.keys j <;> simp
        rename_i v; by_cases c : v.1 = k <;> simp [c]
      · simp [serve_seq, key n, key n', wit_iff]
    show Twin _ _ (step L rel two t flag _ _ _)
    simp only [back, serve_seq, e, pure_bind, serve_map, own_orc orc hpass, step_hash, tested, own_map, Functor.map_map]
    exact .maps _ fun _ => ⟨rfl, rfl, h, mine, .inl ⟨rfl, rfl⟩⟩
  · simp only [back_pub L T orc two t hpass, uni, Functor.map_map]
    have : Leaves (fun r => Mine two t (update m.gens j (some (l, r.1))) r.2.1) (tpub L orc two t j l s w) := by
      have other (p) (s₁ : Held X Y Key Pub N) (e : ∀ i ≠ j, s₁.keys i = s.keys i ∧ s₁.fakes i = s.fakes i)
          (a : if source two t j l = .oracle then s₁.keys j = none ∧ s₁.fakes j = none else s₁.keys j ≠ none ∨ s₁.fakes j ≠ none) :
          Mine two t (update m.gens j (some (l, p))) s₁ := fun i => by
        rw [byOracle_update ok]
        by_cases c : i = j
        · subst c; split at a <;> simp_all
        · simpa [c, e i c] using mine i
      rw [tpub]; split <;> rename_i o
      · exact Hop.leaves_map _ fun _ => other _ _ (fun _ _ => ⟨rfl, rfl⟩) (by simpa [o] using (mine j).1 (.inl ok))
      · rw [pubOf]; split <;> simp only [left_map, Functor.map_map] <;>
          exact Hop.leaves_map _ fun _ => other _ _ (fun i n => by simp [n]) (by simp [o])
    exact (((hpub _ s w s' j l ok h).leaves this (Hop.leaves_true _)).mono fun r r' e => ⟨e.1.1, rfl, e.1.2, e.2.1, .inl ⟨rfl, rfl⟩⟩).map
  · obtain ⟨p, ok⟩ := ok
    simp only [back_label L T orc two t hpass, uni, Functor.map_map]
    have : Leaves (fun r => Mine two t m.gens r.2.1) (tlabel L orc two t j l x s w) := by
      rw [tlabel]; split
      · exact Hop.leaves_map _ fun _ => mine
      · exact leaves_map_iff.2 (leaves_left (leaves_mono (L.labelOf_leaves _ j l x s) fun r e => by rw [Mine, e.1, e.2.1]; exact mine))
    exact (((hlabel _ s w s' j l p x ok h).leaves this (Hop.leaves_true _)).mono fun r r' e => ⟨e.1.1, rfl, e.1.2, e.2.1, .inl ⟨rfl, rfl⟩⟩).map
  · refine .pure ⟨?_, rfl, h, mine, .inl ⟨rfl, rfl⟩⟩
    obtain ⟨p, ok⟩ := ok
    by_cases n : two ∧ j.val = t
    · simp [keyOf, plan, asking, n]
    · suffices s.keys j = s'.keys j by simp [keyOf, plan, asking, this]
      refine keys _ _ _ _ h j ?_
      rintro ⟨l, q, e, o⟩; cases ok.symm.trans e
      cases two <;> simp_all [source]
  · obtain ⟨l₀, p, p', g, g', -⟩ := ok
    show Twin _ _ (step L rel two t flag _ _ _)
    simp only [back, serve_map, own_orc orc hpass, step_prove, tested, own_map, Functor.map_map]
    exact .maps _ fun _ => ⟨rfl, rfl, h, mine, .inr (List.rel_append noted (.cons ⟨rfl, by simp [Rec.next, g], by simp [Rec.next, g'], rfl⟩ .nil))⟩
omit hpass
theorem teller_real {F : Front R X U Y Key Pub V P S N α} {Po} (hF : Orderly L rel pubs sup Po F) :
    Twin Eq (Prod.fst <$> (teller L T two t F).serve (realGen L t) none) (Prod.fst <$> play L rel two t False (tested T) (T.start, []) F) := by
  refine teller_twin L T _ two t (fun _ _ => rfl) False (Rh := RealRel two t) (fun _ _ _ _ h => h.keys) ?_ ?_ ?_ hF
    ⟨rfl, rfl, rfl, fun _ _ => rfl, nofun, fun _ => rfl, fun _ _ => rfl⟩
  · intro g s w s' j k _ o h
    obtain ⟨k, rfl, e⟩ := h.here j o
    rw [e]; rfl
  · intro g s w s' j l n h
    rw [tpub]; split <;> rename_i o
    · obtain rfl := oracle_eq o
      simp only [realGen, pubOf, ask_oracle _ o, h.idle (no_oracle n o), h.new j n, Functor.map_map, left_map, if_false]
      refine .maps _ fun k => ⟨rfl, by simp [ask_mark, Held.note_marked, h.marked], by simp [h.fakes], by simp [h.tables], ?_, ?_, ?_, ?_⟩ <;>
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
        refine .maps _ fun k => ⟨rfl, by simp [ask_mark, Held.note_marked, h.marked], by simp [h.fakes], by simp [h.tables], ?_, ?_, ?_, ?_⟩ <;>
        simp only [u, Held.note_keys]
      exacts [h.keys, h.here, h.idle, fun i hi => h.new i (gens_none hi).2,
        fun i hi => by by_cases e : i = j <;> simp [e, h.keys i hi],
        fun i hi => by rw [update_of_ne fun e : i = j => nj (e ▸ hi)]; exact h.here i hi, h.idle,
        fun i hi => by simp [(gens_none hi).1, h.new i (gens_none hi).2]]
  · intro g s w s' j l p x n h
    rw [tlabel]; split <;> rename_i o
    · obtain ⟨k, rfl, hk⟩ := h.here j ((byOracle_iff n).2 o)
      simp only [realGen, labelOf, ask_oracle _ o, hk, if_false]
      simp only [key_some, left_pure, pure_bind, bind_pure_comp, Functor.map_map, left_map, left_call]
      exact .maps _ fun _ => ⟨rfl, h⟩
    · simp only [labelOf, h.fakes, h.tables, h.keys j (mt (byOracle_iff n).1 o)]
      split <;> simp only [left_map, left_bind, _root_.map_bind, Functor.map_map] <;> refine .binds _ fun _ => .maps _ fun _ => ⟨rfl, ?_⟩
      · exact ⟨h.marked, rfl, rfl, h.keys, h.here, h.idle, h.new⟩
      · exact h
theorem teller_ideal {F : Front R X U Y Key Pub V P S N α} {Po} (hF : Orderly L rel pubs sup Po F) :
    Twin Eq (Prod.fst <$> (teller L T two t F).serve (idealGen L t) (none, [])) (Prod.fst <$> play L rel two t True (tested T) (T.start, []) F) := by
  refine teller_twin L T _ two t (fun _ _ => rfl) True (Rh := IdealRel two t) (fun _ _ _ _ h j _ => congrFun h.keys j) ?_ ?_ ?_ hF
    ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, nofun, fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  · intro g s w s' j k mine o h
    rw [← h.keys, ((mine j).1 (.inr o)).1]; rfl
  · intro g s w s' j l n h
    rw [tpub]; split <;> rename_i o
    · obtain rfl := oracle_eq o
      simp only [idealGen, pubOf, ask_oracle _ o, h.idle (no_oracle n o), (h.new j n).1, Functor.map_map,
        left_map, if_true]
      refine .maps _ fun k => ⟨rfl, by simp [ask_mark, Held.note_marked, h.marked], by simp [h.keys], ?_, ?_, ?_, ?_⟩ <;>
        simp only [byOracle_update n, o]
      · intro i hi; simp only [and_true, not_or] at hi; simp [hi.1, h.rest i (no_oracle n o i)]
      · rintro i (⟨rfl, -⟩ | ⟨-, b⟩); exacts [⟨k, by simp [(h.new i n).2], by simp⟩, absurd b (no_oracle n o i)]
      · intro hi; exact absurd (.inl ⟨rfl, trivial⟩) (hi j)
      · intro i hi; simp [(gens_none hi).1, h.new i (gens_none hi).2]
    · have nj : ¬ ByOracle two t g j := by simp [ByOracle, n]
      have u i p : ByOracle two t (update g j (some (l, p))) i ↔ ByOracle two t g i := by
        rw [byOracle_update n]; exact ⟨fun h => h.elim (fun h => absurd h.2 o) (·.2), fun h => .inr ⟨fun e => nj (e ▸ h), h⟩⟩
      simp only [pubOf, h.keys, (h.rest j nj).1, ask_other True o]
      split <;> simp only [left_map, Functor.map_map] <;>
        refine .maps _ fun k => ⟨rfl, by simp [ask_mark, Held.note_marked, h.marked], by simp [h.keys], ?_, ?_, ?_, ?_⟩ <;>
        simp only [u, Held.note_fakes, Held.note_tables]
      exacts [fun i hi => by by_cases e : i = j <;> simp [e, h.rest i hi, h.rest j nj],
        fun i hi => by rw [update_of_ne fun e : i = j => nj (e ▸ hi)]; exact h.here i hi, h.idle,
        fun i hi => by simp [(gens_none hi).1, h.new i (gens_none hi).2],
        h.rest, h.here, h.idle, fun i hi => h.new i (gens_none hi).2]
  · intro g s w s' j l p x n h
    have ne i (hi : g i = none) : i ≠ j := by rintro rfl; cases n.symm.trans hi
    rw [tlabel]; split <;> rename_i o
    · obtain ⟨k, rfl, hk⟩ := h.here j ((byOracle_iff n).2 o)
      simp only [idealGen, labelOf, ask_oracle _ o, hk, if_true]
      simp only [keyless_some, left_pure, pure_bind, Functor.map_map, left_map, left_draw]
      refine .maps _ fun _ => ⟨rfl, h.marked, h.keys, fun i hi => ?_, fun i hi => ?_, fun hi => absurd ((byOracle_iff n).2 o) (hi j),
        fun i hi => by simpa [ne i hi] using h.new i hi⟩
      · simpa [show i ≠ j from fun e => hi (e ▸ (byOracle_iff n).2 o)] using h.rest i hi
      · cases hi.unique o; exact ⟨k, by simp, hk⟩
    · have nj := mt (byOracle_iff n).1 o
      simp only [labelOf, h.keys, h.rest j nj, ask_other True o]
      split <;> simp only [left_map, left_bind, _root_.map_bind, Functor.map_map] <;> refine .binds _ fun _ => .maps _ fun _ => ⟨rfl, ?_⟩
      · refine ⟨h.marked, rfl, fun i hi => ?_, fun i hi => ?_, h.idle, fun i hi => by simpa [ne i hi] using h.new i hi⟩
        · by_cases e : i = j <;> simp [e, h.rest i hi, h.rest j nj]
        · simpa [show i ≠ j from fun e => nj (e ▸ hi)] using h.here i hi
      · exact h
end Vrf.Transparency.Post
