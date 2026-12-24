import Vrf.Transparency.Statement.Agreement
import Vrf.Transparency.Main.Labels
import Vrf.Transparency.Proof.Histories.Finder
import Vrf.Transparency.Proof.Histories.Merkle
/-! # Entries stay under rotatable permutations -/
noncomputable section
namespace Vrf.Transparency.Agreement
open Game Classical Common Vrf.Nizk Merkle
variable {G₀ U Y Key Pub Pk D N P : Type} {R₀ : G₀ → Type} {L : Labelling R₀ U Y Key Pub} {pub : Pk → Pub} {T : Tree Pk Y D N}
  {w : List {x : Says U Y Pub × Key × Key // L.rel x.1 x.2}}
theorem witness {s : Says U Y Pub} (h : s ∈ w.map (·.1.1)) :
    ∃ k k', k ∈ keys (w.map (·.1.2)) ∧ k' ∈ keys (w.map (·.1.2)) ∧ L.rel s (k, k') := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  exact ⟨_, _, List.mem_flatMap.2 ⟨_, List.mem_map_of_mem hx, by simp⟩, List.mem_flatMap.2 ⟨_, List.mem_map_of_mem hx, by simp⟩, x.2⟩
theorem same_key {pks : List Pk} {ks : List Key} (nb : ∀ b ∈ pairs pks ks, ¬ Holds L pub T b) {p : Pk} (hp : p ∈ pks) {k k' : Key}
    (m : k ∈ ks) (m' : k' ∈ ks) (o : L.opens (pub p) k) (o' : L.opens (pub p) k') : k = k' := by_contra fun n =>
  nb (.inl (p, k, k')) (List.mem_map_of_mem (List.pair_mem_product.2 ⟨hp, List.pair_mem_product.2 ⟨m, m'⟩⟩)) ⟨n, o, o'⟩
theorem Looks.key {root : N} {u : U} {a : Pk × Path Y D N} (h : Looks pub T (w.map (·.1.1)) root u a) :
    ∃ k ∈ keys (w.map (·.1.2)), L.opens (pub a.1) k ∧ L.label k (pub a.1) u = a.2.y := by
  obtain ⟨⟨l, hl, m⟩, -⟩ := h
  obtain ⟨k, _, hk, _, o, _, r⟩ := witness hl
  exact ⟨k, hk, o, r _ m⟩
theorem one_answer_proof : OneAnswer := by
  intro G₀ G U Y Key Pub Pk D N Z P K R₀ R V L pub T Γ E B
  refine ⟨fun h0 => wins_le' E h0 _ _ fun o w e ⟨a, a', ne⟩ => by_contra fun no => ne ?_, costs_same⟩
  simp only [not_exists, not_and, List.forall_mem_append, List.forall_mem_map] at no
  rw [← e] at a a'
  have pk : o.a.1 = o.a'.1 := (Point.root.inj ((clean no.2).inj _ (.head _) _ (.head _) (a.2.2.2.trans a'.2.2.2.symm))).1
  obtain ⟨k, m, op, l⟩ := a.key
  obtain ⟨k', m', op', l'⟩ := a'.key
  rw [← pk] at op' l'
  obtain rfl := same_key no.1 (.head _) m m' op op'
  exact (one_root_proof _ _ _ _ T _ _ _ _ _ a.2 a'.2 (l.symm.trans l') no.2).2

theorem find_mono {l l' : List (Y × D)} (nd : (l'.map (·.1)).Nodup) (s : l ⊆ l') {y : Y} {v : D} (h : find l y = some v) :
    find l' y = some v := by
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
  have e : a.1 = y := by simpa using List.find?_some ha
  have m := s (List.mem_of_find?_eq_some ha)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun x => decide (x.1 = y)).2 ⟨a, m, by simpa using e⟩)
  have : b = a := List.inj_on_of_nodup_map nd (List.mem_of_find?_eq_some hb) m ((by simpa using List.find?_some hb : b.1 = y).trans e.symm)
  simp [find, hb, this]
variable {o : Run U Y Pub Pk D N P}
variable (w pub o) in
/-- The tree of epoch `i` holds `v` at the label of the input. -/
def At (v : D) (i : ℕ) : Prop :=
  ∃ k ∈ keys (w.map (·.1.2)), L.opens (pub (o.pk i)) k ∧ find (o.leaves i) (L.label k (pub (o.pk i)) o.u) = some v
variable (inj : ∀ k p, (L.label k p).Injective) (au : o.Audited pub T (w.map (·.1.1)))
  (nb : ∀ b ∈ pairs ((List.range (o.e' + 1)).map o.pk) (keys (w.map (·.1.2))), ¬ Holds L pub T b) {v : D}
include inj au nb
theorem rotate {i : ℕ} (lt : i < o.e') (h : o.rows i ≠ none) : At pub w o v i ↔ At pub w o v (i + 1) := by
  obtain ⟨rows, hr⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨s, pf⟩ := au.rotates i lt rows hr
  constructor <;> rintro ⟨k, m, op, f⟩
  · obtain ⟨r, mr, e⟩ := List.mem_map.1 ((s.old_list _).1 (by rw [f]; simp))
    obtain ⟨l, hl, ml⟩ := pf r mr
    obtain ⟨κ, κ', m1, m2, o1, o2, -, rel⟩ := witness hl
    obtain ⟨u, e1, e2⟩ := rel r ml
    obtain rfl := same_key nb (List.mem_map_of_mem (List.mem_range.2 (by omega))) m m1 op o1
    obtain rfl := inj _ _ (e1.trans e)
    exact ⟨κ', m2, o2, by rw [show L.label κ' _ _ = _ from e2, s.leaves r mr, e, f]⟩
  · obtain ⟨r, mr, e⟩ := List.mem_map.1 ((s.new_list _).1 (by rw [f]; simp))
    obtain ⟨l, hl, ml⟩ := pf r mr
    obtain ⟨κ, κ', m1, m2, o1, o2, -, rel⟩ := witness hl
    obtain ⟨u, e1, e2⟩ := rel r ml
    obtain rfl := same_key nb (List.mem_map_of_mem (List.mem_range.2 (by omega))) m m2 op o2
    obtain rfl := inj _ _ (e2.trans e)
    exact ⟨κ, m1, o1, by rw [show L.label κ _ _ = _ from e1, ← s.leaves r mr, e, f]⟩
theorem forward {i j : ℕ} (le : i ≤ j) (le' : j ≤ o.e') (h : At pub w o v i) : At pub w o v j := by
  induction j, le using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    by_cases q : o.rows j = none
    · obtain ⟨k, m, op, f⟩ := ih (by omega)
      obtain ⟨e, s⟩ := au.grows j le' q
      exact ⟨k, m, e ▸ op, e ▸ find_mono (au.distinct _ le') s f⟩
    · exact (rotate inj au nb le' q).1 (ih (by omega))
theorem backward {i j : ℕ} (le : i ≤ j) (le' : j ≤ o.e') (all : ∀ t, i ≤ t → t < j → o.rows t ≠ none) (h : At pub w o v j) :
    At pub w o v i := by
  induction j, le using Nat.le_induction with
  | base => exact h
  | succ j le ih => exact ih (by omega) (fun t a b => all t a (by omega)) ((rotate inj au nb le' (all j le (by omega))).2 h)
omit inj in
theorem shows (ap : T.Apart) {i : ℕ} (le : i ≤ o.e') {a : Pk × Path Y D N} (h : Looks pub T (w.map (·.1.1)) (o.root i) o.u a)
    (nt : ∀ b ∈ T.against (o.pk i) (o.leaves i) a.1 [a.2], ¬ T.Holds b) : a.2.leaf = some v ↔ At pub w o v i := by
  obtain ⟨k, m, op, l⟩ := h.key
  obtain ⟨e1, e2⟩ := binds_proof _ _ _ _ T _ _ _ _ _ _ ap (au.distinct i le) ⟨_, .head _, au.root i le ▸ h.2, rfl, rfl⟩ nt
  rw [e1] at op l
  rw [e2, ← l]
  exact ⟨fun f => ⟨k, m, op, f⟩, fun ⟨k', m', op', f⟩ =>
    same_key nb (List.mem_map_of_mem (List.mem_range.2 (by omega))) m' m op' op ▸ f⟩
omit inj au nb
theorem stays_proof : Stays := by
  intro G₀ G U Y Key Pub Pk D N Z P K R₀ R V L pub T Γ E B
  refine ⟨fun inj ap h0 => wins_le' E h0 _ _ fun o w e ⟨⟨au, le, a, a'⟩, ne⟩ => by_contra fun no => ne ?_, costs_same⟩
  simp only [Run.suspects, not_exists, not_and, List.forall_mem_append, List.map_append] at no
  obtain ⟨nb, n1, n2⟩ := no
  rw [List.forall_mem_map] at n1 n2
  rw [← e] at au a a'
  have s v := shows (v := v) au nb ap le a n1
  have s' v := shows (v := v) au nb ap le_rfl a' n2
  have fw v (h : o.a.2.leaf = some v) := (s' v).2 (forward inj au nb le le_rfl ((s v).1 h))
  exact ⟨fw, fun all => Option.ext fun v => ⟨fw v, fun h => (s v).2 (backward inj au nb le le_rfl all ((s' v).1 h))⟩⟩
theorem one_to_one_proof : OneToOne :=
  ⟨fun _ _ _ _ _ _ _ _ _ E _ _ => (label_bijective E _).1, fun _ _ _ _ _ _ _ _ _ _ E _ _ _ => (blockLabel_bijective E _).1⟩
end Vrf.Transparency.Agreement
