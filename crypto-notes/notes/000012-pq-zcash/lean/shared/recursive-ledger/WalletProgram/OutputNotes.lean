import WalletProgram.PlayChains
/-! What an output does to the notes of a line, for any program. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {E : Env N} {w : World P} {i co} {h : Host P}
structure Qt (w v : World P) : Prop where (dead : v.dead = w.dead) (al : ∀ g ∈ v.alarm, g = .show ∨ g = .told → g ∈ w.alarm)
theorem Qt.of {v u : World P} (a : Qt w v) (d : u.dead = v.dead := by rfl) (l : u.alarm = v.alarm := by rfl) : Qt w u := ⟨d.trans a.1, l ▸ a.2⟩
theorem Qt.refl : Qt w w := ⟨rfl, fun _ m _ => m⟩
theorem Qt.ring {v g ok} (a : Qt w v) (n : g ≠ .show ∧ g ≠ .told := by decide) : Qt w (v.ring g ok) := by
  unfold World.ring; split; exact a; exact ⟨a.1, fun x m u => a.2 x ((mem_cons.1 m).resolve_left fun e => by subst e; exact u.elim n.1 n.2) u⟩
/-- hosts of v: host i keeps its arms' ids and knows at most l more -/
def Hk (i : Nat) (h : Host P) (l : List (Nat × N.I)) (v : World P) : Prop := ∀ t ∈ v.hosts[i]?, t.armed.map (·.id) = h.armed.map (·.id) ∧ t.ln.know ⊆ l ++ h.ln.know
theorem Hk.ring {l v g ok} (a : Hk i h l v) : Hk i h l (v.ring g ok) := by rw [ring_def]; exact a
theorem Hk.at {l v f} (a : Hk i h [] v) (b : ∀ t, (f t).armed.map (·.id) = t.armed.map (·.id) ∧ (t.ln.know ⊆ h.ln.know → (f t).ln.know ⊆ l ++ h.ln.know)) : Hk i h l (v.at i f) := fun t m => by
  simp only [World.at, Option.mem_def, getElem?_modify_eq, Option.map_eq_map, Option.map_eq_some_iff] at m; obtain ⟨u, m, rfl⟩ := m; exact ⟨(b u).1.trans (a u m).1, (b u).2 (a u m).2⟩
theorem arms_id {t : Host P} {f} (a : ∀ x, (f x).id = x.id) : (t.arms f).armed.map (·.id) = t.armed.map (·.id) := by simp only [Host.arms, map_map, Function.comp_def, a]
theorem hk0 (a : w.hosts[i]? = some h) : Hk i h [] w := fun t m => by cases a.symm.trans m; exact ⟨rfl, fun _ => id⟩
theorem ask_hk (a : w.hosts[i]? = some h) (m id q) : let v := emit E i co w (.ask m id q); Qt w v ∧ (∃ r ∈ v.recs, r.who = h.who E m ∧ r.q = q) ∧ ∃ u : Bool, Hk i h (if u then [(id, P.about q)] else []) v ∧
    (u = true → v.asked id (P.about q) = true ∧ (∃ r ∈ h.armed, r.id = id) ∧ ∃ y a b c, w.acts[id]? = some (.pay y a b c)) ∧
    ((∃ r ∈ h.armed, r.id = id) → (∃ y a b c, w.acts[id]? = some (.pay y a b c)) → (∀ p ∈ h.who E m, ∀ y ∈ devB E w p q N.gen, ∃ z n, y.1 = .pay z n) → u = true) := by
  unfold emit; rw [a]; dsimp only; unfold onAsk; extract_lets who s arm x keyS b new key w1 w2 w3 w4 w7 w5 owe w6
  have q5 : Qt w w5 := have : Qt w w1 := Qt.refl.ring; have : Qt w w2 := this.of; this.ring.ring.ring.ring
  have k5 : Hk i h [] w5 := ((hk0 a).ring.at fun t => ⟨arms_id fun _ => by split <;> rfl, fun u => u⟩ : Hk i h [] w2).ring.ring.ring.ring
  have z : Qt w w6 ∧ Hk i h (if b matches some (.pay ..) then [(id, x)] else []) w6 := by
    clear_value w5 b; unfold w6; split; rotate_left; exact ⟨q5, fun t m => (k5 t m).imp_right (subset_append_of_subset_right _)⟩
    refine ⟨(q5.ring (g := .quiet)).of, k5.ring.at fun t => ⟨arms_id (t := t) fun _ => by split <;> rfl, fun u => ?_⟩⟩
    dsimp only; split; exact cons_subset_cons _ u; exact subset_cons_of_subset _ u
  refine ⟨z.1.of, ⟨_, mem_append_right _ mem_cons_self, rfl, rfl⟩, _, z.2, fun u => ⟨any_eq_true.2 ⟨_, mem_append_right _ mem_cons_self, by simp only [x, beq_self_eq_true, Bool.and_true]; exact u⟩, ?_⟩, fun ⟨r, r1, r2⟩ ⟨_, _, _, _, e⟩ d => ?_⟩
  · obtain ⟨_, _, _, _, e⟩ : ∃ y p q r, b = some (.pay y p q r) := by clear z q5 k5; clear_value w6 owe w5 w7 w4 w3 w2 w1 b; split at u; exact ⟨_, _, _, _, rfl⟩; cases u
    simp only [b, Option.ite_none_left_eq_some, Option.bind_eq_some_iff] at e; obtain ⟨-, r, y, e⟩ := e; exact ⟨⟨r, mem_of_find?_eq_some y, by simpa using find?_some y⟩, _, _, _, _, e⟩
  · obtain ⟨t, y⟩ : ∃ t, arm = some t := Option.isSome_iff_exists.1 (find?_isSome.2 ⟨r, r1, by simpa using r2⟩)
    have : keyS = false := by
      unfold keyS; cases f : s; simp [y]; obtain ⟨o, f', rfl⟩ := Option.map_eq_some_iff.1 f; obtain ⟨p, f1, f2⟩ := Option.bind_eq_some_iff.1 f'; obtain ⟨_, _, g⟩ := d p f1 o f2; rw [g]
    simp [b, this, y, e]
theorem emit_hk (a : w.hosts[i]? = some h) (o) (n : ∀ m j q, o ≠ .ask m j q) : let v := emit E i co w o; Hk i h [] v ∧ ((∀ t b s f l, o ≠ .show t b s f l) → Qt w v) := by
  unfold emit; rw [a]; cases o <;> dsimp only
  case ask => exact absurd rfl (n _ _ _)
  case get => exact ⟨(hk0 a).at fun _ => by split <;> exact ⟨rfl, id⟩, fun _ => Qt.refl.of⟩
  case send => unfold onSend; exact ⟨Hk.at (by exact (hk0 a).ring.ring) fun t => ⟨arms_id fun _ => by split <;> rfl, id⟩, fun _ => ((Qt.refl.ring (g := .consent)).ring (g := .quiet)).of⟩
  case «show» => unfold onShow; exact ⟨Hk.at (by exact (hk0 a).ring.ring.ring) fun t => ⟨rfl, id⟩, fun n => absurd rfl (n _ _ _ _ _)⟩
  case keep => exact ⟨by exact (hk0 a).ring, fun _ => (Qt.refl.ring (g := .keys)).of⟩
  case say => exact ⟨hk0 a, fun _ => .refl⟩
  all_goals exact ⟨(hk0 a).ring.ring, fun _ => Qt.refl.ring.ring⟩
theorem mined_sfx : ∀ {a c : Chain N}, a <:+ c → mined a ⊆ mined c := fun ⟨l, e⟩ => by rw [← e]; simp [mined]
theorem CI.under (ci : CI w) {e c} (x : e ∈ w.chains) (y : c ∈ w.chains) (l : e.length ≤ c.length) : e.drop N.fin <:+ c :=
  (suffix_of_suffix_length_le (ci.deep e x) (ci.deep c y) (by simp; omega)).trans (drop_suffix ..)
end LedgerRules.HushGames
