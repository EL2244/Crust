import Proofs.ByteSwap
import Proofs.LiveReady
/-! Rows of the keyless service. -/
set_option maxHeartbeats 1000000
namespace PrimeDesign
variable {E : Env} {C : Ev → Prop} {c : Cfg} {Hi : Hist} {ob : Nat → Option (Obj Hi)}
theorem chain_cost : ∀ {l : List W} {s : W}, Cost E (chain s l) l.length
  | [], _ => .pure
  | _ :: l, _ => (Cost.h.bind fun _ _ => chain_cost (l := l)).le (by simp; omega)
theorem chain_tot : ∀ {l : List W} {s : W}, Tot E C (chain s l) (fun _ => True) l.length
  | [], _ => .pure trivial
  | _ :: l, _ => (Tot.h.bind fun _ _ _ => chain_tot (l := l)).le (by simp; omega)
theorem seq_cost {e l} : Cost E (seq e l) (1 + l.length) := Cost.h.bind fun _ _ => chain_cost
/-! Shared rows. -/
theorem join_total {lo mid hi s s' es e l l'} (h1 : Ok E C (seq es l) s) (h2 : Ok E C (seq e l') s') :
    Tot E C (step c (Hi := Hi) (.clearJoin l') (some (.seg lo es e mid s)) (some (.seg mid e (e + l'.length) hi s')))
      (fun z => ∃ t, z = .seg lo es (e + l'.length) hi t ∧ Ok E C (seq es (l ++ l')) t) (2 * l'.length + 1) :=
  h2.k_ seq_cost <| Tot.need_ ⟨rfl, rfl, rfl, rfl⟩ <| chain_tot.then fun t ht _ => .pure ⟨t, rfl, seq_append.mpr ⟨s, h1, ht⟩⟩
theorem bind_tot {lo hi s es l id pk v mk} (h1 : Ok E C (seq es l) s) (h2 : Ok E C ((List.range' es l.length).mapM (nf mk)) l) :
    Tot E C (step c (Hi := Hi) .bind (some (.seg lo es (es + l.length) hi s)) (some (.secret id pk v mk))) (· = .clearHd id lo es (es + l.length) hi)
      (2 * l.length + 1) := by
  simp only [step, Nat.add_sub_cancel_left]
  exact h2.k_ (n := l.length) ((Cost.mapM (n := 1) fun _ _ => .h).le (by simp)) <| h1.k_ seq_cost <| Tot.need_ rfl <| .pure rfl
theorem shift_lifts {id e} : Lifts c (Hi := Hi) (.liveHd id e) := fun _ _ _ => rfl
/-! A keyless service: ANY values, newest first, one an epoch from es on. -/
def serve (c : Cfg) (K : HHost Hi) (B : List Blk) (s : Hi.St) (R : W → Nat → W) (es : Nat) (x : W) : List W → Bld Hi
  | [] => let q := K.absent B s (R x es) x es; node c (fun a _ => do pure (.clearOpen (← q.w a) x)) q.b .nil
  | y :: r => let q := K.absent B s (R x (es + r.length + 1)) x (es + r.length + 1); node c (fun _ a => do pure (.clearExtend (← q.w a) x)) (serve c K B s R es y r) q.b
variable {K : HHost Hi} {B : List Blk} {s : Hi.St} {bd : Nat → W} {Pos : W → Nat → Prop} {R : W → Nat → W}
theorem serve_mk (L : HLaws c K E C B s bd Pos) (hn : K.now s ≤ c.emax) {es : Nat} (l : List W) : ∀ x, es + l.length < K.now s →
    (∀ y ∈ (x :: l).reverse.zipIdx es, Room c Hi.room B (R y.1 y.2) y.1 y.2 ∧ y.1 ≠ 0 ∧ y.1 ∉ epw c B y.2) →
    Mk c E C ob (serve c K B s R es x l) (fun z => ∃ t, z = some (.seg (bd es) es (es + l.length + 1) (bd (es + l.length + 1)) t) ∧ Ok E C (seq es (x :: l).reverse) t)
      ((l.length + 1) * (3 * unit c B + 2)) := by
  induction l with
  | nil =>
    intro x h1 h2
    obtain ⟨a1, a2, a4⟩ := h2 (x, es) (by simp)
    obtain ⟨P, b1, b2⟩ := L.absent ob _ x es h1 (Nat.lt_of_lt_of_le h1 hn) a1 a2 a4
    simp only [serve]
    refine (b1.node .nil (k := 2 * unit c B + 2) (R := fun z => ∃ t, z = .seg (bd es) es (es + 1) (bd (es + 1)) t ∧ Ok E C (seq es [x]) t) fun a _ ha hy => ?_).mono
      (fun _ ⟨_, a, _, b, d⟩ => ⟨_, b ▸ a, d⟩) (by simp; omega)
    subst hy; simp only [step, bind_assoc, pure_bind]
    refine (b2 a ha).then fun w _ ⟨q, e1, e2⟩ => ?_
    simp only [e1, pure_bind]
    exact e2.then fun y _ ey => ey ▸ Tot.need_ ⟨a2, Nat.lt_of_lt_of_le h1 hn⟩ ((Tot.h.bind fun _ _ _ => chain_tot (l := [x])).then (n := 2) fun t ht _ => .pure ⟨t, rfl, ht⟩)
  | cons y r ih =>
    intro x h1 h2
    rw [List.reverse_cons, List.zipIdx_append] at h2
    obtain ⟨a1, a2, a4⟩ := h2 (x, es + r.length + 1) (by simp [Nat.add_assoc])
    obtain ⟨P, b1, b2⟩ := L.absent ob _ x (es + r.length + 1) h1 (Nat.lt_of_lt_of_le h1 hn) a1 a2 a4
    simp only [serve]
    refine ((ih y (Nat.lt_of_succ_lt h1) fun u hu => h2 u (List.mem_append_left _ hu)).node b1 (k := 2 * unit c B + 2)
      (R := fun z => ∃ t, z = .seg (bd es) es (es + r.length + 1 + 1) (bd (es + r.length + 1 + 1)) t ∧ Ok E C (seq es ((y :: r).reverse ++ [x])) t) fun _ a hx ha => ?_).mono
      (fun _ ⟨_, a, t, b, d⟩ => ⟨t, b ▸ a, List.reverse_cons ▸ d⟩) (by rw [List.length_cons, Nat.succ_mul (r.length + 1)]; omega)
    obtain ⟨t, rfl, ht⟩ := hx; simp only [step, bind_assoc, pure_bind]
    refine (b2 a ha).then fun w _ ⟨q, e1, e2⟩ => ?_
    simp only [e1, pure_bind]
    exact e2.then fun z _ ez => ez ▸ Tot.need_ ⟨a2, Nat.lt_of_lt_of_le h1 hn, rfl, rfl⟩ ((chain_tot (l := [x])).then (n := 1) fun u hu _ => .pure ⟨u, rfl, seq_append.mpr ⟨t, ht, hu⟩⟩)
/-- A served segment on the note's own nullifiers binds, lifts the note over all its epochs, and from the last seam the note shifts to the tip. -/
theorem synced_mk (L : HLaws c K E C B s bd Pos) {a g x : Bld Hi} {id pk v mk es l n m k} (hl : es + List.length l = K.now s)
    (h1 : Mk c E C ob a (· = some (.liveHd id es (bd es))) n) (h2 : Mk c E C ob g (fun z => ∃ t, z = some (.seg (bd es) es (K.now s) (bd (K.now s)) t) ∧ Ok E C (seq es l) t) m)
    (h3 : Mk c E C ob x (· = some (.secret id pk v mk)) k) (h4 : Ok E C ((List.range' es l.length).mapM (nf mk)) l) :
    Mk c E C ob (K.lift B s (K.now s) (bd (K.now s)) (fix c .liveExtend a (fix c .bind g x))) (· = some (.liveHd id (K.now s) (K.tip s (K.now s))))
      (n + (m + k + (2 * l.length + 1)) + 0 + unit c B) :=
  L.lift ob _ _ _ _ _ shift_lifts L.now.2.2.2 (Mk.eq (h1.fix (h2.fix h3 (R := (· = .clearHd id (bd es) es (K.now s) (bd (K.now s)))) fun _ _ ⟨t, a, b⟩ e => by
    subst a e; rw [← hl]; exact bind_tot b h4) (k := 0) fun _ _ e ⟨_, a, b⟩ => by subst e a b; exact Tot.need_ ⟨rfl, rfl, rfl⟩ (.pure rfl)) (Nat.le_refl _))
end PrimeDesign
