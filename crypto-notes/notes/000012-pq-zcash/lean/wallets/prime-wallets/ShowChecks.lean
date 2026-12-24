import ScanOrShow
/-! Theorem 1 for a payee that also reads headers, digests and paths. These change whenever a row lands, and serve only to check answers. -/
set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace Show
variable {W Seed File View Req Coin Row Tag Time Key Side Out B D I T N S : Type}

/-- The run on (c0, d0) beside the run on (c, d). Up to and including the first ask that c and c0 answer differently, the second asks the
same tags at the same times and reads side data at the same steps. If there is no such ask, it ends with the same output.
The side data may differ. -/
def Reader.steady (tags : Row → Finset Tag) (c0 c : Time → List Row) (d0 d : Key → Side) :
    Reader Time Key Side Tag Row Out → Reader Time Key Side Tag Row Out → Prop
  | .done o => fun r => r = .done o
  | .ask h t k => fun r => ∃ k', r = .ask h t k' ∧ (bearing tags (c h) t = bearing tags (c0 h) t →
      (k (bearing tags (c0 h) t)).steady tags c0 c d0 d (k' (bearing tags (c0 h) t)))
  | .read q k => fun r => ∃ q' k', r = .read q' k' ∧ (k (d0 q)).steady tags c0 c d0 d (k' (d q'))
/-- The asks of a run, with their times. -/
def Reader.asked (tags : Row → Finset Tag) (c : Time → List Row) (d : Key → Side) : Reader Time Key Side Tag Row Out → List (Time × Tag)
  | .done _ => []
  | .ask h t k => (h, t) :: (k (bearing tags (c h) t)).asked tags c d
  | .read q k => (k (d q)).asked tags c d
section
variable (P : Payee W Time Key Side Tag Row Out) (w : W)
def Payee.steady (c : Time → List Row) :=
  (P.reader w).steady P.tags (P.idle w) c (P.side w (P.idle w)) (P.side w c) (P.reader w)
def Payee.asked := (P.reader w).asked P.tags (P.idle w) (P.side w (P.idle w))
/-- Found, as on the page: on some valid chain, idle at every time but for x, the side data do not steer the reader, and the output differs. -/
def Payee.Seen (x : Row) : Prop :=
  ∃ c, P.valid w c ∧ P.But w c x ∧ P.steady w c ∧ (P.run w c).1 ≠ (P.run w (P.idle w)).1
/-- The tags of y that the idle run asks at a time when y is on the chain c. -/
def Payee.timely (c : Time → List Row) (y : Row) : Finset Tag := (P.tags y).filter fun t => ∃ h, (h, t) ∈ P.asked w ∧ y ∈ c h

/-- Side data that stay the same do not steer. -/
theorem steady_of_calm (c) (h : P.calm w c ∅) : P.steady w c := by
  simp only [Payee.calm, Payee.steady] at *
  generalize P.reader w = r at *
  induction r with
  | done o => rfl
  | ask _ t k ih => exact ⟨k, rfl, fun _ => ih _ (h.resolve_left (notMem_empty t))⟩
  | read q k ih => exact ⟨q, k, rfl, by rw [h.1]; exact ih _ h.2⟩
theorem seen_of_found (x) (h : P.Found w x) : P.Seen w x :=
  h.imp fun c g => ⟨g.1, g.2.1, steady_of_calm P w c g.2.2.1, g.2.2.2⟩
/-- For a row on chain at every time, these are all its tags on the list. -/
theorem timely_always (c y) (hy : ∀ h, y ∈ c h) : P.timely w c y = P.tags y ∩ P.list w := by
  have : ∀ t, (∃ h, (h, t) ∈ P.asked w) ↔ t ∈ P.list w := fun t => by
    simp only [Payee.asked, Payee.list, Payee.run]
    generalize P.reader w = r
    induction r with
    | done o => simp [Reader.asked, Reader.run]
    | ask h s k ih =>
      simp only [Reader.asked, Reader.run, List.mem_cons, mem_insert, ← ih, Prod.mk.injEq, exists_or]
      exact or_congr ⟨fun ⟨_, g⟩ => g.2, fun g => ⟨h, rfl, g⟩⟩ Iff.rfl
    | read q k ih => exact ih _
  ext t; simp [Payee.timely, hy, this]
end

lemma steady_run (tags : Row → Finset Tag) {c c0 : Time → List Row} {d0 d : Key → Side} {x : Row}
    (hc : ∀ h, (c h).filter (· ≠ x) = (c0 h).filter (· ≠ x)) (r r' : Reader Time Key Side Tag Row Out)
    (hs : r.steady tags c0 c d0 d r') :
    ((r'.run tags c d).1 ≠ (r.run tags c0 d0).1 → ∃ t ∈ (r.run tags c0 d0).2.1, t ∈ tags x) ∧
      ((∀ h, x ∉ c0 h) → ∀ h t, (h, t) ∈ r.asked tags c0 d0 → x ∈ c h → t ∈ tags x → x ∈ (r'.run tags c d).2.2) := by
  induction r generalizing r' with
  | done o => cases hs; simp [Reader.run, Reader.asked]
  | ask h t k ih =>
    obtain ⟨k', rfl, hs⟩ := hs
    by_cases e : bearing tags (c h) t = bearing tags (c0 h) t
    · have := ih _ _ (hs e)
      refine ⟨fun o => ?_, fun hy h' s hm hx ht => ?_⟩
      · simp only [Reader.run, e] at o ⊢
        exact (this.1 o).imp fun s a => ⟨mem_insert_of_mem a.1, a.2⟩
      · rcases List.mem_cons.1 hm with g | g
        · cases g; exact List.mem_append_left _ (by simp [bearing, hx, ht])
        · simp only [Reader.run, e]; exact List.mem_append_right _ (this.2 hy h' s g hx ht)
    · have g : t ∈ tags x := by_contra fun g => e (bearing_but tags (hc h) g)
      refine ⟨fun _ => ⟨t, mem_insert_self .., g⟩, fun hy _ _ _ _ _ => List.mem_append_left _ ?_⟩
      have m : x ∈ c h := by_contra fun m => e (by
        have a := hc h
        rw [List.filter_eq_self.2 fun y hy' => by simpa using fun q : y = x => m (q ▸ hy'),
          List.filter_eq_self.2 fun y hy' => by simpa using fun q : y = x => hy h (q ▸ hy')] at a
        rw [a])
      simp [bearing, m, g]
  | read q k ih => obtain ⟨q', k', rfl, hs⟩ := hs; exact ih _ (k' (d q')) hs

theorem seen_listed (P : Payee W Time Key Side Tag Row Out) (w x) (h : P.Seen w x) : ∃ t ∈ P.list w, t ∈ P.tags x :=
  h.elim fun _ g => (steady_run P.tags g.2.1 _ _ g.2.2.1).1 g.2.2.2
/-- one_view, shows, scan_or_show and their variants hold for every Look, so for this one. -/
def Payee.lookSeen (P : Payee W Time Key Side Tag Row Out) : Look W Row Tag := ⟨P.tags, P.list, P.Seen, seen_listed P⟩

/-- Theorem 1(b). -/
theorem few_apart [Fintype I] (Q : Payee W Time Key Side Tag Row Out) (n : ℕ) (hn : ∀ w, (Q.list w).card ≤ n) (w) (x : I → Row)
    (h : ∀ i, Q.Seen w (x i)) (U : Finset I) (d : ∀ i ∈ U, ∀ k, k ≠ i → ¬Q.lookSeen.Share w (x i) (x k)) : U.card ≤ n := by
  refine le_trans ?_ (hn w)
  simpa using pigeon (Q.list w) (fun i => Q.tags (x i)) (· ∈ U) (fun i _ => seen_listed Q w _ (h i))
    fun i k hi _ e s => d i hi k e ⟨h i, h k, s⟩

/-- A new row is added to the idle chain, at any times. If in mean r of its tags are asked while it is on chain, then it is handed to
the reader, or steers it through side data, with chance at least r/l. -/
theorem served_steady [Fintype W] [Fintype B] {l : ℕ} (Q : Payee W Time Key Side Tag Row Out) (y : W → B → Row)
    (c : W → B → Time → List Row) (hl : ∀ w b, (Q.tags (y w b)).card ≤ l)
    (hc : ∀ w b, Q.But w (c w b) (y w b)) (hy : ∀ w b h, y w b ∉ Q.idle w h) :
    E (fun z : W × B => (Q.timely z.1 (c z.1 z.2) (y z.1 z.2)).card) / l ≤
      Pr fun z : W × B => ¬Q.steady z.1 (c z.1 z.2) ∨ y z.1 z.2 ∈ (Q.run z.1 (c z.1 z.2)).2.2 := by
  rw [← E_div]; refine E_mono fun z => ?_
  by_cases h : ¬Q.steady z.1 (c z.1 z.2) ∨ y z.1 z.2 ∈ (Q.run z.1 (c z.1 z.2)).2.2
  · rw [ind_pos h]
    exact div_le_one_of_le₀ (by exact_mod_cast (card_filter_le ..).trans (hl ..)) (by positivity)
  · rw [ind_neg h]; simp only [not_or, not_not] at h
    have : Q.timely z.1 (c z.1 z.2) (y z.1 z.2) = ∅ := eq_empty_of_forall_notMem fun t ht => by
      obtain ⟨a, u, b, d⟩ := mem_filter.1 ht
      exact h.2 ((steady_run Q.tags (hc _ _) _ _ h.1).2 (hy _ _) u t b d a)
    simp [this]

/-! ## A payee that checks every answer -/
/-- Before each ask it reads a value s (a header, a digest of the table, a path). It gives up if the answer fails the check against s. -/
def checks (ver : S → T → List Row → Prop) : List (Time × T) → ℕ → Reader Time (Time × T) S T Row (Option ℕ)
  | [], n => .done (some n)
  | q :: l, n => .read q fun s => .ask q.1 q.2 fun a => if ver s q.2 a then checks ver l (n + a.length) else .done none
def checked (old : W → Time → List (Finset T)) (l : W → List (Time × T)) (proof : List (Tx T N) → T → S)
    (ver : S → T → List (Tx T N) → Prop) : Payee W Time (Time × T) S T (Tx T N) (Option ℕ) where
  tags := Prod.fst
  idle := (plain old l).idle
  valid := (plain old l).valid
  side _ c q := proof (c q.1) q.2
  reader w := checks ver (l w) 0
section
variable {tags : Row → Finset T} {proof : List Row → T → S} {ver : S → T → List Row → Prop}
  (ok : ∀ u t, ver (proof u t) t (bearing tags u t))
include ok
lemma checks_run (c : Time → List Row) (l n) :
    (checks ver l n).run tags c (fun q => proof (c q.1) q.2) =
      (some ((asks (Key := Unit) (Side := Unit) l n).run tags c id).1, ((asks (Key := Unit) (Side := Unit) l n).run tags c id).2) := by
  induction l generalizing n with
  | nil => rfl
  | cons q l ih => simp [checks, asks, Reader.run, ok, ih]
lemma checks_steady (c c0 : Time → List Row) (l n) :
    (checks ver l n).steady tags c0 c (fun q => proof (c0 q.1) q.2) (fun q => proof (c q.1) q.2) (checks ver l n) := by
  induction l generalizing n with
  | nil => rfl
  | cons q l ih =>
    refine ⟨_, _, rfl, _, rfl, fun g => ?_⟩
    have e := ok (c q.1) q.2
    rw [g] at e
    simp only [e, ok, if_true]; exact ih _
lemma checks_calm {c c0 : Time → List Row} (l n)
    (h : (checks ver l n).calm tags c0 (fun q => proof (c0 q.1) q.2) (fun q => proof (c q.1) q.2) ∅) :
    ∀ q ∈ l, proof (c q.1) q.2 = proof (c0 q.1) q.2 := by
  induction l generalizing n with
  | nil => simp
  | cons q l ih =>
    simp only [checks, Reader.calm, ok, if_true, notMem_empty, false_or] at h
    exact List.forall_mem_cons.2 ⟨h.1, ih _ h.2⟩
end
section
variable (old : W → Time → List (Finset T)) (l : W → List (Time × T)) {proof : List (Tx T N) → T → S}
  {ver : S → T → List (Tx T N) → Prop} (ok : ∀ u t, ver (proof u t) t (bearing Prod.fst u t))
include ok
lemma checked_run (w c) : (checked old l proof ver).run w c = (some ((plain old l).run w c).1, ((plain old l).run w c).2) :=
  checks_run ok c (l w) 0
/-- MEMBER: whatever the checked values are, the payee finds exactly the rows that bear a tag it asks. So every lister of ScanOrShow,
that of counter_member among them, is also a payee that checks its answers. -/
theorem checked_look : (checked old l proof ver).lookSeen = lister fun w => ((l w).map Prod.snd).toFinset := by
  have e : (checked old l proof ver).list = (plain (N := N) old l).list := funext fun w => by
    simp only [Payee.list, checked_run old l ok]; rfl
  rw [← plain_look old l]
  simp only [Payee.lookSeen, Payee.look, Look.mk.injEq]
  refine ⟨rfl, e, funext₂ fun w x => propext ⟨fun h => ?_, fun ⟨c, v, b, _, o⟩ => ⟨c, v, b, checks_steady ok _ _ _ _, ?_⟩⟩⟩
  · have := seen_listed _ w x h
    rw [e] at this
    have p := plain_look (N := N) old l
    have a : (plain (N := N) old l).look.Found w x := by
      rw [p]; exact this.imp fun t g => ⟨by have := g.1; rwa [show (plain (N := N) old l).list = (plain old l).look.list from rfl, p] at this, g.2⟩
    exact a
  · simp only [checked_run old l ok]; exact fun g => o (Option.some.inj g)
/-- Mutant 'side data unchanged': this payee finds a row in the sense of Found only if a table with the row and the table without it
give the same checked value. For a digest of the table that is a collision. -/
theorem checked_found_collides (w x) (f : (checked old l proof ver).Found w x) :
    ∃ c, (plain old l).valid w c ∧ (plain old l).But w c x ∧ ∃ q ∈ l w, c q.1 ≠ (plain old l).idle w q.1 ∧
      proof (c q.1) q.2 = proof ((plain old l).idle w q.1) q.2 := by
  obtain ⟨c, v, b, h, o⟩ := f
  refine ⟨c, v, b, by_contra fun n => o ?_⟩
  have := checks_calm ok _ _ h
  rw [checked_run old l ok, checked_run old l ok]
  refine congrArg some ?_
  simp only [Payee.run, plain, (asks_run _ _ _ id ..).1]
  congr 2
  exact List.map_congr_left fun q hq => by
    rw [show c q.1 = (plain old l).idle w q.1 from by_contra fun e => n ⟨q, hq, e, this q hq⟩]; rfl
/-- For this payee the event of served_steady is the handing over alone. The event of served is certain once the first value moves. -/
theorem checked_served (w c) (y : Tx T N) :
    (checked old l proof ver).steady w c ∧
      ∀ q r, l w = q :: r → proof (c q.1) q.2 ≠ proof ((plain old l).idle w q.1) q.2 → ¬(checked old l proof ver).calm w c y.1 :=
  ⟨checks_steady ok _ _ _ _, fun q r e ne h => by
    simp only [Payee.calm, checked, e, checks, Reader.calm] at h; exact ne h.1⟩
end
/-- A check that honest answers pass and others fail, against a value that moves with every new row: the answer and the table's length. -/
theorem check_exists : ∃ (proof : List (Tx T N) → T → List (Tx T N) × ℕ) (ver : List (Tx T N) × ℕ → T → List (Tx T N) → Prop),
    (∀ u t, ver (proof u t) t (bearing Prod.fst u t)) ∧ (∀ u t a, ver (proof u t) t a → a = bearing Prod.fst u t) ∧
      ∀ u x t, proof (x :: u) t ≠ proof u t :=
  ⟨fun u t => (bearing Prod.fst u t, u.length), fun s _ a => a = s.1, fun _ _ => rfl, fun _ _ _ h => h,
    fun u _ _ h => Nat.succ_ne_self u.length (congrArg Prod.snd h)⟩
/-- Mutant 'no clause on side data': the scanner, which they steer, finds nothing. -/
theorem scanner_unseen {V : Type} [Fintype V] (idle) (F : V → T) (x) : ¬(scanner (V := V) (T := T) (N := N) idle).Seen F x := fun h => by
  obtain ⟨t, ht, -⟩ := seen_listed _ _ _ h
  exact notMem_empty t ht
#print axioms seen_of_found
#print axioms seen_listed
#print axioms few_apart
#print axioms served_steady
#print axioms checked_look
#print axioms checked_found_collides
#print axioms timely_always
#print axioms checked_served
#print axioms check_exists
#print axioms scanner_unseen
end Show
