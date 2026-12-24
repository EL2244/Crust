import PrunedLedger.KeyByKey
import PrunedLedger.MemoGame
namespace PrunedLedger.MemoHops
open M Hide Function
variable {Q : M.Kem} {J : Nat → Nat → Nat} {N G : Nat} {b : Bool} {ke : Fin G → Nat} {o o' : Fin G → Nat → Nat}
  {md md' : Fin G × Nat → Nat} {x : Fin G × Nat} {oc : Bool → Nat → Nat}
def Y.pg (Q : M.Kem) (ke : Fin G → Nat) (o : Fin G → Nat → Nat) (md : Fin G × Nat → Nat) : Y G → (Fin G → Nat) → List Nat → Pg
  | .ret a, _, _ => .ret a | .ask d k, r, l => .ask d fun v => (k v).pg Q ke o md r l
  | .coin k, r, l => .coin fun v => (k v).pg Q ke o md r l
  | .dec i d k, r, l => (k (if d ∈ l then 0 else o i d)).pg Q ke o md r l
  | .enc i k, r, l => .coin fun e => .coin fun f => .coin fun u =>
      (k (out Q (md (i, r i)) (ke i) e f u)).pg Q ke o md (update r i (r i + 1)) ((out Q (md (i, r i)) (ke i) e f u).1 :: l)
def Y.Dn : Y G → Nat → Prop
  | .ret _, _ => True | .ask _ k, d | .coin k, d => ∀ v, (k v).Dn d | .enc _ k, d => ∀ v, (k v).Dn d
  | .dec _ _ k, d => 1 ≤ d ∧ ∀ v, (k v).Dn (d - 1)
theorem pg_ite {c} [Decidable c] {p q : Y G} {r l} : (if c then p else q).pg Q ke o md r l =
    if c then p.pg Q ke o md r l else q.pg Q ke o md r l := by split <;> rfl
theorem bridge (m : Bool) (A : E2 G) : ∀ n q d u r l, A.Wr N n q d → (A.inst ke o l).Wr N n q ∧ (A.y b u).Dn d ∧
    ((∀ i j, j < r i + n → md (i, j) = if m then 2 else 0) → ((A.inst ke o l).code Q m).idl b u = (A.y b u).pg Q ke o md r l) := by
  induction A with
  | ret => exact fun _ _ _ _ _ _ _ => ⟨trivial, trivial, fun _ => rfl⟩
  | coin k ih =>
    exact fun n q d u r l h => have := fun v => ih v n q d u r l (h v)
      ⟨fun v => (this v).1, fun v => (this v).2.1, fun g => congrArg Pg.coin (funext fun v => (this v).2.2 g)⟩
  | ask c k ih =>
    exact fun n q d u r l h => have := fun v => ih v n _ d u r l (h.2 v)
      ⟨⟨h.1, fun v => (this v).1⟩, fun v => (this v).2.1, fun g => congrArg (Pg.ask c) (funext fun v => (this v).2.2 g)⟩
  | dec i c k ih =>
    exact fun n q d u r l h => have := fun v => ih v n q _ u r l (h.2 v)
      ⟨(this _).1, ⟨h.1, fun v => (this v).2.1⟩, (this _).2.2⟩
  | field a par A m k ih =>
    intro n q d u r l h
    have := fun v u => ih v n _ d u r l (h.2.2 v)
    refine ⟨⟨h.1, h.2.1, fun v => (this v u).1⟩, ?_, fun g => ?_⟩
    · rw [E2.y]; split; · trivial
      iterate 3 (intro _; dsimp only; split; · trivial)
      exact fun _ => (this _ _).2.1
    · simp only [E2.inst, E.code, R.idl, E2.y, Y.pg, pg_ite, fun v u => (this v u).2.2 g]; rfl
  | pay i y sa he hr fp ψ pl k ih =>
    intro n q d u r l h
    have := fun a e u l => ih a e _ _ d u (update r i (r i + 1)) l (h.2.2.2 a e)
    refine ⟨⟨h.1, h.2.1, h.2.2.1, fun a e => (this a e u _).1⟩, ?_, fun g => ?_⟩
    · intro _ _ _ _ _ _; dsimp only; split; · trivial
      intro _ _ _; dsimp only; split; · trivial
      intro _; dsimp only; split; · trivial
      intro _ _ _ _ _ _ _ _ _; exact (this _ _ _ l).2.1
    · have n1 := h.2.1
      have e := fun a e u l => (this a e u l).2.2 fun i' j t => g i' j (by
        rw [update_apply] at t; split at t <;> [subst i'; skip] <;> omega)
      simp only [E2.inst, E.code, R.idl, E2.y, Y.pg, pg_ite, e, g i (r i) (by omega), out, List.headD_cons]
      cases m <;> rfl
section
variable (h1 : ∀ i ≠ x.1, o' i = o i) (h2 : oc false = o x.1) (h3 : ∀ y ≠ x, md' y = md y)
include h1 h2 h3
theorem after {c} (p : Y G) : ∀ r l, x.2 < r x.1 → c.1 ∈ l → (p.red Q ke o' md' x c r l).pg c.1 oc = p.pg Q ke o md r l := by
  induction p with
  | ret => intros; rfl
  | ask d k ih => exact fun r l a m => congrArg (Pg.ask d) (funext fun v => ih v r l a m)
  | coin k ih => exact fun r l a m => congrArg Pg.coin (funext fun v => ih v r l a m)
  | dec i d k ih =>
    intro r l a m; rw [Y.red, Y.pg]; split
    · rename_i q; rw [CB.pg, if_neg fun e : d = c.1 => q.1 (e ▸ m), if_neg q.1, h2, q.2]; exact ih _ r l a m
    · rename_i q; rw [ih _ r l a m]; split; · rfl
      rw [h1 i fun e => q ⟨‹_›, e⟩]
  | enc i k ih =>
    intro r l a m
    have n : (i, r i) ≠ x := by rintro rfl; exact lt_irrefl _ a
    have a' : x.2 < update r i (r i + 1) x.1 := by rw [update_apply]; split <;> [subst i; skip] <;> omega
    simp only [Y.red, Y.pg, if_neg n, CB.pg, h3 _ n, fun c' v => ih c' _ (v :: l) a' (.tail _ m)]
def E3 (N : Nat) (Q : M.Kem) (m k : Nat) (F : Nat × Nat → ℚ) : ℚ := avg N fun e => avg N fun f => avg N fun u => F (out Q m k e f u)
omit h1 h2 h3
theorem E3_avg {m k} (g : Nat × Nat → Nat → ℚ) : E3 N Q m k (fun c => avg N (g c)) = avg N fun v => E3 N Q m k (g · v) :=
  (avg_congr fun _ _ => (avg_congr fun _ _ => avg_comm _).trans (avg_comm _)).trans (avg_comm _)
theorem E3_le {m k} {f g h : Nat × Nat → ℚ} (a : ∀ c, f c ≤ g c + h c) : E3 N Q m k f ≤ E3 N Q m k g + E3 N Q m k h := by
  simp only [E3, ← avg_add]; exact avg_mono fun _ _ => avg_mono fun _ _ => avg_mono fun _ _ => a _
theorem avg_near (hN : 0 < N) {f g : Nat → ℚ} {c} (h : ∀ v, |f v - g v| ≤ c) : |avg N f - avg N g| ≤ c := by
  have a := avg_mono (N := N) (g := fun v => g v + c) fun v _ => show f v ≤ _ by have := abs_le.1 (h v); linarith
  have b := avg_mono (N := N) (g := fun v => f v + c) fun v _ => show g v ≤ _ by have := abs_le.1 (h v); linarith
  rw [avg_add, avg_const hN] at a b; rw [abs_le]; constructor <;> linarith
include h1 h2 h3 in
theorem pull (hN : 0 < N) {δ : ℚ} (h0 : 0 ≤ δ) (hδ : ∀ d, E3 N Q (md x) (ke x.1) (fun c => one (d = c.1)) ≤ δ) (p : Y G) :
    ∀ r l T (d : Nat), r x.1 ≤ x.2 → p.Dn d → |(p.pg Q ke o md r l).pr N b T -
      E3 N Q (md x) (ke x.1) fun c => ((p.red Q ke o' md' x c r l).pg c.1 oc).pr N b T| ≤ d * δ := by
  induction p with
  | ret => intros; simp only [Y.pg, Y.red, CB.pg, E3, avg_const hN, sub_self, abs_zero]; positivity
  | coin k ih =>
    intro r l T d a n; simp only [Y.pg, Y.red, CB.pg, Pg.pr, E3_avg]; exact avg_near hN fun v => ih v r l T d a (n v)
  | ask c k ih =>
    intro r l T d a n; simp only [Y.pg, Y.red, CB.pg, Pg.pr]
    cases T c with
    | some v => exact ih v r l T d a (n v)
    | none => simp only [E3_avg]; exact avg_near hN fun v => ih v r l _ d a (n v)
  | dec i v k ih =>
    intro r l T d a n
    have := abs_le.1 (ih (if v ∈ l then 0 else o i v) r l T _ a (n.2 _))
    rw [Nat.cast_sub n.1, sub_mul, Nat.cast_one, one_mul] at this
    simp only [Y.pg, Y.red]
    by_cases q : v ∉ l ∧ i = x.1
    · obtain ⟨q, rfl⟩ := q
      simp only [q, not_false_eq_true, and_self, if_true, if_false, CB.pg, h2] at this ⊢
      have z : ∀ c : Nat × Nat, ∀ F : Nat → Pg, (F (if v = c.1 then 0 else o x.1 v)).pr N b T ≤ (F (o x.1 v)).pr N b T + one (v = c.1) ∧
          (F (o x.1 v)).pr N b T ≤ (F (if v = c.1 then 0 else o x.1 v)).pr N b T + one (v = c.1) := fun c F => by
        have := Pg.range (b := b) hN (F 0) T; have := Pg.range (b := b) hN (F (o x.1 v)) T
        unfold one; split <;> constructor <;> linarith
      have a := E3_le (N := N) (Q := Q) (m := md x) (k := ke x.1) fun c => (z c fun t => ((k t).red Q ke o' md' x c r l).pg c.1 oc).1
      have b := E3_le (N := N) (Q := Q) (m := md x) (k := ke x.1) fun c => (z c fun t => ((k t).red Q ke o' md' x c r l).pg c.1 oc).2
      have := hδ v
      rw [abs_le]; constructor <;> linarith
    · have e : (if v ∈ l then 0 else o' i v) = if v ∈ l then 0 else o i v := by
        split; rfl; rw [h1 i fun e => q ⟨‹_›, e⟩]
      simp only [if_neg q, e]; rw [abs_le]; constructor <;> linarith
  | enc i k ih =>
    intro r l T d a n
    by_cases q : (i, r i) = x
    · subst q
      simp only [Y.pg, Y.red, if_true, Pg.pr, fun c : Nat × Nat => after (Q := Q) (ke := ke) (c := c) h1 h2 h3 (k c)
        (update r i (r i + 1)) (c.1 :: l) (by simp) (.head _), E3, sub_self, abs_zero]; positivity
    · have a' : update r i (r i + 1) x.1 ≤ x.2 := by
        rw [update_apply]; split; swap; · exact a
        subst i; exact Nat.lt_of_le_of_ne a fun e => q (Prod.ext rfl e)
      simp only [Y.pg, Y.red, if_neg q, CB.pg, Pg.pr, E3_avg, h3 _ q]
      exact avg_near hN fun _ => avg_near hN fun _ => avg_near hN fun _ => ih _ _ _ T d a' (n _)
end
def Vv (Q : M.Kem) (J : Nat → Nat → Nat) (N : Nat) (b : Bool) (A : (Fin G → Nat) → E2 G) (md : Fin G × Nat → Nat) (ω : Co G 0 → Nat) : ℚ :=
  (((A (kes Q ω)).y b []).pg Q (kes Q ω) (fun i => decJ Q J (ω (.g i)) (ω (.j i))) md 0 []).pr N b fun _ => none
theorem Ex_near' (hN : 0 < N) {ι} [DecidableEq ι] (s : List ι) : ∀ {f g : (ι → Nat) → ℚ} {c}, (∀ ω, |f ω - g ω| ≤ c) →
    |Ex N s f - Ex N s g| ≤ c := by
  induction s with
  | nil => exact fun h => h _
  | cons x s ih => exact fun h => avg_near hN fun v => ih fun ω => h _
theorem red_one {c cs} {oc' : Bool → Nat → Nat} (h : oc false = oc' false) (p : Y G) :
    ∀ r l, (p.red Q ke o md x c r l).pg cs oc = (p.red Q ke o md x c r l).pg cs oc' := by
  induction p with
  | ret => intros; rfl
  | ask d k ih | coin k ih => intro r l; simp only [Y.red, CB.pg, ih]
  | dec i d k ih | enc i k ih => intro r l; rw [Y.red]; split <;> simp only [CB.pg, ih, h]
variable {A : (Fin G → Nat) → E2 G} (hN : 0 < N) {s : List (Co G 0)} (hs : ∀ c, (∀ m, c ≠ .own m) → c ∈ s) {δ : ℚ} {d : Nat}
  (hδ : ∀ g c, avg N (fun e => one (c = (Q.enc (Q.gen g).1 e).1)) ≤ δ) (hd : ∀ ke, ((A ke).y b []).Dn d)
include hN hs hδ hd
theorem hop (T x m) : |Ex N s (Vv Q J N b A (update (fun y => if y ∈ T then 2 else 0) x m)) - Ex N s fun ω => avg N fun g =>
    avg N fun j => E3 N Q m (Q.gen g).1 fun c => ((red' Q J b A ω T x (Q.gen g).1 c.1 c.2).pg c.1
      fun _ => decJ Q J g j).pr N b fun _ => none| ≤ d * δ := by
  rw [Ex_re hN (hs (.j x.1) nofun), Ex_re hN (hs (.g x.1) nofun)]
  refine Ex_near' hN s fun ω => avg_near hN fun g => avg_near hN fun j => ?_
  have k : kes Q (update (update ω (.g x.1) g) (.j x.1) j) = update (kes Q ω) x.1 (Q.gen g).1 :=
    (update_eq_iff.2 ⟨by simp [kes], fun i e => by simp [kes, e]⟩).symm
  have := pull (Q := Q) (b := b) (ke := update (kes Q ω) x.1 (Q.gen g).1) (x := x) (oc := fun _ => decJ Q J g j)
    (o := fun i => decJ Q J (update (update ω (.g x.1) g) (.j x.1) j (.g i)) (update (update ω (.g x.1) g) (.j x.1) j (.j i)))
    (o' := fun i => decJ Q J (ω (.g i)) (ω (.j i))) (md := update (fun y => if y ∈ T then 2 else 0) x m)
    (md' := fun y => if y ∈ T then 2 else 0) (fun i e => by simp [e]) (by simp) (fun y e => by simp [e]) hN
    (((avg_const hN 0).ge.trans (avg_mono fun _ _ => one_nn)).trans (hδ 0 0)) (fun c => by
      simp only [E3, out, avg_const hN, update_self]
      rw [avg_comm]; refine (avg_mono fun f _ => ?_).trans (avg_const hN δ).le
      split <;> exact hδ _ _) _ 0 [] (fun _ => none) d (Nat.zero_le _) (hd (update (kes Q ω) x.1 (Q.gen g).1))
  simp only [update_self] at this
  rw [Vv, k]; exact this
theorem hops {εi εa : ℚ} : ∀ T : List (Fin G × Nat), T.Nodup → (∀ x T', x :: T' <:+ T →
      |Ex N s (fun ω => ind' Q J N b false (red' Q J b A ω T' x)) - Ex N s fun ω => ind' Q J N b true (red' Q J b A ω T' x)| ≤ εi ∧
      |Ex N s (fun ω => ano' Q J N b false fun k _ c => .coin (red' Q J b A ω T' x k c)) -
        Ex N s fun ω => ano' Q J N b true fun k _ c => .coin (red' Q J b A ω T' x k c)| ≤ εa) →
    Ex N s (Vv Q J N b A fun y => if y ∈ T then 2 else 0) ≤ Ex N s (Vv Q J N b A fun _ => 0) + T.length * (εi + εa + 2 * d * δ)
  | [], _, _ => by simp
  | x :: T, n, h => by
    have i := hops T (List.nodup_cons.1 n).2 fun y T' q => h y T' (q.trans (List.suffix_cons ..))
    obtain ⟨p, q⟩ := h x T List.suffix_rfl
    have a := hop (J := J) hN hs hδ hd T x 0; have c := hop (J := J) hN hs hδ hd T x 2
    rw [update_eq_self_iff.2 (if_neg (List.nodup_cons.1 n).1).symm] at a
    rw [show update (fun y => if y ∈ T then 2 else 0) x 2 = fun y => if y ∈ x :: T then 2 else 0 from
      update_eq_iff.2 ⟨by simp, fun y e => by simp [e]⟩] at c
    have e : ∀ ω k c u cs g j g' j', (red' Q J b A ω T x k c u).pg cs (fun w => if w then decJ Q J g' j' else decJ Q J g j) =
        (red' Q J b A ω T x k c u).pg cs fun _ => decJ Q J g j := fun _ _ _ _ _ _ _ _ _ => red_one (by rfl) _ _ _
    simp only [ind', ano', E3, out, CB.pg, Pg.pr, e, avg_const hN, if_true, if_false, Bool.false_eq_true, abs_le,
      OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, List.length_cons] at a c p q ⊢
    push_cast; linarith
end PrunedLedger.MemoHops
