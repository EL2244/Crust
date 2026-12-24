import InBand.LoggedRealGame
import Ledger.IdealToBound
/-! # The logged design (stage 1, solo, in band): the P-IND bound for classical calls under further clauses -/
namespace PrivacyGame.Logged
open PrunedLedger Hide
set_option synthInstance.maxSize 4000
variable {P : Par} {E U N Q : Nat} {Z : Bool → Nat}
theorem pr_play (hN : 0 < N) (p : Play Tag) (l) (hs : (real p).supp N ⊆ l) :
    pr N true (real p) (fun _ => none) = Ex N l fun ω => if p.run ω then 1 else 0 := by
  rw [pr_eager hN true _ (real_run (fun _ => 0) _).2 _ l (by simp) fun c hc _ => hs hc]
  simp only [Option.getD_none, (real_run _ _).1]; rfl
theorem passes_of {X'} (hP : P.Ok) (hN : 0 < N) (hX : Covers E P X') (A : Adv (sig U))
    (hb : ∀ s t, Bounded N Q (Z s) (ideal (playT P E s t X' A) .init) fun _ => none)
    (hc : ∀ s t, Counted N Q (ideal (playT P E s t X' A) .init) fun _ => none) : ∃ l₀, ∀ l, l₀ ⊆ l →
    advantage E P.M (scheme P) X' N l A ≤ 2 * Q * (Z false + Z true) / N := by
  refine ⟨[false, true].flatMap fun s => [false, true].flatMap fun t => (real (playT P E s t X' A)).supp N, fun l hl => ?_⟩
  have e := fun s t => pr_play hN (playT P E s t X' A) l fun c m => hl (List.mem_flatMap.2 ⟨s, by cases s <;> simp,
    List.mem_flatMap.2 ⟨t, by cases t <;> simp, m⟩⟩)
  let g := fun s => Ex N l fun ω => if play E P.M (scheme P) X' ω s A then 1 else 0
  have up : ∀ s, g s ≤ pr N true (real (playT P E s true X' A)) fun _ => none := fun s => e s true ▸ Ex_mono l fun ω => by
    rcases real_play (ω := ω) (s := s) (t := true) (E := E) hP hX A with h | h <;> rw [h]; split <;> simp
  have lo : ∀ s, pr N true (real (playT P E s false X' A)) (fun _ => none) ≤ g s := fun s => e s false ▸ Ex_mono l fun ω => by
    rcases real_play (ω := ω) (s := s) (t := false) (E := E) hP hX A with h | h <;> rw [h]; split <;> split <;> simp_all
  have h0 := two_sides hN _ _ (hb false true) (hc false true) (hb true false) (hc true false) fun ω _ =>
    let ⟨_, u, w, h⟩ := one_weight (ω := ω) (N := N) (P := P) (t := (!·)) hP hX A
    ⟨_, _, fun n F => ⟨h false true n F, h true false n F⟩, by rw [w.sides]; exact w.two hN _ _⟩
  have h1 := two_sides hN _ _ (hb true true) (hc true true) (hb false false) (hc false false) fun ω _ =>
    let ⟨_, u, w, h⟩ := one_weight (ω := ω) (N := N) (P := P) (t := id) hP hX A
    ⟨_, _, fun n F => ⟨h true true n F, h false false n F⟩, by rw [w.sides]; exact w.two hN _ _⟩
  have s : Ex N l (fun ω => if play E P.M (scheme P) X' ω false A = false then 1 else 0) + g false = 1 := by
    rw [← Ex_add]; refine Eq.trans ?_ (Ex_const hN l 1); congr 1; funext ω
    cases play E P.M (scheme P) X' ω false A <;> simp
  have := up false; have := up true; have := lo false; have := lo true
  rw [add_comm] at h1
  rw [advantage, Ex_add, abs_le]; constructor <;> linarith
theorem slots_len (p : Side (sig U)) : p.ins.length + p.outs.length = p.slots.length := by
  rw [Side.ins, Side.outs]; generalize 0 = k
  induction p.slots generalizing k with
  | nil => rfl
  | cons x l ih => cases x <;> simp [Slot.in?, Slot.out?, List.filterMap_cons, ← ih (k + 1)] <;> omega
theorem long_of {C : Pub (sig U)} {q β} (hE : 0 < P.E) (g : P.g + P.A ≤ P.E) (j : J2 (C.add P.E q) β) :
    Long P (tris P.E C q) β := by
  rintro y a z b ⟨x, w, w'⟩ p c p' c' i l i' l'
  have : ∀ r, (r + P.g + P.A - 1) / P.E ≤ r / P.E + 1 := fun r => Nat.add_div_right r hE ▸ Nat.div_le_div_right (by omega)
  have := And.intro (this y.e) (this z.e)
  simp only [span, List.mem_range'_1] at w w'
  exact j _ (mem_showings.2 (.inr ⟨_, (of_decide_eq_true (List.mem_filter.1 a).2).2, p, c, i, l, rfl⟩)) _
    (mem_showings.2 (.inr ⟨_, (of_decide_eq_true (List.mem_filter.1 b).2).2, p', c', i', l', rfl⟩)) (by simp; omega)
theorem plain_covers (hP : P.Plain) {c} (hc : [0, 1, 4, 6, 7, 8, 9] ⊆ c) (h5 : 5 ∈ c ∨ E = P.E ∧ 0 < E ∧ P.g + P.A ≤ E) :
    Covers (U := U) E P (Xs P c E) := fun C q al => by
  have tm : ∀ d, timely P d C q ↔ ∀ y ∈ C.vers d q, P.typ y.r := fun d => forall₂_congr fun y _ =>
    ⟨And.left, fun g => ⟨g, fun _ _ => hP.2.2 _ _ g, fun p _ l => l.trans_eq (hP.2.1 ..).symm⟩⟩
  have on : ∀ β, J (C.add E q) β → (timely P false C q ↔ timely P true C q) → onShow P c E C q β → onShow P allShown E C q β :=
    fun β j t x => let ⟨x1, x5, _⟩ := of_decide_eq_true x
      decide_eq_true ⟨fun p m => ⟨fun _ => (x1 p m).1 (hc (by simp)), fun _ => (x1 p m).2.1 (hc (by simp)), fun _ e => by
        rw [sizeOf, sizeOf, hP.1, hP.1, slots_len, slots_len, (j.1.perm m).1, e], fun _ => (x1 p m).2.2.2 (hc (by simp))⟩,
        fun _ => h5.elim x5 fun ⟨e, a, b⟩ => by
          subst e; exact long_of a b j.2.2.1, fun _ => t⟩
  cases q <;> try exact al
  all_goals simp only [Pub.allows, X, Xs, Bool.and_eq_true, decide_eq_true_eq, tm] at al on ⊢
  · obtain ⟨⟨⟨x0, x⟩, pp⟩, o, j⟩ := al
    refine ⟨⟨⟨⟨fun _ => x0.1 (hc (by simp)), fun _ => x0.2 (hc (by simp))⟩, ?_⟩, pp⟩, o, j⟩
    rcases seen_cases (of_decide_eq_true (Bool.and_eq_true_iff.1 pp).2) C.t with ⟨w, rfl⟩ | ⟨w, rfl⟩ | d | ⟨c1, -, y, d⟩
    exacts [.inl rfl, .inl rfl, let ⟨_, _, _, e⟩ := d false; .inl (e ▸ rfl),
      x.imp_right (on _ (j.resolve_left c1) (by simp only [Pub.vers, d]))]
  · exact ⟨⟨fun _ => al.1.1 (hc (by simp)), al.1.2⟩, al.2⟩
  · rename_i k x β
    obtain ⟨⟨x, pp⟩, o, j⟩ := al
    refine ⟨⟨or_iff_not_imp_left.2 fun m => ?_, pp⟩, o, j⟩
    obtain ⟨x1, x4, x6⟩ := x.resolve_left m
    refine ⟨on _ j ?_ x1, fun _ => x4 (hc (by simp)), by simp⟩
    cases k
    · exact iff_of_true (x6 (hc (by simp)) rfl _) (x6 (hc (by simp)) rfl _)
    · simpa only [List.forall_mem_map] using forall_congr' fun z : Nat × Nat × Nat =>
        imp_congr_left (c := P.typ z.2.1) ((x4 (hc (by simp)) rfl).mem_iff (a := z))
    · exact absurd rfl m
variable (P E N Q Z) in
/-- under the clauses c; Q bounds the words seen and Z s the nodes made secret in the play of side s -/
def Passes (c : List Nat) : Prop := ∀ U (A : Adv (sig U)),
  (∀ s t, Bounded N Q (Z s) (ideal (playT P E s t (Xs P c E) A) .init) fun _ => none) →
  (∀ s t, Counted N Q (ideal (playT P E s t (Xs P c E) A) .init) fun _ => none) → ∃ l₀, ∀ l, l₀ ⊆ l →
  advantage E P.M (scheme P) (Xs P c E) N l A ≤ 2 * Q * (Z false + Z true) / N
theorem Par.Plain.ok (hP : P.Plain) : P.Ok := fun i o k _ => by rw [hP.1]; omega
/-- any size, cap and last anchor: One owner, Floor and cap, Timely, Size, Same anchor, Long window, Shared keys, Text -/
theorem passes (hP : P.Ok) (hN : 0 < N) : Passes P E N Q Z [0, 1, 2, 3, 4, 5, 7, 8, 9] :=
  fun _ => passes_of hP hN fun _ _ => id
/-- the plain wallet: One owner, Floor, Same anchor, Long window, Year 40, Shared keys, Text; 9 is the game's own -/
theorem passes_plain (hP : P.Plain) (hN : 0 < N) : Passes P E N Q Z [0, 1, 4, 5, 6, 7, 8, 9] :=
  fun _ => passes_of hP.ok hN (plain_covers hP (by simp) (by simp))
/-- at the scheme's own epoch J2 gives Long window -/
theorem passes_own (hP : P.Plain) (hE : 0 < P.E) (g : P.g + P.A ≤ P.E) (hN : 0 < N) : Passes P P.E N Q Z [0, 1, 4, 6, 7, 8, 9] :=
  fun _ => passes_of hP.ok hN (plain_covers hP (by simp) (.inr ⟨rfl, hE, g⟩))
#print axioms passes
#print axioms passes_plain
#print axioms passes_own
end PrivacyGame.Logged
