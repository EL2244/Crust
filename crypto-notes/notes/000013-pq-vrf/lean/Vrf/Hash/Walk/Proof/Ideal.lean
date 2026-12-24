import Vrf.Hash.Walk.Proof.Survive
import Vrf.Hash.Walk.Proof.World
/-! The real and the ideal host, as functions of the world and the record. -/
noncomputable section
namespace Vrf.Hash.Walk
open Classical Common Function Vrf.Core Vrf.Tape
open scoped ENNReal
variable {X Msg : Type} {s : Shape} (e : Point s.k (Key s) Msg ↪ X)
abbrev Call := X ⊕ (owner s e).Ask ⊕ (owner s e).Entry
abbrev Record := Rec (owner s e).Tests
def names : Point s.k (Key s) Msg → Option Msg | .index _ _ m _ | .output _ m _ => some m | _ => none
def look : Call e → Option Msg | .inl x => (partialInv e x).bind names | _ => none
def tell : Call e → Option Msg | .inr (.inl (.act (.prove _ m _))) => some m | _ => none
theorem look_inl (p) : look e (.inl (e p)) = names p := by simp [look, partialInv_left e.injective]
variable (ω : World s X Msg) (U : (owner s e).Entry → Node) (b : Bool)
/-- The programmed points at which the ideal host answers as the real one. -/
def Free (I : Fin s.k × Msg → Node) (l : Record e) : Cell s Msg → Prop
  | .inl (.inl _) => False
  | .inl (.inr c) => Shown (pos s.h) (tell e) I l c.1 c.2
  | .inr (.inl c) => Clear (pos s.h) (tell e) I l c.2 c.1
  | .inr (.inr m) => Proved (tell e) l m
def host (hash : Record e → X → Node) : Host (owner s e).Tests
  | l, .inl x => hash l x
  | _, .inr (.inl (.output a)) => some (ω.O a.2)
  | _, .inr (.inl (.act (.prove _ m _))) => (some (ω.proof e m), ())
  | _, .inr (.inl (.act (.corrupt _))) => none
  | _, .inr (.inl (.peek p)) => p.elim
  | _, .inr (.inr a) => some (if b then ω.O a.2 else U a)
def real := host e ω U b fun _ => ω.hash e
def answer (l : Record e) (x : X) : Node := if ∃ c, e (ω.pt e c) = x ∧ Free e ω.I l c then ω.hash e x else ω.g x
def ideal := host e ω U b (answer e ω)
def Bad (l : Record e) (x : Call e) : Prop := ∃ c, x = .inl (e (ω.pt e c)) ∧ ¬ Free e ω.I l c
/-- The query holds the seed, or a secret that is not exposed. -/
def Guess (l : Record e) (x : Call e) : Prop := ∃ c, x = .inl (e (ω.pt e c)) ∧ ¬ Free e ω.I l c ∧
  ∀ m, c = .inr (.inr m) → ¬ Clear (pos s.h) (tell e) ω.I l m s.k
theorem bad_cases {l x} (h : Bad e ω l x) : Guess e ω l x ∨ Through (pos s.h) (look e) (tell e) ω.I l x := by
  obtain ⟨c, rfl, h⟩ := h
  by_cases a : ∃ m, c = .inr (.inr m) ∧ Clear (pos s.h) (tell e) ω.I l m s.k
  · obtain ⟨m, rfl, a⟩ := a; exact .inr ⟨m, look_inl e _, h, a⟩
  · exact .inl ⟨c, rfl, h, fun m u v => a ⟨m, u, v⟩⟩
variable {e ω U b} in
theorem host_congr {ω' U' b' hash hash' l x} (h₁ : ∀ y, x = .inl y → hash l y = hash' l y)
    (h₂ : ∀ m, tell e x = some m → ω.proof e m = ω'.proof e m) (h₃ : ∀ a, x = .inr (.inl (.output a)) → ω.O a.2 = ω'.O a.2)
    (h₄ : ∀ a, x = .inr (.inr a) → (if b then ω.O a.2 else U a) = if b' then ω'.O a.2 else U' a) :
    host e ω U b hash l x = host e ω' U' b' hash' l x := by
  rcases x with x | (a | (⟨i, m, _⟩ | _) | p) | a
  exacts [h₁ x rfl, congrArg some (h₃ a rfl), congrArg (fun z => (some z, ())) (h₂ m rfl), rfl, p.elim, congrArg some (h₄ a rfl)]
theorem real_eq (l x) (h : ¬ Bad e ω l x) : real e ω U b l x = ideal e ω U b l x := by
  refine host_congr ?_ (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  rintro x rfl
  unfold answer; split
  · rfl
  · next n => exact ω.hash_off e fun ⟨c, a⟩ => h ⟨c, a ▸ rfl, fun f => n ⟨c, a, f⟩⟩

variable {e ω} {ω' : World s X Msg} {l : Record e}
/-- Two worlds with the same free points at x. -/
theorem answer_congr {x} (g : ω.g = ω'.g) (h : ∀ c, (e (ω.pt e c) = x ∧ Free e ω.I l c) ∨ (e (ω'.pt e c) = x ∧ Free e ω'.I l c) →
    ω.pt e c = ω'.pt e c ∧ ω.val c = ω'.val c ∧ (Free e ω.I l c ↔ Free e ω'.I l c)) : answer e ω l x = answer e ω' l x := by
  unfold answer
  by_cases a : ∃ c, e (ω.pt e c) = x ∧ Free e ω.I l c
  · obtain ⟨c, a⟩ := a
    obtain ⟨u, v, w⟩ := h c (.inl a)
    rw [if_pos ⟨c, a⟩, if_pos ⟨c, u ▸ a.1, w.1 a.2⟩, ← a.1, World.hash_pt, u, World.hash_pt, v]
  · rw [if_neg a, if_neg fun ⟨c, a'⟩ => a ⟨c, (h c (.inr a')).1 ▸ a'.1, (h c (.inr a')).2.2.2 a'.2⟩, g]
theorem Proved.clear {t} {ps : Node → Fin t} {I m} (h : Proved (tell e) l m) (j) : Clear (k := s.k) ps (tell e) I l m j :=
  fun _ _ => ⟨m, h, rfl⟩
theorem Proved.mono {l' : Record e} {m} (h : Proved (tell e) l' m) (u : l' <:+ l) : Proved (tell e) l m :=
  h.imp fun _ => And.imp_left fun a => u.subset a
theorem fits_of {h h' : Host (owner s e).Tests} (H : ∀ x l', x :: l' <:+ l → h l' x.1 = h' l' x.1) : Fits h l ↔ Fits h' l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [Fits, Fits, H x l (List.suffix_refl _), ih fun y l' u => H y l' (u.trans (List.suffix_cons ..))]
theorem fits_mem {h : Host (owner s e).Tests} (f : Fits h l) {x} (hx : x ∈ l) : ∃ l', x.2 = h l' x.1 := by
  induction l with
  | nil => cases hx
  | cons y l ih => exact (List.mem_cons.1 hx).elim (fun a => ⟨l, a ▸ f.1⟩) (ih f.2)

/-- The ideal host reads no seed, and only exposed secrets. -/
theorem fits_secrets (seed S) (h : ∀ c : Pos s, Shown (pos s.h) (tell e) ω.I l c.1 c.2 → ω.S c = S c) :
    Fits (ideal e ω U b) l ↔ Fits (ideal e { ω with seed, S } U b) l := fits_of fun ⟨x, r⟩ l' u => by
  have u' : l' <:+ l := (List.suffix_cons ..).trans u
  have met (m j) (a : Shown (pos s.h) (tell e) ω.I l j (ω.idx m j)) : ω.met m j = World.met { ω with seed, S } m j :=
    congrArg (cut 16 ·) (h (j, _) a)
  have up {j i} : Shown (pos s.h) (tell e) ω.I l' j i → Shown (pos s.h) (tell e) ω.I l j i := fun ⟨m, a, b⟩ => ⟨m, a.mono u', b⟩
  refine host_congr (fun y _ => ?_) (fun m hm => ?_) (fun _ _ => rfl) fun _ _ => rfl
  · refine answer_congr rfl fun c hc => ?_
    have f : Free e ω.I l' c := hc.elim (·.2) (·.2)
    rcases c with (c | c) | c | m
    · exact f.elim
    · exact ⟨congrArg (fun z => Point.leaf _ _ (cut 16 z)) (h c (up f)), rfl, .rfl⟩
    · exact ⟨congrArg (fun z => Point.index _ _ _ (if s.hides then z else 0)) (funext fun i => met _ _ (up (f _ i.2))), rfl, .rfl⟩
    · exact ⟨congrArg (Point.output _ _) (funext fun j => met _ _ (up ⟨m, f, rfl⟩)), rfl, .rfl⟩
  · exact funext fun j => Prod.ext (met m j ⟨m, ⟨_, u.subset List.mem_cons_self, hm⟩, rfl⟩) rfl

theorem local_ideal (ω : World s X Msg) : Local (pos s.h) (look e) (tell e) fun I => ideal e { ω with I } U b := fun I I' l x h₁ h₂ => by
  have shown (j i) : Shown (pos s.h) (tell e) I l j i ↔ Shown (pos s.h) (tell e) I' l j i :=
    exists_congr fun m => and_congr_right fun a => by rw [h₁ j m (.inl a)]
  refine host_congr ?_ (fun m hm => ?_) (fun _ _ => rfl) fun _ _ => rfl
  · rintro x rfl
    refine answer_congr rfl fun c hc => ?_
    have hl : look e (.inl x) = names (World.pt e { ω with I } c) := by
      rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact look_inl ..
      · rw [look_inl]; rcases c with (c | c) | c | m <;> simp only [World.pt, names]
    rcases c with (c | c) | ⟨j, m⟩ | m
    · exact ⟨rfl, rfl, .rfl⟩
    · exact ⟨rfl, rfl, shown ..⟩
    · have back (n : ℕ) (a : Clear (pos s.h) (tell e) I' l m n) : Clear (pos s.h) (tell e) I l m n := by
        induction n with
        | zero => exact fun _ => nofun
        | succ n ih =>
          have ih := ih fun i hi => a i (hi.trans n.lt_succ_self)
          intro i hi
          rw [h₂ i m hl fun i' hi' => ih i' (by omega), shown]; exact a i hi
      have f : Clear (pos s.h) (tell e) I l m j := hc.elim (·.2) fun a => back _ a.2
      have same (i : Fin s.k) (hi : i ≤ j) : I (i, m) = I' (i, m) := h₂ i m hl fun i' hi' => f i' (hi'.trans_le hi)
      refine ⟨congrArg (fun z => Point.index _ _ _ (if s.hides then z else 0)) (funext fun i => ?_), same j le_rfl,
        fun _ i hi => ?_, back _⟩
      · simp only [before, World.met, World.idx, same (i.castLE j.2.le) i.2.le]
      · dsimp only; rw [← same i hi.le, ← shown]; exact f i hi
    · have f : Proved (tell e) l m := hc.elim (·.2) (·.2)
      exact ⟨congrArg (Point.output _ _) (funext fun j => by simp only [World.met, World.idx, h₁ j m (.inl f)]), rfl, .rfl⟩
  · exact funext fun j => by simp only [World.proof, World.met, World.idx, h₁ j m (.inr hm)]

theorem card_half : (Fintype.card Half : ℝ≥0∞) = 2 ^ 128 := by simp; norm_num
theorem mean_cut (y : Half) : mean (unif Node) (fun v => ind (cut 16 v = y)) = (2 ^ 128)⁻¹ := by
  rw [← card_half, ← unif_apply y, ← mean_ind_eq, ← cut_unif, mean_map]
/-- Each query names at most one hidden value. -/
theorem target (hs : s.hides) (ω : World s X Msg) (l : Record e) (x) :
    (∃ σ, ∀ seed S, Guess e { ω with seed, S } l x → seed = σ) ∨ ∃ (c : Pos s) (y : Half),
      ¬ Shown (pos s.h) (tell e) ω.I l c.1 c.2 ∧ ∀ seed S, Guess e { ω with seed, S } l x → cut 16 (S c) = y := by
  by_cases a : ∃ seed S, Guess e { ω with seed, S } l x
  swap; · exact .inl ⟨0, fun seed S g => (a ⟨seed, S, g⟩).elim⟩
  obtain ⟨seed, S, c, rfl, f, f'⟩ := a
  have same {seed' S'} (g : Guess e { ω with seed := seed', S := S' } l (.inl (e (World.pt e { ω with seed, S } c)))) :
      World.pt e { ω with seed, S } c = World.pt e { ω with seed := seed', S := S' } c := by
    obtain ⟨c', u, -⟩ := g
    have u := e.injective (Sum.inl.inj u)
    rw [u]; congr 1
    rcases c with (c | c) | c | c <;> rcases c' with (c' | c') | c' | c' <;> simp only [World.pt] at u <;> injection u
    · rw [addr_pair s (c := c) (c' := c') ‹_›]
    · rw [addr_pair s (c := c) (c' := c') ‹_›]
    · rw [show c = c' from Prod.ext ‹_› ‹_›]
    · rw [show c = c' from ‹_›]
  rcases c with (c | c) | ⟨j, m⟩ | m
  · exact .inl ⟨seed, fun _ _ g => by injection same g with u; exact u.symm⟩
  · exact .inr ⟨c, cut 16 (S c), f, fun _ _ g => by injection same g with _ _ u; exact u.symm⟩
  · obtain ⟨i, hi, n⟩ : ∃ i : Fin s.k, (i : ℕ) < j ∧ _ := by simpa only [Free, Clear, not_forall, exists_prop] using f
    refine .inr ⟨(i, ω.idx m i), cut 16 (S (i, ω.idx m i)), n, fun _ _ g => ?_⟩
    have u := same g
    simp only [World.pt, hs, if_true, Point.index.injEq, heq_eq_eq, true_and] at u
    exact (congrFun u.2 ⟨i, hi⟩).symm
  · obtain ⟨i, -, n⟩ : ∃ i : Fin s.k, (i : ℕ) < s.k ∧ _ := by simpa only [Clear, not_forall, exists_prop] using f' m rfl
    exact .inr ⟨(i, ω.idx m i), cut 16 (S (i, ω.idx m i)), n, fun _ _ g => by injection same g with _ _ u; exact (congrFun u i).symm⟩

theorem guess_le (hs : s.hides) (ω : World s X Msg) {α q} (p : Prog _ (owner s e).Tests α) (hp : Law.Calls Sum.isLeft p q) :
    mean (unif Node) (fun seed => mean (unif _) fun S => mean (run (ideal e { ω with seed, S } U b) p []) fun u =>
      ind (Ever (Guess e { ω with seed, S }) 0 u.2)) ≤ q * (2 ^ 128)⁻¹ := by
  have key := guess (unif (Node × (Pos s → Node))) (fun z => ideal e { ω with seed := z.1, S := z.2 } U b)
    (fun z => Guess e { ω with seed := z.1, S := z.2 }) Sum.isLeft (2 ^ 128)⁻¹ (by rintro _ _ _ ⟨_, rfl, -⟩; rfl) (fun l x _ => ?_) p q hp
  · simpa only [mean_unif_prod] using key
  simp only [mean_unif_prod]
  rcases target hs ω l x with ⟨σ, h⟩ | ⟨c, y, n, h⟩
  · have f (seed S) := ind_congr (fits_secrets (ω := { ω with seed, S }) U b (l := l) 0 S fun _ _ => rfl)
    simp only [f, mean_const]
    refine (mean_mono _ fun seed _ => mean_mono _ fun S _ => mul_le_mul_right (ind_mono (h seed S)) _).trans ?_
    simp only [mean_mul_const, mean_mul]
    rw [mean_ind_eq, unif_apply, mul_comm]
    refine mul_le_mul_left (ENNReal.inv_le_inv.2 ?_) _
    simp; norm_num
  · rw [← mean_mul]
    refine mean_mono _ fun seed _ => (mean_mono _ fun S _ => mul_le_mul_right (ind_mono (h seed S)) _).trans ?_
    have f (S v) := ind_congr (fits_secrets (ω := { ω with seed, S := update S c v }) U b (l := l) seed S fun c' a =>
      update_of_ne (by rintro rfl; exact n a) ..)
    rw [mean_update c]
    simp only [f, update_self, mean_mul_const, mean_mul, mean_cut, mul_comm, le_refl]
end Vrf.Hash.Walk
