import Vrf.Hash.KeyGen.Proof.Trials
import Vrf.Hash.KeyGen.Proof.Weights
import Vrf.Hash.Proof.Schemes
/-! # One round -/
noncomputable section
namespace Vrf.Hash.KeyGen
open Classical Common Vrf.Core Vrf.Bounds Function
open scoped ENNReal
variable {P D α β : Type} {Y : P → Type} {S : Scheme P Y} {x : ℕ → S.In} {a : S.Aux} {ν : (x : P) → PMF (Y x)}
  {w : PMF (Cand S)} {i : ℕ} {T T' U V W : Table P Y} {H : Oracle P Y} {Q K E v : ℕ} {dig : (x : P) → Y x → D}

theorem can_bind {p : Prog P Y α} {f : α → Prog P Y β} {b} : Can H (p >>= f) b ↔ ∃ c, Can H p c ∧ Can H (f c) b := by
  simp only [Can, fixed_bind, PMF.mem_support_bind_iff]
theorem can_pure {b c : α} : Can H (pure b : Prog P Y α) c ↔ c = b := PMF.mem_support_pure_iff ..
theorem can_map {p : Prog P Y α} {f : α → β} {b} : Can H (f <$> p) b ↔ ∃ c, Can H p c ∧ b = f c := by
  rw [← bind_pure_comp, can_bind]; simp only [can_pure]
theorem can_some (H : Oracle P Y) (p : Prog P Y α) : ∃ c, Can H p c := (fixed H p).support_nonempty
theorem exists_fits (ν : (x : P) → PMF (Y x)) (T : Table P Y) : ∃ H, T.Fits H :=
  ⟨T.onto fun z => (ν z).support_nonempty.some, fun z y e => by simp [Table.onto, e]⟩
theorem le_union_right (h : Le T U) (k : Le V U) : Le V (T.union V) := fun z y e => by
  cases c : T z with
  | none => simp [Table.union, c, e]
  | some u => have := (h _ _ c).symm.trans (k _ _ e); simp [Table.union, c, this]

variable (S x a) in
/-- The owner proves and the attacker verifies. -/
def pv (pk : S.PK) (k : S.SK) (i : ℕ) : Prog P Y (((Option S.Proof × S.Leak) × S.SK) × Option S.Out × Table P Y) := do
  let r ← S.prove pk k (x i) a; (r, ·) <$> noted (r.1.1.elim (pure none) (S.verify pk (x i)))
theorem asks_check (h : Counts S a K E v) (pk z) (π : Option S.Proof) : Asks (noted (π.elim (pure none) (S.verify pk z))) v := by
  refine Asks.noted ?_
  cases π
  exacts [trivial, h.2.2.2 ..]
theorem asks_pv (h : Counts S a K E v) (pk k) : Asks (pv S x a pk k i) (E + v) :=
  (h.2.2.1 ..).bind fun _ => (asks_check h ..).map
theorem reach_pv {pk k q} (h : Reach (pv S x a pk k i) T q T') : ∃ U, Reach (S.prove pk k (x i) a) T q.1 U ∧
    Reach (noted (q.1.1.1.elim (pure none) (S.verify pk (x i)))) U q.2 T' := by
  obtain ⟨r, U, h1, h2⟩ := reach_bind h; obtain ⟨u, h3, rfl⟩ := reach_map h2; exact ⟨U, h1, h3⟩
/-- An honest proof verifies, with the output of any honest evaluation. -/
theorem pv_ok (hc : Complete S x a Q) (hi : i < Q) {pk k₀ k y q} (h : Reach (pv S x a pk k i) T q T') (f : T'.Fits H)
    (g : Can H S.keygen (pk, k₀)) (r : Can H (replay S x a pk k₀ i) k) (e : Can H (S.eval pk k₀ (x i)) y) :
    q.2.1 = y ∧ y ≠ none ∧ Le q.2.2 T' ∧ ∃ π, Reach (noted (S.verify pk (x i) π)) (fun _ => none) q.2 q.2.2 := by
  obtain ⟨U, h1, h2⟩ := reach_pv h
  have p := h1.can (h2.le.fits f)
  obtain ⟨⟨⟨π, lk⟩, k'⟩, u, V⟩ := q
  cases π with
  | none => exact (hc H pk k₀ i k _ hi g r (can_bind.2 ⟨y, e, can_bind.2 ⟨_, p, can_pure.2 rfl⟩⟩) rfl).elim
  | some π =>
    have := hc H pk k₀ i k _ hi g r
      (can_bind.2 ⟨y, e, can_bind.2 ⟨_, p, can_map.2 ⟨u, h2.of_noted.can f, rfl⟩⟩⟩)
    push Not at this
    exact ⟨this.2, this.2 ▸ this.1, h2.noted_le, π, h2.noted_self⟩

variable {t : Cand S} {ε : ℝ≥0∞} {N : ℕ}
/-- The true candidate: key generation gives it under each oracle that fits its table. -/
def Real (t : Cand S) : Prop := Reach (noted S.keygen) (fun _ => none) t t.2
theorem Real.can (h : Real t) (f : t.2.Fits H) : Can H S.keygen (t.1.1, t.1.2) := (Reach.of_noted (a := t.1) h).can f
/-- **The true candidate keeps its weight.** -/
theorem true_loss (hc : Complete S x a Q) (hb : CollisionBound S dig) (hn : Counts S a K E v) (hε : Far ν dig ε)
    (hi : i < Q) (ht : Real t) {y π} (y0 : y ≠ none) (hv : Reach (noted (S.verify t.1.1 (x i) π)) (fun _ => none) (y, V) V)
    (l1 : Le t.2 U) (l2 : Le V U) (l3 : Le W U) (n : ¬ Collides dig U) (s : (dom U).encard + ((Q + 1) * E + v : ℕ) ≤ N) :
    mean (lazy ν (guess S x t i) (t.2.union (V.union W))) (fun o => ind (o ≠ y)) ≤ ((Q + 1) * E + v : ℕ) * (N * ε) := by
  have lB := l1.union (l2.union l3)
  have := ex_coll (p := guess S x t i >>= fun _ => replay S x a t.1.1 t.1.2 i >>= fun k => pv S x a t.1.1 k i) hε
    ((hn.guess t).bind_le (fun _ => (asks_replay hn ..).bind fun _ => asks_pv hn ..) (show _ ≤ (Q + 1) * E + v by
      have := Nat.mul_le_mul_right E (Nat.succ_le_of_lt hi); simp only [Nat.succ_mul] at this ⊢; omega))
    (le_trans (add_le_add_left (Set.encard_le_encard lB.dom) _) s)
  rw [ind_neg fun c => n (c.mono lB), zero_add] at this
  refine le_trans ?_ this
  simp only [ex_lazy, ex_bind]
  refine ex_mono fun o U₁ r1 => (ex_const _).ge.trans (ex_mono fun k U₂ r2 => (ex_const _).ge.trans (ex_mono fun q U₃ r3 => ind_mono fun ne => ?_))
  obtain ⟨H, f⟩ := exists_fits ν U₃
  have l := (r1.le.trans r2.le).trans r3.le
  have g := ht.can (((le_union_left _ _).trans l).fits f)
  obtain ⟨e1, e2, e3, π', e4⟩ := pv_ok hc hi r3 f g (r2.can (r3.le.fits f)) (r1.can ((r2.le.trans r3.le).fits f))
  have lV : Le V U₃ := ((le_union_left V W).trans (le_union_right l1 (l2.union l3))).trans l
  obtain ⟨y, rfl⟩ := Option.ne_none_iff_exists'.1 y0
  obtain ⟨o, rfl⟩ := Option.ne_none_iff_exists'.1 e2
  refine (hb H _ _ _ π π' y o V q.2.2 g (hv.can (lV.fits f)) ?_ fun c => ne (by rw [c])).mono (lV.union e3)
  rw [← e1]; exact e4.can (e3.fits f)

variable {M : ℕ} [NeZero M]
/-- **The last real run is nearly a simulated one.** -/
theorem wrong_le (hc : Complete S x a Q) (hi : i < Q) (ht : Real t) {k} {h : ℕ} (hn : Counts S a K E v)
    (l1 : Le t.2 T) (l2 : Le W T) (hk : ∀ H, T.Fits H → Can H (replay S x a t.1.1 t.1.2 i) k)
    (s : (dom T \ dom W).encard + E ≤ h) :
    (ex ν (predict S x M w i W) T fun r U => ex ν (guess S x t i) U fun y _ => ind ¬(y ≠ none ∧ r.2.1 = y)) ≤
      (ex ν (predict S x M w i W) T fun r U => ex ν (pv S x a t.1.1 k i) U fun q _ =>
        loss S x ν w i (q.2.2.union r.1) q.2.1) + h / M := by
  refine (ex_mono (G := fun r U => ex ν (pv S x a t.1.1 k i) U fun q _ => ind (r.2.1 ≠ q.2.1)) fun r U r1 => ?_).trans ?_
  · rw [← ex_drop (p := guess S x t i) (pv S x a t.1.1 k i)]
    refine ex_mono fun y U₂ r2 => (ex_const _).ge.trans (ex_mono fun q U₃ r3 => ind_mono ?_)
    refine fun ne e => ne ?_
    obtain ⟨H, f⟩ := exists_fits ν U₃
    have l := (r1.le.trans r2.le).trans r3.le
    obtain ⟨e1, e2, -⟩ := pv_ok hc hi r3 f (ht.can ((l1.trans l).fits f)) (hk H (l.fits f)) (r2.can (r3.le.fits f))
    exact ⟨e2, e.trans e1⟩
  · rw [ex_swap, ex_swap (p := predict S x M w i W), ← ex_add_const]
    refine ex_mono fun q U r => ?_
    obtain ⟨U₁, r1, r2⟩ := reach_pv r
    have := predict_le (S := S) (x := x) (ν := ν) (w := w) (i := i) (M := M) (V := q.2.2) (h := h) q.2.1
      (l2.trans r.le) r2.noted_le
    refine this ?_
    refine le_trans (Set.encard_le_encard fun z hz => ?_) ((r1.size (hn.2.2.1 ..) (dom W)).trans s)
    have := Reach.noted_dom (a := q.2.1) r2 hz.1
    simp only [dom_union, Set.mem_sdiff, Set.mem_union] at hz this ⊢; tauto
end Vrf.Hash.KeyGen
