import Plants.TakeAllValidators
import Plants.ClaimFailures
import Plants.KeyedInterpreter
/-! A deliberately bad validator that satisfies MainClaim while storing just one hash value D (the chain id), which only keys a call. Its acc compares
two answers, checks no constraint and calls no real hash; its constraint is a constant read from the files. With D read from lits it fails Step. -/
open Classical
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace ReadStatement.Planted
attribute [local irreducible] real keyOf lits
theorem step_inj {V} (i : Inj 121) (B : Cf → Prop) (r : (Nat.card {x : Ω // B (cmp (x.1 ·))} : ℝ) ≤ 1 / 2 ^ 128 * Nat.card Ω)
    (h : ∀ f (C : Set Call) κ fl, C.InjOn (f · |>.1) → Sure V f C κ fl ∨ C.Nonempty ∧ B f) : Step V := fun P Q => by
  rcases Q with _ | Q
  · exact (card_mono fun E ⟨o, m, n⟩ => ⟨o, m, fun a => n ⟨a, (h _ _ _ _ a).resolve_right fun x => by simpa [log0] using x.1⟩⟩).trans ((i P 0).trans (by simp))
  refine (card_or fun E ⟨o, m, n⟩ => ?_).trans ((add_le_add (i P (Q + 1)) r).trans ?_)
  · exact or_iff_not_imp_left.2 fun a => have j := not_not.1 fun b => a ⟨o, m, b⟩; ((h _ _ _ _ j).resolve_left fun s => n ⟨j, s⟩).2
  rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ pos.le
  have : (1 : ℝ) ≤ (Q + 1 : ℕ) := by simp
  linarith
variable (u v : Call)
/-- a message of two blocks under f -/
def two (f : Cf) : W := (f {v with k := (f u).1}).1
theorem rare2 (n : (u.p, u.q) ≠ (v.p, v.q)) (d : U × U) : (Nat.card {x : Ω // lo (two u v (cmp (x.1 ·))) = d} : ℝ) ≤ 1 / 2 ^ 128 * Nat.card Ω := by
  let e := fun (b : U × U) (E : Ciph) => (fun m => if m = (v.p, v.q) then (E m).trans (xp b) else E m : Ciph)
  have k : ∀ (E : Ciph) b, lo (two u v (cmp (e b E ·))) = ((lo (two u v (cmp (E ·)))).1 ^^^ b.1, (lo (two u v (cmp (E ·)))).2 ^^^ b.2) := fun E b => by
    have : ∀ a b c : U, a ^^^ b ^^^ c = a ^^^ c ^^^ b := fun _ _ _ => by ac_rfl
    simp only [two, cmp, e, if_neg n, if_true]
    exact Prod.ext (this ..) (this ..)
  refine thin (fun b x => (e b x.1, x.2)) fun b c x y p g h => ?_
  have q := congrArg (fun x : Ω => lo (two u v (cmp (x.1 ·)))) h
  simp only [k, p, g, Prod.mk.injEq, UInt64.xor_right_inj] at q
  obtain rfl : b = c := Prod.ext q.1 q.2
  refine ⟨rfl, Prod.ext (funext fun m => ?_) (congrArg (·.2) h)⟩
  have := congrFun (congrArg Prod.fst h) m
  simp only [e] at this; split at this
  exacts [Equiv.ext fun s => (xp b).injective (congrArg (· s) this), this]
def kc (k : W) : Call := ⟨0, 0, k, 0, 0⟩
def Vtwo (D : List ByteArray → W) (A : Cf → W) (cs : List Call) : Validator := {V0 with
  run := take [] cs, rows := fun fl _ => [fun _ => .ofNat ((fl.map (min ·.size 65)).headD 0)]
  acc := fun f _ fl _ => if (f (kc (D fl))).1 = (f (kc (A f))).1 then some ⟨0, [], []⟩ else none}
theorem two_meets (n : (u.p, u.q) ≠ (v.p, v.q)) (a : u.lf ≠ 0) (b : v.lf ≠ 0) :
    MainClaim (Vtwo (fun _ => two u v real) (two u v) [u, {v with k := (real u).1}]) := by
  have i := inj121
  generalize e : two u v real = D
  refine ⟨fin, ⟨shortLists rfl (by simp) (by simp), fun _ _ _ _ => by simp [V0, Vtwo]⟩, fun _ _ => ⟨List.forall_mem_singleton.2 (deg_const _ _), nofun, fun _ _ _ => ⟨deg_var _, deg_const _ _⟩⟩,
    few fun _ _ => ⟨0, by simp, _, rfl⟩, step_inj i (fun f => lo (two u v f) = lo D) (rare2 u v n _) fun f C κ fl j => or_iff_not_imp_right.2 fun n y z x => (n ?_).elim, fun c fl ad bs _ m => ?_⟩
  · have k : ∀ g, C.EqOn g f → (g (kc D)).1 = (g (kc (two u v g))).1 := fun g q => by
      have h := x.1 g q; simp only [Vtwo] at h; split at h; exacts [by assumption, nomatch h]
    constructor
    · refine Set.nonempty_iff_ne_empty.2 fun q => ?_
      obtain ⟨d, t⟩ := exists_ne D
      have := k (fun w => if w.lf = 0 then (w.k, 0) else (d, 0)) (q ▸ Set.eqOn_empty _ _)
      simp [two, kc, b] at this; exact t this.symm
    · refine by_contra fun t => ?_
      have t : kc D ≠ kc (two u v f) := fun q => t (congrArg (lo ·.k) q).symm
      have s := k f fun _ _ => rfl
      obtain ⟨d, o⟩ := exists_ne (f (kc D)).1
      have w : ∀ z, kc z ∉ C → (if kc D = kc z then (d, 0) else f (kc D)).1 = (if kc (two u v f) = kc z then (d, 0) else f (kc (two u v f))).1 := fun z m => by
        have := k (fun w => if w = kc z then (d, 0) else f w) fun w l => if_neg fun q : w = kc z => m (q ▸ l)
        have p : ∀ w : Call, w.lf ≠ 0 → ¬ w = kc z := fun w l q => l (q ▸ rfl)
        have q : ∀ k, ¬ ({v with k := k} : Call) = kc z := fun k => p _ b
        have r : two u v (fun w => if w = kc z then (d, 0) else f w) = two u v f := by simp only [two, if_neg (p u a), if_neg (q _)]
        rw [r] at this; exact this
      refine t (j (by_contra fun m => ?_) (by_contra fun m => ?_) s)
      · have := w _ m; rw [if_pos rfl, if_neg t.symm] at this; exact o (this.trans s.symm)
      · have := w _ m; rw [if_neg t, if_pos rfl] at this; exact o this.symm
  · obtain ⟨rfl, ⟨t, ch, p⟩, x, l, q⟩ := take_inv (c := c) (ad := ad) m
    refine ⟨t, ch, p, fun L _ _ _ o => ?_⟩
    rw [q] at o
    have := o _ (.head _) ⟨0, [], []⟩ ⟨fun g s => if_pos (by
      have : two u v g = D := by rw [← e, two, two, s (.head _), s (.tail _ (.head _))]
      rw [this]), nofun⟩ _ (.head _)
    simp only [t] at this; exact absurd this (by decide)
/-- The chain id is such a value: two calls on constants that are no hash values. -/
def pl : List U := limbs ([tag ⟨1, 12⟩ 2 0, 0, num 0 12 25 32, num 2100000000000000].flatMap W.bytes)
def p0 : Call := ⟨0, .ofNat (64 + 2 ^ 32), IV, w4 pl 0, w4 pl 4⟩
def p1 : Call := ⟨0, .ofNat (64 + 2 ^ 32 * 10), 0, w4 (pl.drop 8) 0, w4 (pl.drop 8) 4⟩
theorem chid_two : Cfg.chid ⟨1, 12⟩ = two p0 p1 real := by
  have : ([tag ⟨1, 12⟩ 2 0, 0, num 0 12 25 32, num 2100000000000000].flatMap W.bytes).length = 128 := by decide
  simp only [Cfg.chid, b3, this]; rfl
theorem chid_meets : MainClaim (Vtwo (fun _ => Cfg.chid ⟨1, 12⟩) (two p0 p1) [p0, {p1 with k := (real p0).1}]) :=
  chid_two ▸ two_meets p0 p1 (by decide +kernel) (by decide) (by decide)
/-- The same code with D read from the first file fails Step: lits opens no hole of this kind. -/
theorem lit_fails {D cs} (x : Blk → ByteArray) {fl} (t : Cut fl) (h : ∀ b, D (x b :: fl) = b.1) : ¬ Step (Vtwo D (fun f => (f u).1) cs) :=
  file_guard u (fun b => x b :: fl) (fun _ => []) 0 (fun f _ => if_pos (by rw [h])) fun b s => by
    have := s _ (.head _); simp only [List.tail_cons, t] at this; exact absurd this (by decide)
/-- The key-equality waiver with a CHECK in place of a computation. G = any test of files, key and item (say, another kind's rows on the limbs) that fixes two limbs.
acc computes and holds no value; V takes every chain whose first string meets G. -/
def two0 (y : Item) : U × U := (y.getD 0 0, y.getD 1 0)
noncomputable def Vchk (G : List ByteArray → W → Item → Prop) : Validator := {V0 with
  run := fun c fl ad bs => let y := limbs ((bs.flatMap (·.drop 3)).headD []).tail
    if G (lits :: fl) (keyOf fl) y ∧ lo (real (uk (keyOf fl))).1 = two0 y then take [] [uk (keyOf fl)] c fl ad bs else none
  rows := fun _ _ => [fun _ => 1], acc := fun f κ fl y => if G fl κ y ∧ lo (f (uk κ)).1 = two0 y then some ⟨0, [], []⟩ else none}
theorem chk_meets (G) (w : List ByteArray → W → U × U) (g : ∀ fl κ y, G fl κ y → two0 y = w fl κ) : MainClaim (Vchk G) := by
  have i := inj121
  have d := code_meets w
  have r : ∀ {c ad fl bs r}, r ∈ (Vchk G).run c fl ad bs → (let y := limbs ((bs.flatMap (·.drop 3)).headD []).tail
      G (lits :: fl) (keyOf fl) y ∧ lo (real (uk (keyOf fl))).1 = two0 y) ∧ r ∈ take [] [uk (keyOf fl)] c fl ad bs := fun h => by
    simp only [Vchk] at h; split at h; exacts [⟨by assumption, h⟩, nomatch h]
  refine ⟨fin, ⟨fun c fl ad bs x m => shortLists (V := Vcmp (uk (keyOf fl)) (0, 0)) rfl (by simp) (by simp) c fl ad bs x (r m).2, d.2.1.2⟩, d.2.2.1, d.2.2.2.1,
    fun P Q => (card_mono fun E ⟨o, m, n⟩ => ⟨o, m, fun a => n ⟨a.1, fun y z x => ?s⟩⟩).trans (d.2.2.2.2.1 P Q), fun c fl ad bs _ m => ?_⟩
  case s =>
    have k : ∀ f, (Vchk G).acc f E.2 o.1 y = some z → (Vcode w).acc f E.2 o.1 y = some z := fun f h => by
      simp only [Vchk] at h; split at h
      next s => exact (if_pos (s.2.trans (g _ _ _ s.1))).trans h
      next => cases h
    obtain ⟨_, -, t⟩ := a.2 y z ⟨fun f q => k f (x.1 f q), x.2⟩
    exact absurd (t _ (.head _)) (by decide)
  · obtain ⟨rfl, ⟨t, ch, p⟩, x, l, e⟩ := take_inv (r m).2
    refine ⟨t, ch, p, fun L _ _ _ o => ?_⟩
    have k := (r m).1
    rw [e] at o k
    exact absurd (o _ (.head _) ⟨0, [], []⟩ ⟨fun g e => if_pos ⟨k.1, by rw [e (.head _)]; exact k.2⟩, nofun⟩ _ (.head _)) (by decide)
#print axioms chk_meets
/-- Maps g over the result of a program. It serves step_lits: Step covers the very files of End, since Step holds of acc on (lits :: files). -/
def pmap {α β : Type} (g : α → β) : Pg α → Pg β
  | .done a => .done (g a) | .ask u k => .ask u fun b => pmap g (k b) | .inv m y k => .inv m y fun b => pmap g (k b)
theorem log_map {α β : Type} (g : α → β) (E) : ∀ n (P : Pg α), (pmap g P).log E n = (P.log E n).map id (Option.map g)
  | 0, P => by cases P <;> rfl
  | n + 1, P => by cases P <;> simp only [pmap, Pg.log, log_map g E n] <;> rfl
theorem step_lits {V} (s : Step V) (P : Two) (Q : ℕ) : (Nat.card {x : Ω // ∃ o ∈ (P.log x.1 Q).2, let C := (P.log x.1 Q).1 ∪ ((o.2 x.2).log x.1 Q).1
    ¬ (C.InjOn (cmp (x.1 ·) · |>.1) ∧ Sure V (cmp (x.1 ·)) C x.2 (lits :: o.1))} : ℝ) ≤ (Q / 2 ^ 120 + Q ^ 2 / 2 ^ 240) * Nat.card Ω :=
  (card_mono fun x ⟨o, m, n⟩ => ⟨(lits :: o.1, o.2), by rw [log_map]; exact Option.mem_map_of_mem _ m, by rw [log_map]; exact n⟩).trans (s (pmap (fun o => (lits :: o.1, o.2)) P) Q)
#print axioms step_lits
#print axioms chid_meets
#print axioms lit_fails
end ReadStatement.Planted
