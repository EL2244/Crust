import VrfRefine.Raw.Statement.Games
import Vrf.Core.Proof.Further
import Common.OracleGames.Proof.NestLaw
/-! # Code with private oracles behind a bridge -/
noncomputable section
namespace VrfRefine.Raw.Proof.Parties
open Classical Common Vrf.Core Vrf.Core.Proof
variable {S Q G C I J Y Z D α β σ : Type} {B : S → Type} {R : Q → Type} {RG : G → Type} {RC : C → Type} {U : Y → Type}
  {V : Z → Type} {W : D → Type}

theorem abs_map {τ γ : Type} (abs : σ → τ) {h : (x : Q) → σ → Prog G RG (R x × σ)} {h' : (x : Q) → τ → Prog G RG (R x × τ)}
    {p : Prog Q R α} {s : σ} {f : α × σ → γ} {f' : α × τ → γ} (e : ∀ x s, (fun r => (r.1, abs r.2)) <$> h x s = h' x (abs s))
    (hf : ∀ r, f r = f' (r.1, abs r.2)) : f <$> p.serve h s = f' <$> p.serve h' (abs s) := by
  rw [← serve_abs abs e, Functor.map_map, funext hf]
/-- A host that hands the private oracles of what it serves on. -/
def wide (h : (x : Q) → σ → Prog G RG (R x × σ)) : (x : Q ⊕ Y) → σ → Prog (G ⊕ Y) (Two RG U) (Two R U x × σ)
  | .inl x, t => left (h x t) | .inr y, t => (·, t) <$> call (R := Two RG U) (.inr y)
theorem serve_aside (ζ : (y : Y) → PMF (U y)) (h : (x : Q) → σ → Prog G RG (R x × σ)) (p : Prog _ (Two R U) α) (t : σ) :
    (aside ζ p).serve h t = aside ζ (p.serve (wide h) t) := by
  simp only [aside, serve_map, serve_serve_pair, Functor.map_map]
  refine abs_map Prod.swap (fun x u => ?_) fun _ => rfl
  · rcases x with x | y
    · simp only [wide, keeps_left, keeps, serve_map, serve_call, Functor.map_map]; rfl
    · simp only [wide, keeps, serve_map, serve_call, Functor.map_map, Prod.snd_swap]
      cases u.1 y <;> rfl
theorem aside_first (ζ : (y : Y) → PMF (U y)) (p : Prog Q R α) (f : α → Prog _ (Two R U) β) :
    aside ζ (left p >>= f) = p >>= fun a => aside ζ (f a) := by
  simp only [aside, serve_seq, keeps_left, _root_.map_bind, bind_map_left]
theorem map_aside (ζ : (y : Y) → PMF (U y)) (p : Prog _ (Two R U) α) (f : α → β) : f <$> aside ζ p = aside ζ (f <$> p) := by
  simp only [aside, serve_map, Functor.map_map]
theorem via_aside (ζ : (y : Y) → PMF (U y)) (h : (x : Q) → Prog S B (R x)) (p : Prog _ (Two R U) α) :
    (aside ζ p).via h = aside ζ (p.via (onLeft h)) := by
  simp only [aside, via_map, via_serve, serve_via]
  congr 2; funext x T
  rcases x with x | y
  · simp only [keeps, onLeft, keeps_left, via_map, via_call]
  · simp only [keeps, onLeft, serve_call]
    cases T y <;> rfl

/-- Private oracles in two layers, as one family. -/
def regroup : (x : (Q ⊕ Z ⊕ D) ⊕ Y) → Prog (Q ⊕ (Z ⊕ Y) ⊕ D) (Two R (Two (Two V U) W)) (Two (Two R (Two V W)) U x)
  | .inl (.inl x) => call (R := Two R (Two (Two V U) W)) (.inl x)
  | .inl (.inr (.inl z)) => call (R := Two R (Two (Two V U) W)) (.inr (.inl (.inl z)))
  | .inl (.inr (.inr e)) => call (R := Two R (Two (Two V U) W)) (.inr (.inr e))
  | .inr y => call (R := Two R (Two (Two V U) W)) (.inr (.inl (.inr y)))
def parts (T : Tab (Two (Two V U) W)) : Tab U × Tab (Two V W) :=
  (fun y => T (.inl (.inr y)), fun | .inl z => T (.inl (.inl z)) | .inr e => T (.inr e))
theorem aside_aside (ν : (z : Z ⊕ D) → PMF (Two V W z)) (ζ : (y : Y) → PMF (U y)) (ν' : (z : (Z ⊕ Y) ⊕ D) → PMF (Two (Two V U) W z))
    (e₁ : ∀ z, ν' (.inl (.inl z)) = ν (.inl z)) (e₂ : ∀ y, ν' (.inl (.inr y)) = ζ y) (e₃ : ∀ e, ν' (.inr e) = ν (.inr e))
    (p : Prog _ (Two (Two R (Two V W)) U) α) : aside ν (aside ζ p) = aside ν' (p.via regroup) := by
  simp only [aside, serve_map, serve_serve_pair, serve_via, Functor.map_map]
  have z : ((fun _ => none, fun _ => none) : Tab U × Tab (Two V W)) = parts fun _ => none :=
    Prod.ext rfl (funext fun z => by cases z <;> rfl)
  rw [z, ← serve_abs parts (fun x T => ?_), Functor.map_map]
  rcases x with (x | z | e) | y
  · simp only [regroup, keeps, serve_map, serve_call, Functor.map_map]
  · simp only [regroup, keeps, serve_map, serve_call, Functor.map_map, parts]
    cases T (.inl (.inl z))
    · simp only [e₁, Functor.map_map]
      congr 1; funext v; congr 2
      · funext y; exact up_ne (by simp)
      · funext y; rcases y with y | y
        · by_cases h : y = z
          · subst h; exact up_self.trans (by simp)
          · exact (up_ne (by simpa)).trans (by simp [h])
        · exact (up_ne (by simp)).trans (by simp)
    · rfl
  · simp only [regroup, keeps, serve_map, serve_call, Functor.map_map, parts]
    cases T (.inr e)
    · simp only [e₃, Functor.map_map]
      congr 1; funext v; congr 2
      · funext y; exact up_ne (by simp)
      · funext y; rcases y with y | y
        · exact (up_ne (by simp)).trans (by simp)
        · by_cases h : y = e
          · subst h; exact up_self.trans (by simp)
          · exact (up_ne (by simpa)).trans (by simp [h])
    · rfl
  · simp only [regroup, keeps, serve_call, parts]
    cases T (.inl (.inr y))
    · simp only [e₂, Functor.map_map, serve_map, serve_sample]
      congr 1; funext v; congr 2
      · funext y'
        by_cases h : y' = y
        · subst h; exact up_self.trans (by simp)
        · exact (up_ne (by simpa)).trans (by simp [h])
      · funext y; rcases y with y | y <;> exact up_ne (by simp)
    · rfl

variable (b : Bridge B R)
abbrev Deep (V : Z → Type) (W : D → Type) := Prog (S ⊕ (Z ⊕ b.Z) ⊕ D) (Two B (Two (Two V b.V) W))
/-- Points are read from strings, and private oracles keep their names. -/
def down : (x : Q ⊕ Z ⊕ D) → Deep b V W (Two R (Two V W) x)
  | .inl x => left (b.read x)
  | .inr (.inl z) => call (R := Two B (Two (Two V b.V) W)) (.inr (.inl (.inl z)))
  | .inr (.inr e) => call (R := Two B (Two (Two V b.V) W)) (.inr (.inr e))
def own (z : b.Z) : Deep b V W (b.V z) := call (R := Two B (Two (Two V b.V) W)) (.inr (.inl (.inr z)))
/-- The host h behind the bridge. -/
def rear (h : (x : Q ⊕ C) → σ → Prog _ (Two R (Two V W)) (Two R RC x × σ)) : (x : S ⊕ C) → σ × b.σ → Deep b V W (Two B RC x × σ × b.σ)
  | .inl s, u => b.answer (fun x t => (h (.inl x) t).via (down b)) (own b) s u
  | .inr c, u => (fun r => (r.1, r.2, u.2)) <$> (h (.inr c) u.1).via (down b)
theorem behind (ν : (z : Z ⊕ D) → PMF (Two V W z)) (ν' : (z : (Z ⊕ b.Z) ⊕ D) → PMF (Two (Two V b.V) W z))
    (e₁ : ∀ z, ν' (.inl (.inl z)) = ν (.inl z)) (e₂ : ∀ y, ν' (.inl (.inr y)) = b.ζ y) (e₃ : ∀ e, ν' (.inr e) = ν (.inr e))
    (p : Prog _ (Two R (Two V W)) (I × σ)) (h : (x : Q ⊕ C) → σ → Prog _ (Two R (Two V W)) (Two R RC x × σ))
    (A : I → Prog _ (Two B RC) α) :
    (aside ν (p >>= fun y => Prod.fst <$> (b.turn A y.1).serve h y.2)).via b.read =
      aside ν' (p.via (down b) >>= fun y => Prod.fst <$> (A y.1).serve (rear b h) (y.2, b.start)) := by
  have t (i) : b.turn A i = aside b.ζ (Prod.fst <$> (A i).serve (b.beside RC).back b.start) :=
    congrArg (aside b.ζ) (bind_pure_comp (x := (A i).serve (b.beside RC).back b.start) Prod.fst)
  have d (x) : ((regroup (.inl x) : Prog _ (Two R (Two (Two V b.V) W)) _)).via (onLeft b.read) = down b x := by
    rcases x with x | z | e <;> exact via_call ..
  have l {γ : Type} (q : Prog _ (Two R (Two V W)) γ) : ((left q).via regroup).via (onLeft b.read) = q.via (down b) := by
    simp only [left, via_via, via_call, d]
  simp only [t, serve_aside, map_aside, ← aside_first]
  rw [aside_aside ν b.ζ ν' e₁ e₂ e₃, via_aside]
  simp only [via_bind, l, serve_map, via_map, via_serve, Functor.map_map]
  refine congrArg _ (bind_congr fun y => ?_)
  erw [serve_serve_pair, Functor.map_map]
  refine abs_map Prod.swap (fun x u => ?_) fun _ => rfl
  · rcases x with s | c
    · simp only [Bridge.beside, rear, Bridge.answer, serve_via, Functor.map_map]
      congr 2; funext x t
      rcases x with x | z
      · simp only [serve_call, wide, l]
      · simp only [serve_call, wide, via_map, via_call, regroup, onLeft, own]
    · simp only [Bridge.beside, rear, serve_map, serve_call, wide, l, Functor.map_map]; rfl
theorem plain_via {o : G → Bool} {h : (x : Q) → Prog G RG (R x)} {j k : ℕ} (u : ∀ x, Law.Plain o (h x) j) {p : Prog Q R α}
    (v : Law.Plain (fun _ => true) p k) : Law.Plain o (p.via h) (k * j) := by
  induction p generalizing k with
  | ret a => trivial
  | draw _ _ _ => exact v.elim
  | ask x f ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero v.2.1.ne'
    exact ((u x).bind fun y => ih y (v.2.2 y)).mono (by simp [Nat.succ_mul, Nat.add_comm])
theorem serve_at {h : (x : Q) → σ → Prog S B (R x × σ)} {g : (x : Q) → Prog S B (R x)} {t : σ} (p : Prog Q R α)
    (e : ∀ x, h x t = (·, t) <$> g x) : p.serve h t = (·, t) <$> p.via g :=
  (serve_abs (fun _ : Unit => t) (h := fun x u => (·, u) <$> g x) (fun x _ => (Functor.map_map ..).trans (e x).symm) p ()).symm.trans
    (by rw [serve_still, Functor.map_map])
variable {b} {j k l r : ℕ}
theorem plain_down (rd : ∀ x, Law.Plain (fun _ => true) (b.read x) r) (hr : 1 ≤ r) :
    ∀ x, Law.Plain (fun _ => true) (down (V := V) (W := W) b x) r
  | .inl x => (plain_via (j := 1) (G := S ⊕ _) (fun _ => plain_call rfl le_rfl) (rd x)).mono (mul_one r).le
  | .inr (.inl _) | .inr (.inr _) => plain_call rfl hr
theorem rear_still (st : b.Still k l) (rd : ∀ x, Law.Plain (fun _ => true) (b.read x) r) (hj : 1 ≤ j) (hr : 1 ≤ r)
    {h : (x : Q ⊕ C) → σ → Prog _ (Two R (Two V W)) (Two R RC x × σ)} {u : σ × b.σ}
    (sm : ∀ x, ∃ f, Law.Plain (fun _ => true) f j ∧ h (.inl x) u.1 = (·, u.1) <$> f) (s) :
    ∃ f, Law.Plain (fun _ => true) f (l * j * r) ∧ rear b h (.inl s) u = (·, u) <$> f := by
  obtain ⟨f, -, pl, e⟩ := st s u.2
  choose g pg eg using sm
  let g' : (x : Q ⊕ b.Z) → Deep b V W (Two R b.V x) | .inl x => (g x).via (down b) | .inr z => own b z
  refine ⟨f.via g', ?_, ?_⟩
  · rw [mul_assoc]
    refine plain_via (fun x => ?_) pl
    cases x
    exacts [plain_via (plain_down rd hr) (pg _), plain_call rfl (Nat.mul_pos hj hr)]
  · rw [rear, Bridge.answer, e, serve_map, serve_at (g := g') _ fun x => ?_, Functor.map_map, Functor.map_map]
    cases x
    exacts [(congrArg (Prog.via _) (eg _)).trans (via_map ..), rfl]
/-- Code that passes oracle calls on and makes requests alone runs inside the reduction as well as outside it. -/
theorem turn_inside {C' : Type} {RC' : C' → Type} {h : (x : Q ⊕ C) → σ → Prog _ (Two R RC') (Two R RC x × σ)}
    {h' : (x : S ⊕ C) → σ → Prog _ (Two B RC') (Two B RC x × σ)} (e : ∀ x s, h (.inl x) s = (·, s) <$> call (R := Two R RC') (.inl x))
    (e' : ∀ x s, h' (.inl x) s = (·, s) <$> call (R := Two B RC') (.inl x))
    (e₂ : ∀ c s t, (h' (.inr c) s).serve (b.beside RC').back t = (·, t) <$> left (h (.inr c) s))
    (A : I → Prog _ (Two B RC) α) (i s) (f : α × σ → β) : f <$> (b.turn A i).serve h s = b.turn (fun i => f <$> (A i).serve h' s) i := by
  show _ <$> (aside b.ζ (Prod.fst <$> (A i).serve (b.beside RC).back b.start)).serve h s =
    aside b.ζ (Prod.fst <$> Prog.serve (b.beside RC').back (_ <$> _) b.start)
  erw [serve_aside, map_aside, serve_map, serve_map, serve_serve_pair, serve_serve_pair, Functor.map_map, Functor.map_map, Functor.map_map,
    Functor.map_map]
  refine congrArg _ (abs_map Prod.swap (fun x u => ?_) fun _ => rfl)
  rcases x with x | c
  · erw [e', serve_map, serve_call, Functor.map_map, Functor.map_map]
    show _ <$> Prog.serve _ (Prog.via _ _) _ = _ <$> Prog.via _ _
    erw [serve_via, serve_at _ fun y => ?_, Functor.map_map]
    · rfl
    · cases y
      exacts [(serve_call ..).trans (congrArg left (e ..)), rfl]
  · rw [show (b.beside RC).back (.inr c) u.1 = (·, u.1) <$> call (R := Two (Two R RC) b.V) (.inl (.inr c)) from rfl]
    erw [e₂, serve_map, serve_call, Functor.map_map, Functor.map_map, Functor.map_map]; rfl
end VrfRefine.Raw.Proof.Parties
