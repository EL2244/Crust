import Vrf.Symmetric.Rows.Statement.QuantumSum
import Vrf.Symmetric.Rows.Proof.Quantum
import Vrf.Symmetric.Rows.Proof.Rows
/-! # The AES-sum VRF against quantum queries -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vrf.Core Vole Qrom
open Common hiding beside right
open Quantum (Code)
variable {G Z M α σ : Type} {RG : G → Type} {V : Z → Type} {RM : M → Type}

section
open Function Common.Prog
variable {Q H : Type} {R : Q → Type} {RH : H → Type}
/-- The kept value, or a new draw. -/
def draw (μ : PMF α) (o : Option α) : Prog Q R α := o.elim (sample μ) pure
theorem keeps_inr (ν : (z : H) → PMF (RH z)) (z : H) (T) : keeps (V := R) ν (.inr z) T =
    (fun v => (v, update T z (some v))) <$> draw (ν z) (T z) := by
  simp only [keeps]; split
  · rename_i v e; rw [e]; exact congrArg (fun t => pure (v, t)) (e ▸ (update_eq_self z T).symm)
  · rename_i e; rw [e]; rfl
theorem keeps_left (ν : (z : H) → PMF (RH z)) (p : Prog Q R α) (T) : (left p).serve (keeps ν) T = (·, T) <$> p := by
  rw [left, serve_via]; conv_rhs => rw [← via_self p, ← serve_still]
  rfl
end
theorem keeps_apart (ν : (z : Z) → PMF (V z)) {h : (c : G ⊕ M) → σ → Prog G RG (Two RG RM c × σ)}
    {h' : (c : (G ⊕ Z) ⊕ M) → σ → Prog _ (Two RG V) (Two (Two RG V) RM c × σ)}
    (a : ∀ g u, h' (.inl (.inl g)) u = left (h (.inl g) u)) (b : ∀ z u, h' (.inl (.inr z)) u = (·, u) <$> call (R := Two RG V) (.inr z))
    (c : ∀ m u, h' (.inr m) u = left (h (.inr m) u)) (p : Prog ((G ⊕ Z) ⊕ M) (Two (Two RG V) RM) α) (u) :
    aside ν (p.serve h' u) = (apart ν p).serve h u := by
  suffices k : ∀ T, (p.serve h' u).serve (keeps ν) T = (fun r => ((r.1.1, r.2), r.1.2)) <$> ((p.via shift).serve (keeps ν) T).serve h u by
    simp only [apart, aside, k, serve_map, Functor.map_map]
  have d {β} (l : PMF β) (o : Option β) (s) : (o.elim (sample l) pure : Prog (G ⊕ M) (Two RG RM) β).serve h s =
      (·, s) <$> (o.elim (sample l) pure : Prog G RG β) := by cases o; exacts [serve_sample .., rfl]
  induction p using Prog.induction_do generalizing u with
  | hp a => exact fun _ => rfl
  | hs β l k ih => intro T; simp only [serve_seq, via_bind, via_sample, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x k ih =>
    intro T
    rcases x with (g | z) | m <;> simp only [serve_seq, via_bind, via_call, serve_call, a, b, c, shift, keeps_left, bind_map_left, _root_.map_bind, ih]
    · simp only [left, via_call, serve_call]
    · cases e : T z <;> simp only [serve_map, Core.right, via_call, serve_call, keeps, e, bind_map_left, serve_sample, pure_bind, serve_pure]
    · simp only [Core.right, via_call, serve_call]
/-- The ideal owner with its table of values. -/
def blankHost {Q O : Type} {A : Q → Type} (C : Keyed Q A O) (ω : PMF C.PK) (η : PMF C.Val) (x) (u : _ × _) :=
  let L := (C.blank ω).game fun _ => η
  (fun r => (r.1.1, r.1.2, r.2)) <$> (L.host x u.1).serve (keeps L.ν) u.2
theorem blank_flat {Q O : Type} {A : Q → Type} (C : Keyed Q A O) (ω η) (B : C.tested.Player Prop) : ((C.blank ω).game fun _ => η).run B () =
    sample ω >>= fun pk => Prod.fst <$> (B pk).serve (blankHost C ω η) (((), []), fun _ => none) := by
  let L := (C.blank ω).game fun _ => η
  refine congrArg (Prog.draw ω) (funext fun pk => ?_)
  show Prod.fst <$> ((B pk).serve L.host ((), []) >>= fun r => pure r.1).serve (keeps L.ν) (fun _ => none) = Prod.fst <$> _
  rw [bind_pure_comp, serve_map]; erw [serve_serve_pair]; rw [Functor.map_map, Functor.map_map]; rfl
theorem apart_holds : Apart := fun G Z O RG V C E ν ω η B => by
  have l {β} (p : Prog G RG β) : aside ν (left p) = p := by simp only [aside, keeps_left, Functor.map_map, id_map']
  have s {β γ} (p : Prog G RG β) (f : β → Prog _ (Two RG V) γ) : aside ν (left p >>= f) = p >>= fun y => aside ν (f y) := by
    simp only [aside, serve_seq, keeps_left, bind_map_left, _root_.map_bind]
  have m {β γ} (p : Prog _ (Two RG V) β) (f : β → γ) : aside ν (f <$> p) = f <$> aside ν p := by simp only [aside, serve_map, Functor.map_map]
  have ld {β} (l : PMF β) (o) : draw l o = left (R := RG) (R' := V) (draw l o) := by cases o <;> rfl
  refine congrArg₂ (|· - ·|) ?_ ?_
  · rw [System.real, System.real, AsconVrf.rom_eq, Env.Pr, Math.law_beside, Env.Pr]
    simp only [Code.run, System.bare, bind_map_left, s, bind_pure_comp, m]
    congr 3; refine bind_congr fun y => congrArg _ (keeps_apart ν (fun _ _ => rfl) (fun _ _ => rfl) ?_ ..)
    rintro (x | x | x) u
    exacts [by simp only [left, via_map], x.elim, rfl]
  · rw [AsconVrf.rom_eq, Env.Pr, Math.law_beside, Env.Pr]
    congr 2
    rw [blank_flat, blank_flat]
    simp only [aside, serve_seq, serve_sample, bind_map_left, _root_.map_bind]
    refine congrArg _ (bind_congr fun pk => (m ..).trans (congrArg _ (keeps_apart ν (h := blankHost C ω η) (h' := blankHost (beneath C V) ω η)
      (fun _ _ => rfl) (fun _ _ => rfl) ?_ ..)))
    rintro (x | x | x) u
    exacts [by
      simp only [blankHost, System.Sim.game, Keyed.blank, System.Sim.under, via_pure, pure_bind, if_true, serve_map,
      serve_call, keeps_inr, left, via_map]
      exact congrArg _ (congrArg _ (congrArg _ (ld ..))), x.elim, rfl]
theorem counted_apart [∀ g, Finite (RG g)] [∀ z, Nonempty (V z)] (ν : (z : Z) → PMF (V z)) {a o : (G ⊕ Z) ⊕ M → Bool} {a' o' : G ⊕ M → Bool}
    (fin : ∀ m, a' (.inr m) → Finite (RM m)) (ha : ∀ g, a' (.inl g)) (hm : ∀ m, a (.inr m) → a' (.inr m))
    (h₁ : ∀ g, o' (.inl g) → o (.inl (.inl g))) (h₂ : ∀ m, o' (.inr m) → o (.inr m)) {p : Prog _ (Two (Two RG V) RM) α} {q d h}
    (c : Counted a o 1 q d h p) : Counted a' o' 1 q d h (apart ν p) := by
  have t {x y : Bool} (i : x → y) : x.toNat ≤ y.toNat := by cases x <;> simp_all
  refine (playing.2.2.1 Unit _ _ _ _ _ ν a' o' 1 q d h (.inr fun | .inl _, _ => inferInstance | .inr m, u => fin m u)).2 _ ?_
  have := (Ideal.counted_serve (β := Unit) (host := fun _ x (u : Unit) => (·, u) <$> shift x) c (a' := Sum.elim a' all)
    (o' := Sum.elim o' fun _ => false) ?_ ?_ (pre := pure ()) (n := 0) trivial fun _ => ()).map (·.1.1)
  · simp only [pure_bind, serve_still, Functor.map_map, id_map', zero_add] at this; exact this
  · rintro _ ((x | x) | x) s hx
    exacts [⟨_, by exact ⟨ha x, t (h₁ x), fun _ => trivial⟩, rfl⟩, ⟨_, by exact ⟨rfl, Nat.zero_le _, fun _ => trivial⟩, rfl⟩,
      ⟨_, by exact ⟨hm x hx, t (h₂ x), fun _ => trivial⟩, rfl⟩]
  · rintro _ ((x | x) | x) s
    exacts [⟨t (h₁ x), fun _ => trivial⟩, ⟨Nat.zero_le _, fun _ => trivial⟩, ⟨t (h₂ x), fun _ => trivial⟩]
instance {In : Type} (g) : Finite (Aes.SumHash In g) := by cases g <;> infer_instance
instance {In : Type} (g) : Nonempty (Aes.SumHash In g) := by cases g <;> infer_instance
theorem sumQuantum : SumQuantum := by
  intro In Γ c z co sa H dg n₀ one ε R C ⟨β⟩ hq D Y μ A q l h n ct s hn W hW S B
  have hE : Quantum.Tabled (Env.random (sumLaw In)) all := Quantum.Lifting.tabled_random ..
  let L := R.form Γ C 15 c z co sa
  have ok := (hashedForms _ _ _ _ _ _ _ _ _ _ (leanFaker Γ z H dg n₀ sa co) (L.tells H _) (R.frame _)
    (Vole.Outer.fixed (S := L.S) C.rel ((), fun _ _ => ())).hiding ((), fun _ _ => ()) id (R.offset · ≠ 0) (0 : Blk)
    ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl, ⟨calls_left_right _, fun _ => calls_left_right _⟩,
      ((R.framed _ Γ _ _ 4 C (sum_meets.exact _ β) sum_meets.opens _).2.2 _ _ _ _).2, fun _ w h => ⟨h.1, h.2 (w, _) ((PMF.mem_support_pure_iff ..).2 rfl)⟩⟩).1
  have : ∀ x, Finite (Pt.Ans (R := C.rel) (X := L.X) x) := fun x => Finite.of_fintype (Pt.Ans (S := L.S) x)
  have : ∀ x, Nonempty (Pt.Ans (R := C.rel) (X := L.X) x) := fun x => ⟨(Pt.law (S := L.S) x).support_nonempty.some⟩
  have a := holderLifts _ _ _ _ D _ Pt.law ok hE Y μ A n s
  have b := tellerLifts _ _ _ _ D _ Pt.law ok hE _ 1 q l h n a.1
  have less (o) (e : ∀ m, o (.inr m) = false) := a.2 o 1 q l h e fun k =>
    counted_less (by rintro ((_ | _) | _) u <;> first | rfl | cases u) (ct k)
  have fin : ∀ m, S.keyed.tested.mark (.inr m) → Finite (S.keyed.tested.Reply m) := fun
    | .output _, _ | .peek _, _ => inferInstanceAs (Finite (Option Blk)) | .act a, _ => a.elim
  have ask (pk) : Law.Calls S.requests (B pk) n := Law.calls_map.2 (Normal.calls_keeps _ (Nizk.calls_via_one (by
    rintro ((x | x) | x | x | x) <;> first | exact x.elim | exact ⟨by cases x <;> exact le_rfl, fun _ => trivial⟩ | exact ⟨le_rfl, fun _ => trivial⟩) (b.1 pk)) _)
  have pr : S.Probes B q l (h + 2 * n) n := ⟨fun pk => (counted_apart _ fin (fun _ => rfl) (by rintro (_ | _ | _) u <;> exact u)
    (by rintro (_ | _) u <;> first | rfl | cases u) (by rintro _ u; cases u) (b.2.2 Sum.isRight 0 1 (less _ fun _ => rfl)
      (fun _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ => trivial) pk)).mono le_rfl le_rfl le_rfl (by omega), ask⟩
  refine ⟨?_, pr, fun pk => counted_apart _ fin (fun _ => rfl) (by rintro (_ | _ | _) u <;> exact u) (by rintro _ u; cases u)
    (by rintro (_ | _ | _) u <;> exact u) (b.2.1 (less _ fun _ => rfl) pk), ?_⟩
  · have sp : Spread (unif Blk) (1 / 2 ^ 128) := fun a => by
      simp only [unif, PMF.uniformOfFintype_apply, card_blk, ENNReal.toReal_inv, Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_pow,
        ENNReal.toReal_ofNat, one_div, le_refl]
    have k := (quantumSecret _ _ _ R Γ C 15 c z co sa H dg n₀ (0 : Blk) _ one ε (unif _) (unif _) _ (sum_meets.exact _ β) sum_meets.opens hE
      (by positivity) sp hq Y μ A q l h n ct s).2
    have z : R.zero (.random (sumLaw In)) ≤ 1 / 2 ^ 128 := Normal.pr_le_const hE (by positivity) fun g =>
      ENNReal.toReal_le_of_le_ofReal (by positivity) (sum_meets.zero g)
    have t := AesSum.telling.2.1 S B q l _ n pr card_blk card_blk hn (by rw [show ((h + 2 * n : ℕ) : ℝ) + n + 1 = h + 3 * n + 1 by push_cast; ring]; exact hW)
    have e : (R.frame _).keyed.telling (Nizk.rom (.random (sumLaw In)) Pt.law) (unif _) (unif _) (D.reduce μ A) = S.telling B :=
      (apart_holds _ _ _ _ _ (R.keyed R.offset) _ _ _ _ _).trans (congrArg₂ (|· - ·|)
        (congrArg (fun l : PMF Prop => (l True).toReal) (sum_world In _)) (congrArg (fun l : PMF Prop => (l True).toReal) (sum_world In _)))
    have w : √(work q l h * (1 / 2 ^ 128)) ≤ √(W / 2 ^ 128) := by
      rw [mul_one_div]
      refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (by positivity))
      have : (0 : ℝ) ≤ 3 * n + 1 := by positivity
      simp only [W, Core.work]; gcongr; linarith
    rw [show ((h + 2 * n : ℕ) : ℝ) + n + 1 = h + 3 * n + 1 by push_cast; ring] at t
    rw [e] at k; rw [add_div]; linarith
  · refine Hop.calls_le (n := 0 + 2) (m := 2 * n + 0) (fun s _ => ⟨Nat.zero_le _, fun _ => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩)
      (fun y => Hop.calls_add (Nizk.calls_serve_one ?_ (ask _) _) fun _ => trivial) (by omega)
    rintro ((x | x) | x | a | g) s
    exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩,
      ⟨Nat.zero_le _, fun _ => ⟨Nat.le_succ 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, a.elim, trivial]
end Vrf.Symmetric.Rows
